#!/usr/bin/env python3
"""Check that each CBMC proof checks the code that ships.

For every registered target that enforces a contract, the enforced
function is preprocessed twice: with the target's proof defines (as goto-cc
sees it, linux/arm64) and with each shipping configuration below. The two
bodies must be token-identical after removing CBMC contract annotations,
which the proof checks rather than assumes. Anything else that differs
(reduced tables, proof-only branches, a __CPROVER_assume inside codec code)
means the proof covers different code from the build.

A function whose body differs between configurations (an ISA dispatch, a
32-bit path) is enforced by one target per variant. A target's mismatch in
a configuration is then accepted when another target enforcing the same
function matches there token for token (an allowlisted row covers only its
own target); every primary configuration needs a matching target, and every
target must match some configuration.

For every contract a target replaces, the contract clauses the caller
assumes must be token-identical to the clauses the enforcing target proved
(on its definition, or on its prototype when the definition has none).

No solver. Apple configurations preprocess with the host clang; the proof
configuration and Linux ones with gcc in the CBMC image (one container
run). Exit status 1 on any unlisted mismatch.

  python3 harness/proofs/gates/body_match.py [--json out.json] [TARGET...]
"""
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
PROOFS = ROOT / 'harness/proofs'
CSRC_DIRS = sorted(ROOT.glob('crates/*/csrc'))
ALLOW = Path(__file__).with_name('body_match_allow.json')

# The configurations that ship. Primary ones gate; secondary ones are
# reported, so 32-bit gaps stay visible without blocking.
# name: (backend, flags, primary). 'host' is the host clang, 'linux' is gcc
# in the proof image (linux/arm64). i386 stands for the 32-bit builds: the
# host SDK still preprocesses for it.
SHIPPING = {
    'arm64-apple': ('host', ['-target', 'arm64-apple-macos13'], True),
    'x86_64-v3-apple': ('host', ['-target', 'x86_64-apple-macos13', '-march=x86-64-v3'], True),
    'x86_64-portable': ('host', ['-target', 'x86_64-apple-macos13', '-DCRUSH_SIMD_PORTABLE'], True),
    'aarch64-linux': ('linux', [], True),
    'i386-apple': ('host', ['-target', 'i386-apple-macos10.13'], False),
}
# Fortify only swaps memcpy for __builtin___memcpy_chk; same semantics.
SHIP_FLAGS = ['-O3', '-std=gnu99', '-DNDEBUG', '-fno-strict-aliasing', '-D_FORTIFY_SOURCE=0']
# goto-cc in the proof image: gcc semantics on linux/arm64, signed char.
# NDEBUG only so C asserts compare equal; see CONTRACT_BUILTINS.
# CRUSH_SIMD_SHADOW_TOKENS: the shadow x86 headers leave intrinsic calls
# unexpanded, so a native target compares the shipping call text; the models
# behind those calls are checked by harness/simd_validate (simd/README.md).
PROOF_FLAGS = ['-fsigned-char', '-std=gnu99', '-DNDEBUG', '-DCRUSH_SIMD_SHADOW_TOKENS']
IMAGE = os.environ.get('PROOF_IMAGE', 'crushlz-proofs:6.11.0')

# Contract annotations: checked by the proof, absent from the build.
# __CPROVER_assert and C assert add obligations; dropping them from the
# comparison cannot hide a narrowing. __CPROVER_assume is kept: it narrows.
CONTRACT_BUILTINS = {
    '__CPROVER_assert',
    '__CPROVER_requires', '__CPROVER_ensures', '__CPROVER_assigns',
    '__CPROVER_frees', '__CPROVER_loop_invariant', '__CPROVER_decreases',
}
# proof.h replaces these libc calls by trusted contracts of the same name.
RENAMES = {'proof_memcpy': 'memcpy', 'proof_memmove': 'memmove',
           'proof_memset': 'memset'}


def registry():
    """Expand run.sh's register lines with the shell, so variables resolve."""
    text = (PROOFS / 'run.sh').read_text()
    head = text.split('\nmajor=$(cbmc', 1)[0]
    head = head.replace('set -eu', 'set -u')
    with tempfile.TemporaryDirectory() as work:
        script = ('register() { for a in "$@"; do printf "%s\\037" "$a"; done; printf "\\n"; }\n'
                  + head.split('\nregister() {', 1)[0] + '\n'
                  + re.sub(r'(?ms)^register\(\) \{.*?^\}\n', '',
                           head.split('\nregister() {', 1)[1].split('\n}\n', 1)[1]))
        env = dict(os.environ, PROOF_ROOT=str(ROOT), PROOF_WORK=work)
        # The registry's arch switch would follow the host; proofs run in
        # the linux/arm64 image.
        script = script.replace('"$(uname -m)"', 'aarch64')
        out = subprocess.run(['sh', '-c', script], capture_output=True, text=True,
                             env=env, check=True).stdout
    targets = []
    for line in out.splitlines():
        f = line.split('\x1f')[:-1]
        if len(f) < 6:
            continue
        targets.append(dict(name=f[0], src=PROOFS / f[1], inc=f[2], defs=f[3].split(),
                            enforce=f[4], replace=f[5].split()))
    return targets


class Preprocessor:
    """Queue preprocessing jobs, then run them: host jobs with clang, linux
    jobs in a single container of the proof image."""

    def __init__(self):
        self.jobs, self.out = {}, {}

    def want(self, key, backend, args, src):
        self.jobs[key] = (backend, [str(a) for a in args], str(src))

    def run(self):
        linux = {k: v for k, v in self.jobs.items() if v[0] == 'linux'}
        for k, (b, args, src) in self.jobs.items():
            if b == 'host':
                r = subprocess.run(['clang', '-E', '-P', '-w'] + args + [src],
                                   capture_output=True, text=True)
                self.out[k] = r.stdout if r.returncode == 0 else RuntimeError(
                    (r.stderr.strip().splitlines() or ['clang -E failed'])[-1])
        if not linux:
            return
        work = ROOT / 'harness/build/gates'
        work.mkdir(parents=True, exist_ok=True)
        tmp = Path(tempfile.mkdtemp(dir=work))
        lines, names = [], {}
        for i, (k, (_, args, src)) in enumerate(linux.items()):
            names[k] = i
            quoted = ' '.join("'" + a.replace("'", "'\\''") + "'" for a in args)
            lines.append(f"gcc -E -P -w {quoted} '{src}' >{tmp}/{i}.i 2>{tmp}/{i}.err; echo $? >{tmp}/{i}.rc")
        (tmp / 'jobs.sh').write_text('\n'.join(lines) + '\n')
        subprocess.run(['docker', 'run', '--rm', '-v', f'{ROOT}:{ROOT}', '-w', str(ROOT),
                        '--entrypoint', 'sh', IMAGE, f'{tmp}/jobs.sh'], check=True)
        for k, i in names.items():
            rc = (tmp / f'{i}.rc').read_text().strip()
            if rc == '0':
                self.out[k] = (tmp / f'{i}.i').read_text()
            else:
                err = (tmp / f'{i}.err').read_text().strip().splitlines()
                self.out[k] = RuntimeError(err[-1] if err else 'gcc -E failed')

    def get(self, key):
        v = self.out[key]
        if isinstance(v, RuntimeError):
            raise v
        return v


TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[A-Za-z_]\w*|'
                   r'\d[\w.]*|->|\+\+|--|<<=?|>>=?|[<>=!]=|&&|\|\||[-+*/%&|^]=|\S')


def tokens(text):
    # Pragmas are optimizer hints, not semantics.
    text = re.sub(r'(?m)^\s*#\s*pragma\b.*$', '', text)
    return TOKEN.findall(text)


def drop_redundant_parens(toks):
    """( X ) -> X for a lone literal, or a lone identifier not in call
    position. System headers differ in how they parenthesize macros."""
    out = []
    i = 0
    while i < len(toks):
        if (toks[i] == '(' and i + 2 < len(toks) and toks[i + 2] == ')' and
                re.match(r'\w', toks[i + 1]) and
                (toks[i + 1][0].isdigit() or not out or
                 not re.match(r'\w|\)|\]', out[-1]))):
            out.append(toks[i + 1])
            i += 3
            continue
        out.append(toks[i])
        i += 1
    return out


def skip_group(toks, i):
    """Index after the balanced group opening at toks[i]."""
    opener = toks[i]
    closer = {'(': ')', '{': '}', '[': ']'}[opener]
    depth = 0
    while i < len(toks):
        if toks[i] == opener:
            depth += 1
        elif toks[i] == closer:
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    raise ValueError('unbalanced')


def find_definition(toks, name):
    """(clauses, body) token lists of the top-level definition of name."""
    i, depth = 0, 0
    while i < len(toks):
        t = toks[i]
        if t == '{':
            depth += 1
        elif t == '}':
            depth -= 1
        elif depth == 0 and t == name and i + 1 < len(toks) and toks[i + 1] == '(':
            j = skip_group(toks, i + 1)
            k = j
            while k < len(toks) and toks[k] not in ('{', ';'):
                k = skip_group(toks, k) if toks[k] == '(' else k + 1
            if k < len(toks) and toks[k] == '{':
                end = skip_group(toks, k)
                return toks[j:k], toks[k:end]
            i = k
            continue
        i += 1
    return None


def strip_contracts(toks):
    out, i = [], 0
    while i < len(toks):
        t = toks[i]
        if t in CONTRACT_BUILTINS and i + 1 < len(toks) and toks[i + 1] == '(':
            i = skip_group(toks, i + 1)
            continue
        if t in ('__attribute__', '_Pragma') and i + 1 < len(toks) and toks[i + 1] == '(':
            i = skip_group(toks, i + 1)
            continue
        out.append(RENAMES.get(t, t))
        i += 1
    prev = None
    while prev != out:
        prev, out = out, drop_redundant_parens(out)
    return out


def defining_file(name):
    pat = re.compile(r'\b' + re.escape(name) + r'\s*\(')
    hits = []
    for d in CSRC_DIRS:
        for p in sorted(d.glob('*.[ch]')):
            if pat.search(p.read_text(errors='replace')):
                hits.append(p)
    return hits


def first_diff(a, b, context=6):
    n = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
    return (' '.join(a[max(0, n - context):n + context]),
            ' '.join(b[max(0, n - context):n + context]))


UNITS = [p for d in CSRC_DIRS for p in sorted(d.glob('*.c'))]


def want_shipping(pp):
    for cfg, (backend, flags, _) in SHIPPING.items():
        args = flags + SHIP_FLAGS + [f'-I{d}' for d in CSRC_DIRS]
        for unit in UNITS:
            pp.want(('ship', cfg, unit), backend, args, unit)


def shipping_body(name, cfg, pp, cache, harness=None):
    """Body of name in the shipping build: from the csrc translation unit
    that defines it, or any unit including the header that does. When
    several units define a static function of that name, the one the
    proof harness includes."""
    files = defining_file(name)
    units = [f for f in files if f.suffix == '.c'] or UNITS
    if len(units) > 1 and harness is not None:
        included = set(re.findall(r'#\s*include\s+"([^"]+)"', Path(harness).read_text()))
        units = [f for f in units if f.name in included] or units
    for unit in units:
        key = (cfg, unit)
        if key not in cache:
            try:
                cache[key] = tokens(pp.get(('ship', cfg, unit)))
            except RuntimeError as e:
                cache[key] = e
        if isinstance(cache[key], RuntimeError):
            continue
        d = find_definition(cache[key], name)
        if d:
            return d
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('targets', nargs='*')
    ap.add_argument('--json')
    a = ap.parse_args()
    allow = json.loads(ALLOW.read_text()) if ALLOW.exists() else {}
    targets = registry()
    if a.targets:
        targets = [t for t in targets if t['name'] in a.targets]
    ship_cache, results, failures = {}, [], 0
    proof_defs = {}
    pp = Preprocessor()
    for t in targets:
        args = PROOF_FLAGS + t['defs'] + [f'-I{PROOFS}', f"-I{t['inc']}"] + \
            [f'-I{d}' for d in CSRC_DIRS]
        pp.want(('proof', t['name']), 'linux', args, t['src'])
    want_shipping(pp)
    pp.run()
    for t in targets:
        try:
            ptoks = tokens(pp.get(('proof', t['name'])))
        except RuntimeError as e:
            results.append(dict(target=t['name'], status='preprocess-error', detail=str(e)))
            failures += 1
            continue
        proof_defs[t['name']] = ptoks
        f = t['enforce']
        if not f or f.startswith('proof_'):
            continue
        d = find_definition(ptoks, f)
        if not d:
            results.append(dict(target=t['name'], function=f, status='no-definition'))
            failures += 1
            continue
        pbody = strip_contracts(d[1])
        if '__CPROVER_assume' in pbody:
            results.append(dict(target=t['name'], function=f, status='assume-in-codec'))
            failures += 1
        for cfg, (_, _, primary) in SHIPPING.items():
            s = shipping_body(f, cfg, pp, ship_cache, t['src'])
            key = f"{t['name']}:{cfg}"
            if s is None:
                st, detail = 'not-in-shipping-build', None
            else:
                sbody = strip_contracts(s[1])
                st = 'match' if sbody == pbody else 'differs'
                detail = None if st == 'match' else dict(zip(('proof', 'shipping'), first_diff(pbody, sbody)))
            allowed = key in allow
            results.append(dict(target=t['name'], function=f, config=cfg, primary=primary,
                                status=st, allowed=allowed, detail=detail))
    failures += variant_cover(results)

    # Replaced contracts: caller's clauses must equal the enforcer's, within
    # one architecture. A callee whose enforcers disagree across
    # architectures needs a caller proof in each of them.
    enforcers = {}
    by_name = {t['name']: t for t in targets}
    for t in targets:
        if t['enforce']:
            enforcers.setdefault(t['enforce'], []).append(t['name'])
    arch_clauses = {}
    for callee, names in enforcers.items():
        for e in names:
            if e in proof_defs:
                c = clauses(proof_defs[e], callee, find_definition(proof_defs[e], callee))
                if c is not None:
                    arch_clauses.setdefault(callee, {}).setdefault(arch(by_name[e]), set()).add(tuple(c))
    for t in targets:
        if t['name'] not in proof_defs:
            continue
        mine_arch = arch(t)
        for callee in t['replace']:
            variants = arch_clauses.get(callee, {})
            if len({c for cs in variants.values() for c in cs}) > 1:
                for other in sorted(set(variants) - {mine_arch}):
                    peers = [o for o in targets if o['enforce'] == t['enforce'] and
                             (t['enforce'] or o['src'] == t['src']) and arch(o) == other and
                             callee in o['replace']]
                    if not peers:
                        key = f"{t['name']}->{callee}@{other}"
                        results.append(dict(caller=t['name'], callee=callee, arch=other,
                                            status='missing-arch-caller', allowed=key in allow))
                        if key not in allow:
                            failures += 1
            # A function may have several enforcers proving different
            # contracts (a general footprint and a caller-specific one); the
            # caller needs one that proved exactly the clauses it assumes.
            same_arch = [e for e in enforcers.get(callee, []) if arch(by_name[e]) == mine_arch]
            checked = []
            for e in same_arch or enforcers.get(callee, []):
                if e not in proof_defs:
                    continue
                mine = find_definition(proof_defs[t['name']], callee)
                theirs = find_definition(proof_defs[e], callee)
                mine_c = clauses(proof_defs[t['name']], callee, mine)
                theirs_c = clauses(proof_defs[e], callee, theirs)
                if mine_c is None or theirs_c is None:
                    continue
                checked.append((e, mine_c == theirs_c, mine_c, theirs_c))
            matched = [e for e, same, _, _ in checked if same]
            for e, same, mine_c, theirs_c in checked:
                if matched and e != matched[0]:
                    continue
                key = f"{t['name']}->{callee}@{e}"
                results.append(dict(caller=t['name'], callee=callee, enforcer=e,
                                    status='contract-match' if same else 'contract-differs',
                                    allowed=key in allow,
                                    detail=None if same else dict(zip(('caller', 'enforcer'),
                                                                     first_diff(mine_c, theirs_c)))))
                if not same and key not in allow:
                    failures += 1
    summarize(results)
    if a.json:
        Path(a.json).write_text(json.dumps(results, indent=2) + '\n')
    return 1 if failures else 0


def clauses(toks, name, definition=None):
    """The contract clauses CBMC uses for name: those of every top-level
    declaration and the definition, in order. goto-cc attaches a contract
    from whichever declaration carries one, so a bare prototype earlier in
    the unit does not hide it. None when name is not declared."""
    found, i, depth = None, 0, 0
    while i < len(toks):
        t = toks[i]
        if t == '{':
            depth += 1
        elif t == '}':
            depth -= 1
        elif depth == 0 and t == name and i + 1 < len(toks) and toks[i + 1] == '(' and \
                (i == 0 or toks[i - 1] not in ('.', '->')):
            j = skip_group(toks, i + 1)
            k = j
            while k < len(toks) and toks[k] not in ('{', ';', ',', ')', '='):
                k = skip_group(toks, k) if toks[k] == '(' else k + 1
            if k < len(toks) and toks[k] in ('{', ';'):
                found = (found or []) + toks[j:k]
                if toks[k] == '{':
                    i = skip_group(toks, k)
                    continue
            i = k
            continue
        i += 1
    return found


def arch(target):
    """The architecture a target's defines select in the arm64 proof image:
    x86 when it forges __x86_64__, 32 when it removes both 64-bit ISAs."""
    defs = target['defs']
    if any(d.startswith('-D__x86_64__') for d in defs):
        return 'x86'
    if '-U__x86_64__' in defs and '-U__aarch64__' in defs:
        return '32'
    return 'arm'


def variant_cover(results):
    """Apply the per-function variant rule to the body rows; return the
    number of failures."""
    rows = [r for r in results if 'config' in r]
    # Only a token-identical body covers another target's row; an allowlist
    # entry excuses its own target and nothing else.
    matched = {}
    for r in rows:
        if r['status'] == 'match':
            matched.setdefault((r['function'], r['config']), []).append(r['target'])
    failures = 0
    targets = {}
    for r in rows:
        targets.setdefault((r['target'], r['function']), []).append(r)
    for (target, function), rs in targets.items():
        if not any(r['status'] == 'match' or r['allowed'] for r in rs) and \
                any(r['status'] == 'differs' for r in rs):
            for r in rs:
                if r['status'] == 'differs':
                    r['status'] = 'no-config'
            failures += 1
            continue
        for r in rs:
            if r['status'] != 'differs' or r['allowed']:
                continue
            others = [o for o in matched.get((function, r['config']), []) if o != target]
            if others:
                r['status'] = 'variant'
                r['covered_by'] = others
            elif r['primary']:
                failures += 1
    return failures


def summarize(results):
    from collections import Counter
    c = Counter(r['status'] for r in results)
    print('status counts:', dict(c))
    for r in results:
        if r['status'] in ('differs', 'no-config', 'contract-differs', 'missing-arch-caller',
                           'no-definition',
                           'preprocess-error', 'assume-in-codec') and not r.get('allowed'):
            if r['status'] == 'differs' and not r['primary']:
                continue
            where = r.get('config') or r.get('enforcer') or ''
            where = where or r.get('arch', '')
            name = r.get('target') or f"{r['caller']}->{r['callee']}"
            print(f"FAIL {r['status']:16} {name} {where}")
            if r.get('detail'):
                for k, v in (r['detail'].items() if isinstance(r['detail'], dict) else [('', r['detail'])]):
                    print(f'      {k}: {v}')


if __name__ == '__main__':
    sys.exit(main())
