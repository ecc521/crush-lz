#!/usr/bin/env python3
"""Generated guard mutants for the codec proofs. See README.md.

    mutate.py gen     [--src DIR...]       list mutants        -> build/mutate/mutants.json
    mutate.py owners  [TARGET...]          proof inventory     -> build/mutate/owners.json (docker)
    mutate.py map                          owners per mutant   -> build/mutate/mapped.json
    mutate.py hand                         which run.sh MUTANTS the generator reproduces
    mutate.py show ID                      the mutant as a diff
    mutate.py run  ID... | --class C [--limit N] [--jobs 2] [--all-owners]
    mutate.py report                       summary of build/mutate/results.jsonl
"""
import argparse
import collections
import difflib
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cscan  # noqa: E402

ROOT = HERE.parents[2]
OUT = ROOT / 'harness/build/mutate'
DEFAULT_SRC = ['crates/crushlzfse/csrc']
CBMC_IMAGE = 'crushlz-proofs:6.11.0'
FRAMA_IMAGE = 'crushlz-frama-period:bookworm'
MEMORY = os.environ.get('MUTATE_MEMORY', '12g')
CLASSES = ('delete', 'disjunct', 'boundary', 'if_other')
DEFAULT_CLASSES = ('delete', 'disjunct')


# ---------------------------------------------------------------- generate

def file_mutants(root, rel):
    src = (root / rel).read_text()
    out = []
    seen = collections.Counter()
    for g in cscan.guards(src, rel):
        if g.has_pp:
            continue  # a directive inside the condition: not mutated textually
        base = dict(file=rel, func=g.func, templated=g.templated, in_macro=g.in_macro,
                    line=g.line, cond=g.cond, exit=g.exit, else_if=g.else_if,
                    pp=list(g.pp))
        edits = []
        if g.exit:
            edits.append(('delete', '', g.start, g.end, '0'))
            for k, (text, s, e) in enumerate(g.disjuncts):
                edits.append(('disjunct', f'{k}:{text}', s, e, '0'))
            for k, op, s, e in g.relops:
                edits.append(('boundary', f'{k}:{op}->{cscan.RELOPS[op]}', s, e, cscan.RELOPS[op]))
        else:
            edits.append(('if_other', '', g.start, g.end, '0'))
        for cls, detail, s, e, rep in edits:
            key = f'{rel}\0{g.func}\0{g.cond}\0{cls}\0{detail}'
            seen[key] += 1
            h = hashlib.sha1(key.encode()).hexdigest()[:8]
            n = seen[key]
            mid = f'{Path(rel).name}:{g.func}:{cls}:{h}' + (f'~{n}' if n > 1 else '')
            out.append(dict(base, id=mid, cls=cls, detail=detail, span=[s, e], replacement=rep))
    return out


def apply(src, m):
    s, e = m['span']
    nl = src.count('\n', s, e)
    pad = (' \\\n' if m['in_macro'] else '\n') * nl  # keep line numbers
    return src[:s] + m['replacement'] + pad + src[e:]


def source_files(root, dirs):
    files = []
    for d in dirs:
        files += sorted(p for p in (root / d).iterdir() if p.suffix in ('.c', '.h'))
    return [str(p.relative_to(root)) for p in files]


def generate(root, dirs):
    ms = []
    for rel in source_files(root, dirs):
        ms += file_mutants(root, rel)
    return ms


def cmd_gen(a):
    ms = generate(ROOT, a.src)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / 'mutants.json').write_text(json.dumps(dict(src=a.src, mutants=ms), indent=1))
    c = collections.Counter(m['cls'] for m in ms)
    print(f'{len(ms)} mutants in {len(set(m["file"] for m in ms))} files: ' +
          ', '.join(f'{k} {c[k]}' for k in CLASSES) + f'\n-> {OUT / "mutants.json"}')


def load_mutants():
    p = OUT / 'mutants.json'
    if not p.exists():
        sys.exit('run `mutate.py gen` first')
    return json.loads(p.read_text())


# ---------------------------------------------------------------- run.sh registry

def registry(root=ROOT):
    """name -> {src, inc, enforce, replace} from run.sh register lines (static parse)."""
    text = (root / 'harness/proofs/run.sh').read_text().replace('\\\n', ' ')
    var = dict(re.findall(r'^(\w+_CSRC)="\$ROOT/([^"]+)"', text, re.M))
    reg = {}
    import shlex
    for line in text.splitlines():
        if not line.startswith('register '):
            continue
        try:
            f = shlex.split(line)
        except ValueError:
            continue
        inc = f[3]
        for k, v in var.items():
            inc = inc.replace(f'${k}', v)
        reg[f[1]] = dict(src='harness/proofs/' + f[2], inc=inc,
                         enforce=f[5] if len(f) > 5 else '', replace=(f[6] if len(f) > 6 else '').split())
    return reg


def hand_mutants(root=ROOT):
    text = (root / 'harness/proofs/run.sh').read_text()
    block = re.search(r"^MUTANTS='\n(.*?)^'", text, re.S | re.M).group(1)
    out = []
    for line in block.splitlines():
        if line.count('|') >= 3:
            name, proof, file, expr = line.split('|', 3)
            out.append(dict(name=name, proof=proof, file=file, expr=expr))
    return out


def common_prefix(a, b):
    n = 0
    while n < min(len(a), len(b)) and a[n] == b[n]:
        n += 1
    return n


def cmd_hand(a):
    reg = registry()
    ms = generate(ROOT, a.src or [d for d in ('crates/crushlzfse/csrc', 'crates/crushlz4/csrc',
                                               'crates/lzbitmap/csrc')])
    byfile = collections.defaultdict(list)
    for m in ms:
        byfile[m['file']].append(m)
    hits = 0
    rows = []
    for h in hand_mutants():
        if h['proof'] not in reg:
            continue
        rel = f"{reg[h['proof']]['inc']}/{h['file']}"
        if not (ROOT / rel).exists():
            continue
        r = subprocess.run(['sed', h['expr'], str(ROOT / rel)], capture_output=True, text=True)
        orig = (ROOT / rel).read_text()
        if r.returncode or r.stdout == orig:
            continue
        want = r.stdout
        # the region sed changed: common prefix and suffix
        lo = common_prefix(orig, want)
        hi = common_prefix(orig[lo:][::-1], want[lo:][::-1])
        lo = orig.rfind('\n', 0, lo) + 1
        a_end = orig.find('\n', len(orig) - hi)
        a_end = len(orig) if a_end < 0 else a_end
        b_end = len(want) - (len(orig) - a_end)
        target = ''.join(want[lo:b_end].split())
        match = []
        for m in byfile.get(rel, []):
            s, e = m['span']
            if s < lo or e > a_end:
                continue
            got = apply(orig[lo:a_end], dict(m, span=[s - lo, e - lo]))
            if ''.join(got.split()) == target:
                match.append(m['id'])
        hits += bool(match)
        rows.append((h['name'], match))
    for name, match in rows:
        if match or a.all:
            print(f"{'=' if match else ' '} {name:45} {' '.join(match)}")
    print(f'{hits} of {len(rows)} applicable hand mutants reproduced exactly by a generated mutant')


def cmd_show(a):
    m = find(a.id)
    src = (ROOT / m['file']).read_text()
    print(json.dumps({k: v for k, v in m.items() if k not in ('span',)}, indent=1))
    sys.stdout.writelines(difflib.unified_diff(src.splitlines(True), apply(src, m).splitlines(True),
                                               m['file'], m['file'] + ' (mutant)'))


def find(mid, ms=None):
    ms = ms or load_mutants()['mutants']
    for m in ms:
        if m['id'] == mid:
            return m
    sys.exit(f'no mutant {mid}')


# ---------------------------------------------------------------- owners

def copy_tree(root=ROOT):
    """A private copy of the proof-relevant tree (crates, harness) without build output."""
    d = Path(tempfile.mkdtemp(prefix='crushlz-mutate-'))
    ign = shutil.ignore_patterns('target', '__pycache__', '.DS_Store')
    shutil.copytree(root / 'crates', d / 'crates', ignore=ign)
    shutil.copytree(root / 'harness', d / 'harness', ignore=lambda p, n: (
        ign(p, n) | ({'build'} if Path(p) == root / 'harness' else set())))
    return d


def drop_tree(d):
    d = Path(d)
    assert d.name.startswith('crushlz-mutate-') and str(d).startswith(tempfile.gettempdir())
    shutil.rmtree(d)


def docker(image, tree, args, env=(), name=None):
    cmd = ['docker', 'run', '--rm', '--memory', MEMORY, '--memory-swap', MEMORY, '-v', f'{tree}:/work', '-w', '/work',
           '-e', 'PROOF_ROOT=/work', '-e', 'PROOF_WORK=/tmp/proofwork']
    for k in env:
        if k in os.environ:
            cmd += ['-e', f'{k}={os.environ[k]}']
    if name:
        cmd += ['--name', name]
    cmd += ['--entrypoint', args[0], image] + args[1:]
    return subprocess.run(cmd, capture_output=True, text=True)


def cmd_owners(a):
    reg = registry()
    targets = a.targets or list(reg)
    tree = copy_tree()
    try:
        jobs = str(a.jobs)
        script = ('printf "%s\\n" "$@" | xargs -P ' + jobs +
                  ' -n 8 sh /work/harness/proofs/mutate/cbmc_owners.sh')
        r = docker(CBMC_IMAGE, tree, ['sh', '-c', script, 'sh'] + targets)
        cbmc = {}
        for line in r.stdout.splitlines():
            f = line.split('\t')
            if len(f) == 5:
                cbmc[f[0]] = dict(status=f[1], enforce=f[2], replace=f[3].split(),
                                  functions=sorted(set(f[4].split()) - {'harness'}),
                                  inc=reg.get(f[0], {}).get('inc', ''))
        missing = set(targets) - set(cbmc)
        if missing:
            print(f'warning: no call graph for {sorted(missing)}\n{r.stderr[-2000:]}', file=sys.stderr)
        frama = []
        if not a.targets:
            script = ('for s in harness/proofs/frama/*.py; do case $s in *wp_common.py) continue;; esac; '
                      'timeout 600 python3 harness/proofs/mutate/frama_stub.py "$s" /work/frama.jsonl '
                      '>/dev/null 2>&1 || echo "FAIL $s"; done')
            r = docker(FRAMA_IMAGE, tree, ['sh', '-c', script])
            if r.stdout.strip():
                print('frama stub failures:\n' + r.stdout, file=sys.stderr)
            if (tree / 'frama.jsonl').exists():
                frama = [json.loads(l) for l in (tree / 'frama.jsonl').read_text().splitlines()]
    finally:
        drop_tree(tree)
    old = json.loads((OUT / 'owners.json').read_text()) if (a.targets and (OUT / 'owners.json').exists()) else {}
    data = dict(cbmc={**old.get('cbmc', {}), **cbmc}, frama=frama or old.get('frama', []))
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / 'owners.json').write_text(json.dumps(data, indent=1))
    bad = [k for k, v in data['cbmc'].items() if not v['status'].startswith('ok')]
    print(f"{len(data['cbmc'])} CBMC targets ({len(bad)} without call graph: {bad}), "
          f"{len(data['frama'])} Frama-C verify calls -> {OUT / 'owners.json'}")


# ---------------------------------------------------------------- map

def macro_expanders(root, files):
    """macro name -> functions whose bodies use it, transitively through macros."""
    uses = collections.defaultdict(set)   # macro -> functions / macros using it
    for rel in files:
        toks = cscan.tokenize((root / rel).read_text())
        code, partner, _ = cscan.code_tokens(toks)
        for name, lo, hi, _t in cscan.functions(code, partner):
            for t in code[lo:hi]:
                if t.kind == 'id':
                    uses[t.text].add(name)
        for t in toks:
            if t.kind == 'pp' and cscan.pp_word(t.text) == 'define':
                m = re.match(r'#\s*define\s+(\w+)', t.text)
                for x in cscan.tokenize(t.text[m.end():]):
                    if x.kind == 'id':
                        uses[x.text].add('macro:' + m.group(1))
    def resolve(name, seen):
        out = set()
        for u in uses.get(name, ()):
            if u.startswith('macro:'):
                if u not in seen:
                    seen.add(u)
                    out |= resolve(u[6:], seen)
            else:
                out.add(u)
        return out
    return lambda name: resolve(name, set())


def frama_index(frama):
    """(cond) -> [(script, name, function in generated, wp-fct list)] for guards in WP functions."""
    idx = collections.defaultdict(list)
    for v in frama:
        for g in cscan.guards(v['generated'], '<generated>'):
            if g.func in v['functions']:
                idx[g.cond].append((v['script'], v['name'], g.func))
    return idx


def owners_for(m, own, fidx, expand, gen_defs, src_funcs):
    funcs = expand(m['func'][6:]) if m['func'].startswith('macro:') else {m['func']}
    inc = str(Path(m['file']).parent)
    cb = []
    for t, v in own['cbmc'].items():
        if v['inc'] != inc:
            continue
        why = None
        if v['enforce'] in funcs:
            why = 'enforce'
        elif v['status'].startswith('ok'):
            fs = set(v['functions'])
            if funcs & fs or (m['templated'] and any(f.startswith(n + '_') for f in fs for n in funcs)):
                why = 'reach'
        if why:
            cb.append(dict(target=t, why=why, size=len(v['functions'])))
    cb.sort(key=lambda o: (o['why'] != 'enforce', o['size']))
    fr = []
    for script, name, gfunc in fidx.get(m['cond'], ()):
        # the generated function is the source function, or a WP wrapper (not a
        # codec function) the source body was inlined into
        if gfunc in funcs or (gfunc not in src_funcs and not (funcs & gen_defs[(script, name)])):
            o = dict(script=script, name=name, why='wp-fct' if gfunc in funcs else 'slice:' + gfunc)
            if o not in fr:
                fr.append(o)
    fr.sort(key=lambda o: o['why'] != 'wp-fct')
    return cb, fr


def mapped():
    data = load_mutants()
    own_p = OUT / 'owners.json'
    if not own_p.exists():
        sys.exit('run `mutate.py owners` first')
    own = json.loads(own_p.read_text())
    files = source_files(ROOT, data['src'])
    expand = macro_expanders(ROOT, files)
    fidx = frama_index(own['frama'])
    gen_defs = {(v['script'], v['name']): {f[0] for f in cscan.functions(
        *cscan.code_tokens(cscan.tokenize(v['generated']))[:2])} for v in own['frama']}
    src_funcs = {m['func'] for m in data['mutants']}
    for rel in files:
        src_funcs |= {f[0] for f in cscan.functions(*cscan.code_tokens(cscan.tokenize(
            (ROOT / rel).read_text()))[:2])}
    for m in data['mutants']:
        m['cbmc'], m['frama'] = owners_for(m, own, fidx, expand, gen_defs, src_funcs)
    return data


def cmd_map(a):
    data = mapped()
    ms = data['mutants']
    (OUT / 'mapped.json').write_text(json.dumps(data, indent=1))
    print(f'{len(ms)} mutants -> {OUT / "mapped.json"}')
    print(f"{'class':10} {'total':>6} {'owned':>6} {'cbmc':>6} {'frama':>6} {'unowned':>8}")
    for c in CLASSES:
        sub = [m for m in ms if m['cls'] == c]
        print(f"{c:10} {len(sub):6} {sum(bool(m['cbmc'] or m['frama']) for m in sub):6} "
              f"{sum(bool(m['cbmc']) for m in sub):6} {sum(bool(m['frama']) for m in sub):6} "
              f"{sum(not (m['cbmc'] or m['frama']) for m in sub):8}")
    ex = collections.Counter(m['exit'] for m in ms if m['cls'] == 'delete')
    print('delete by branch kind: ' + ', '.join(f'{k} {v}' for k, v in ex.most_common()))
    unowned = [m for m in ms if not (m['cbmc'] or m['frama'])]
    (OUT / 'unowned.json').write_text(json.dumps(unowned, indent=1))
    un = collections.Counter((m['file'], m['func']) for m in unowned if m['cls'] == 'delete')
    print(f'\nunowned delete mutants by function ({len(un)} functions):')
    for (f, fn), n in sorted(un.items()):
        print(f'  {n:3}  {Path(f).name}:{fn}')


# ---------------------------------------------------------------- run

def run_one(m, all_owners, engines=('cbmc', 'frama')):
    tree = copy_tree()
    res = dict(id=m['id'], cls=m['cls'], file=m['file'], func=m['func'], line=m['line'],
               cond=m['cond'], owners=[])
    try:
        src = (tree / m['file']).read_text()
        again = {x['id']: x for x in file_mutants(tree, m['file'])}
        assert m['id'] in again, 'mutant no longer generated from this tree'
        (tree / (m['file'] + '.mutant')).write_text(apply(src, again[m['id']]))
        env = ('PROOF_TIMEOUT', 'WP_SCRIPT_TIMEOUT', 'WP_MUTANT_TIMEOUT', 'PROOF_JOBS')
        if all_owners:
            os.environ['ALL_OWNERS'] = '1'
        env += ('ALL_OWNERS',)
        tag = f'crushlz-mutate-{os.getpid()}-{hashlib.sha1(m["id"].encode()).hexdigest()[:6]}'
        if m['cbmc'] and 'cbmc' in engines:
            r = docker(CBMC_IMAGE, tree, ['sh', '/work/harness/proofs/mutate/cbmc_run.sh',
                                          '/work/' + m['file']] + [o['target'] for o in m['cbmc']],
                       env, tag + '-cbmc')
            for line in r.stdout.splitlines():
                f = line.split('\t')
                if len(f) == 3:
                    res['owners'].append(dict(engine='cbmc', owner=f[0], status=f[1], detail=f[2]))
            if r.returncode and not res['owners']:
                res['owners'].append(dict(engine='cbmc', owner='*', status='error',
                                          detail=r.stderr.strip()[-300:]))
        killed = any(o['status'] == 'killed' for o in res['owners'])
        if m['frama'] and 'frama' in engines and (all_owners or not killed):
            r = docker(FRAMA_IMAGE, tree, ['python3', 'harness/proofs/mutate/frama_run.py', m['file']] +
                       [f"{o['script']}:{o['name']}" for o in m['frama']], env, tag + '-frama')
            for line in r.stdout.splitlines():
                f = line.split('\t')
                if len(f) == 3:
                    res['owners'].append(dict(engine='frama', owner=f[0], status=f[1], detail=f[2]))
            if r.returncode:
                res['owners'].append(dict(engine='frama', owner='*', status='error',
                                          detail=r.stderr.strip()[-300:]))
    finally:
        drop_tree(tree)
    res['status'] = verdict(m, res['owners'])
    return res


def verdict(m, owners):
    st = {o['status'] for o in owners}
    if not (m['cbmc'] or m['frama']):
        return 'unowned'
    for s, v in (('killed', 'killed'), ('timeout', 'survived-timeout'), ('compile_error', 'malformed'),
                 ('survived', 'survived')):
        if s in st:
            return v
    if st and st <= {'not_compiled'}:
        return 'not-compiled'
    if 'extract_error' in st:
        return 'pinned'
    return 'inconclusive'


def cmd_run(a):
    data = mapped()
    ms = data['mutants']
    if a.ids:
        sel = [find(i, ms) for i in a.ids]
    else:
        sel = [m for m in ms if m['cls'] in (a.cls or DEFAULT_CLASSES)]
        if a.file:
            sel = [m for m in sel if Path(m['file']).name == a.file]
        if a.func:
            sel = [m for m in sel if m['func'] == a.func]
    res_p = OUT / 'results.jsonl'
    done = set()
    if res_p.exists() and not a.rerun:
        done = {json.loads(l)['id'] for l in res_p.read_text().splitlines()}
    sel = [m for m in sel if m['id'] not in done]
    if a.limit:
        sel = sel[:a.limit]
    print(f'{len(sel)} mutants to run, {a.jobs} at a time', flush=True)

    def one(m):
        if not (m['cbmc'] or m['frama']):
            r = dict(id=m['id'], cls=m['cls'], file=m['file'], func=m['func'], line=m['line'],
                     cond=m['cond'], owners=[], status='unowned')
        else:
            r = run_one(m, a.all_owners, a.engine or ('cbmc', 'frama'))
        with open(res_p, 'a') as f:
            f.write(json.dumps(r) + '\n')
        print(f"{r['status']:17} {r['id']}  " + '; '.join(
            f"{o['owner']}={o['status']}" for o in r['owners']), flush=True)
        return r
    OUT.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max(1, min(a.jobs, 2))) as ex:
        list(ex.map(one, sel))


def cmd_report(a):
    res_p = OUT / 'results.jsonl'
    rows = {}
    for l in res_p.read_text().splitlines():
        r = json.loads(l)
        rows[r['id']] = r
    c = collections.Counter(r['status'] for r in rows.values())
    summary = dict(counts=dict(c), results=sorted(rows.values(), key=lambda r: (r['status'], r['id'])))
    (OUT / 'results.json').write_text(json.dumps(summary, indent=1))
    print(', '.join(f'{k} {v}' for k, v in sorted(c.items())) + f'  -> {OUT / "results.json"}')
    for r in summary['results']:
        if r['status'] != 'killed' or a.all:
            print(f"{r['status']:17} {r['id']:60} line {r['line']}: if ({r['cond'][:70]})")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='cmd', required=True)
    s = sub.add_parser('gen'); s.add_argument('--src', nargs='+', default=DEFAULT_SRC)
    s.set_defaults(f=cmd_gen)
    s = sub.add_parser('owners'); s.add_argument('targets', nargs='*'); s.add_argument('--jobs', type=int, default=4)
    s.set_defaults(f=cmd_owners)
    s = sub.add_parser('map'); s.set_defaults(f=cmd_map)
    s = sub.add_parser('hand'); s.add_argument('--src', nargs='+'); s.add_argument('--all', action='store_true')
    s.set_defaults(f=cmd_hand)
    s = sub.add_parser('show'); s.add_argument('id'); s.set_defaults(f=cmd_show)
    s = sub.add_parser('run'); s.add_argument('ids', nargs='*')
    s.add_argument('--class', dest='cls', action='append', choices=CLASSES)
    s.add_argument('--file'); s.add_argument('--func'); s.add_argument('--limit', type=int)
    s.add_argument('--jobs', type=int, default=1, help='mutants at once (max 2)')
    s.add_argument('--all-owners', action='store_true', help='run every owner, not just to the first kill')
    s.add_argument('--engine', action='append', choices=('cbmc', 'frama'), help='only these engines')
    s.add_argument('--rerun', action='store_true'); s.set_defaults(f=cmd_run)
    s = sub.add_parser('report'); s.add_argument('--all', action='store_true'); s.set_defaults(f=cmd_report)
    a = p.parse_args()
    a.f(a)


if __name__ == '__main__':
    main()
