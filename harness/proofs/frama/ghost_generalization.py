#!/usr/bin/env python3
"""Ghost generalization gate for the LZVN Pareto front proofs.

The front invariant I(g) is proved at a ghost slot g = (lzvn_proof_front_pos,
lzvn_proof_front_slot): ACSL logic constants with no definition. A ghost
generalization function then turns I(g) into "for all s, I(s)". That step is
not proved by WP. It is sound when:

  1. No code reads a ghost. C code and ghost statements never name one, so
     every execution is the same for every value of g.
  2. Nothing constrains a ghost. The constants are declared bare, and no
     axiom, lemma, admit or assumes clause names one, and no clause names
     a ghost without also naming program state. A requires that names a
     ghost is a hypothesis of that function's proof, so every caller of the
     function must itself be a WP-proved member of the family, and a stub
     of the function elsewhere must carry the same clause; at the family's
     roots no requires names a ghost.
  3. A generalization function's requires is I(g), its ensures is
     \\forall over fresh names of I with the ghosts replaced, it assigns
     \\nothing, and it uses no label other than Here. The instance form
     takes the fresh names as its last two int parameters instead; its
     calls then each state one instance of the \\forall form.

Under 1 and 2 each proved verification condition is valid for every value
of g, and the program state at any point does not depend on g. So wherever
I(g) is proved, I(s) holds for each s, which is what 3 states.

check() runs inside wp_common.verify on every generated program that names
a ghost. Run this script directly for the family-wide checks (stubs match
the proved contracts, every member is proved) and --self-test for the
negative cases the gate must reject.
"""
from pathlib import Path
import re
import sys
sys.dont_write_bytecode = True

GHOSTS = ('lzvn_proof_front_pos', 'lzvn_proof_front_slot')
GENERALIZERS = ('lzvn_proof_front_all',)
# Shipping functions whose WP proofs discharge the ghost-naming requires of
# the functions they call. Each must be proved by a script in FAMILY.
FAMILY_PROVED = ('lzvn_pareto_insert', 'lzvn_pareto_relax_match',
                 'lzvn_pareto_run_dp_generic', 'lzvn_pareto_run_dp_k2',
                 'lzvn_pareto_run_dp_k4', 'lzvn_pareto_run_dp_k6')
FAMILY = ('lzvn_pareto_insert', 'lzvn_pareto_relax')

ROOT = Path(__file__).resolve().parents[3]
CLAUSE_KEYWORDS = (r'requires|ensures|assigns|assumes|axiom|lemma|admit|check|assert|'
                   r'loop\s+invariant|loop\s+assigns|loop\s+variant|logic|predicate|'
                   r'behavior|complete|disjoint|decreases|terminates|exits|invariant')
ACSL_WORDS = {'integer', 'real', 'boolean', 'forall', 'exists', 'let', 'true', 'false',
              'result', 'old', 'at', 'valid', 'valid_read', 'separated', 'nothing',
              'Here', 'Pre', 'Post', 'Old', 'Init', 'LoopEntry', 'LoopCurrent'}


def _ghost_re():
    return re.compile(r'\b(' + '|'.join(GHOSTS) + r')\b')


def annotations(text):
    """(kind, body) for each annotation: 'ghost' blocks with their nested
    /@ @/ contracts split out as 'acsl', and every other /*@ */ or //@."""
    out = []
    for m in re.finditer(r'/\*@(.*?)\*/|//@([^\n]*)', text, re.S):
        body = m.group(1) if m.group(1) is not None else m.group(2)
        if re.match(r'\s*ghost\b', body):
            out.extend(('acsl', c) for c in re.findall(r'/@(.*?)@/', body, re.S))
            out.append(('ghost', re.sub(r'/@.*?@/', ' ', body, flags=re.S)))
        else:
            out.append(('acsl', body))
    return out


def code_without_specs(text):
    """C code and ghost statements, with every ACSL clause removed."""
    ghost = [b for k, b in annotations(text) if k == 'ghost']
    plain = re.sub(r'/\*@.*?\*/|//@[^\n]*', ' ', text, flags=re.S)
    plain = re.sub(r'/\*.*?\*/|//[^\n]*', ' ', plain, flags=re.S)
    return plain + '\n'.join(ghost)


def clauses(acsl):
    """(keyword, text) clauses of one annotation body."""
    parts = re.split(r'(?:^|(?<=;)|(?<=\{)|(?<=\}))\s*(' + CLAUSE_KEYWORDS + r')\b', acsl)
    return [(re.sub(r'\s+', ' ', parts[i]), parts[i + 1].strip())
            for i in range(1, len(parts) - 1, 2)]


def names_state(expr):
    """True if expr names an identifier other than a ghost or ACSL word."""
    words = set(re.findall(r'(?<![\\\w])[A-Za-z_]\w*', expr)) - set(GHOSTS) - ACSL_WORDS
    bound = set(re.findall(r'\\(?:forall|exists)\s+\w+\s+([\w\s,]+?);', expr))
    bound = {b.strip() for group in bound for b in group.split(',')}
    return bool(words - bound - {'integer'})


def functions_with_contracts(text):
    """name -> list of contract clauses, for each annotated declaration or
    definition, ghost functions included."""
    out = {}
    head = r'\s*(?:static\s+|inline\s+|__attribute__\(\(\w+\)\)\s+)*[\w \t\n\*]+?\b(\w+)\s*\('
    for pattern in (r'/@(.*?)@/' + head, r'/\*@((?:(?!\*/).)*?)\*/' + head):
        for m in re.finditer(pattern, text, re.S):
            body = m.group(1)
            if re.match(r'\s*(ghost|assert|loop|axiomatic|predicate|logic|lemma)\b', body):
                continue
            out.setdefault(m.group(2), []).extend(clauses(body))
    return out


def function_body(text, name):
    m = re.search(r'\b' + re.escape(name) + r'\s*\([^;{]*\)\s*\{', text)
    if not m:
        return None
    depth, i = 0, m.end() - 1
    for j in range(i, len(text)):
        depth += {'{': 1, '}': -1}.get(text[j], 0)
        if depth == 0:
            return text[i:j + 1]
    return None


def top_level_functions(text):
    """(start, end, name) for each top-level brace block; name is the last
    identifier before a ( in the text since the previous top-level item."""
    out, depth, item_start, start = [], 0, 0, 0
    for i, ch in enumerate(text):
        if ch == '{':
            if depth == 0:
                start = i
            depth += 1
        elif ch == '}':
            depth -= 1
            if depth == 0:
                header = re.sub(r'(?m)^[ \t]*#define\s+\w+\(\w+\)', ' ', text[item_start:start])
                header = re.sub(r'(?m)^[ \t]*#.*(?<!\\)$', ' ', header)
                names = [n for n in re.findall(r'(?m)[\w\*\)][ \t]+\**(\w+(?:##\w+)?)\s*\(', header)
                         if n != '__attribute__' and not re.fullmatch(r'[A-Z0-9_]+', n)][:1]
                if names:
                    out.append((start, i, names[-1], item_start))
                item_start = i + 1
        elif ch == ';' and depth == 0:
            item_start = i + 1
    return out


def callers_in_csrc(name, root=ROOT):
    """Names of the shipping functions that call name, with token-pasted
    macro definitions expanded through their instantiations."""
    found = set()
    for path in sorted((root / 'crates').glob('*/csrc/**/*.[ch]')):
        text = re.sub(r'/\*.*?\*/|//[^\n]*', ' ', path.read_text(errors='replace'), flags=re.S)
        blocks = top_level_functions(text)
        for m in re.finditer(r'\b' + re.escape(name) + r'\s*\(', text):
            enclosing = [b for b in blocks if b[0] < m.start() < b[1]]
            if not enclosing:
                if not re.match(r'\s*\([^;{]*\)\s*(?:\{|$|[A-Z_]+\()', text[m.end() - 1:]):
                    found.add(f'<unattributed call in {path.name}>')
                continue
            start, _, fn, item_start = enclosing[0]
            if '##' not in fn:
                found.add(fn)
                continue
            macro = list(re.finditer(r'#define\s+(\w+)\((\w+)\)', text[:start]))[-1]
            for arg in re.findall(r'(?m)^' + macro.group(1) + r'\((\w+)\)', text):
                found.add(fn.replace('##' + macro.group(2), arg))
    return found


def check(text, proved, root=ROOT):
    """Failures of conditions 1-3 for one generated program; proved is its
    -wp-fct list."""
    failures = []
    ghost = _ghost_re()
    if not ghost.search(text) and not any(g in text for g in GENERALIZERS):
        return failures
    # 1. No code reads a ghost.
    hits = sorted(set(ghost.findall(code_without_specs(text))))
    if hits:
        failures.append('ghost read outside specifications: ' + ', '.join(hits))
    # 2. Bare declarations, no constraining clause.
    for m in re.finditer(r'axiomatic\s+\w+\s*\{(.*?)\}', text, re.S):
        if not ghost.search(m.group(1)):
            continue
        rest = m.group(1)
        for g in GHOSTS:
            rest = re.sub(r'\blogic\s+integer\s+' + g + r'\s*;', '', rest, count=1)
        if rest.strip():
            failures.append('ghost axiomatic holds more than bare declarations: ' + ' '.join(rest.split()))
    contracts = functions_with_contracts(text)
    scan = re.sub(r'axiomatic\s+\w+\s*\{(.*?)\}', ' ', text, flags=re.S)
    for kind, body in annotations(scan):
        if kind != 'acsl':
            continue
        for keyword, clause in clauses(body):
            if not ghost.search(clause):
                continue
            if keyword in ('axiom', 'lemma', 'admit', 'assumes', 'logic'):
                failures.append(f'{keyword} clause names a ghost: {clause[:120]}')
            elif not names_state(clause):
                failures.append(f'{keyword} clause constrains a ghost alone: {clause[:120]}')
    for name, cs in contracts.items():
        if name in GENERALIZERS or name not in proved:
            continue
        if any(k == 'requires' and ghost.search(c) for k, c in cs):
            outside = sorted(callers_in_csrc(name, root) - set(FAMILY_PROVED))
            if outside:
                failures.append(f'{name} requires a ghost fact but is called from '
                                f'functions outside FAMILY_PROVED: {", ".join(outside)}')
    # 3. Generalization functions.
    for name in GENERALIZERS:
        if name not in text:
            continue
        if name in proved:
            failures.append(f'{name} is in the -wp-fct list; it is the unproved step')
        cs = contracts.get(name)
        if cs is None:
            failures.append(f'{name} is used without a contract')
            continue
        failures += generalizer_failures(name, cs, text)
    return failures


def generalizer_failures(name, cs, text):
    failures = []
    kinds = sorted(k for k, _ in cs)
    if kinds != ['assigns', 'ensures', 'requires']:
        return [f'{name} contract must be one requires, one assigns, one ensures; has {kinds}']
    c = dict(cs)
    if c['assigns'].rstrip(';').strip() != '\\nothing':
        failures.append(f'{name} must assign \\nothing')
    req = c['requires'].rstrip(';').strip()
    ens = c['ensures'].rstrip(';').strip()
    for label in re.findall(r'\\at\s*\([^()]*(?:\([^()]*\)[^()]*)*,\s*(\w+)\s*\)', req + ens):
        if label != 'Here':
            failures.append(f'{name} uses label {label}')
    if re.search(r'\\old\b|\\pre\b|\{\s*\w+\s*\}', req + ens):
        failures.append(f'{name} uses a label other than Here')
    m = re.fullmatch(r'\\forall\s+integer\s+(\w+)\s*,\s*(\w+)\s*;\s*(.*)', ens, re.S)
    if m:
        a, b, body = m.groups()
    else:
        # The instance form: the last two parameters play the bound names,
        # so each call states one instance of the \\forall form.
        params = re.search(r'\b' + re.escape(name) + r'\s*\(([^)]*)\)', text)
        names = [re.findall(r'\w+', q)[-1] for q in params.group(1).split(',')] if params else []
        types = [' '.join(q.split()[:-1]) for q in params.group(1).split(',')] if params else []
        if len(names) < 2 or any(t not in ('int', 'int32_t') for t in types[-2:]):
            return failures + [f'{name} ensures is neither \\forall integer a, b; ... nor an '
                               'instance over its last two int parameters']
        a, b, body = names[-2], names[-1], ens
    if re.search(r'\b(%s|%s)\b' % (a, b), req):
        failures.append(f'{name} bound names {a}, {b} are not fresh')
    expected = re.sub(r'\b' + GHOSTS[0] + r'\b', a, re.sub(r'\b' + GHOSTS[1] + r'\b', b, req))
    if ' '.join(body.split()) != ' '.join(expected.split()):
        failures.append(f'{name} ensures is not its requires generalized over the ghosts')
    if not all(re.search(r'\b' + g + r'\b', req) for g in GHOSTS):
        failures.append(f'{name} requires does not name both ghosts')
    fn_body = function_body(text, name)
    if fn_body is not None and fn_body.strip('{} \n'):
        failures.append(f'{name} has a non-empty body')
    return failures


def family_programs():
    """(name, text, proved) for each family script's main proof."""
    sys.path.insert(0, str(Path(__file__).parent))
    out = []
    for module in FAMILY:
        out.extend(__import__(module).ghost_family(ROOT))
    return out


def family_failures(programs):
    failures = []
    proved = {fn for _, _, fns in programs for fn in fns}
    for fn in FAMILY_PROVED:
        if fn not in proved:
            failures.append(f'{fn} is in FAMILY_PROVED but no family script proves it')
    ghost = _ghost_re()
    # A stub's ghost-naming requires must match the proved contract's.
    proved_req = {}
    for _, text, fns in programs:
        for name, cs in functions_with_contracts(text).items():
            if name in fns:
                proved_req[name] = sorted(' '.join(c.split()) for k, c in cs
                                          if k == 'requires' and ghost.search(c))
    for pname, text, fns in programs:
        for name, cs in functions_with_contracts(text).items():
            if name in fns or name not in proved_req:
                continue
            stub = sorted(' '.join(c.split()) for k, c in cs if k == 'requires' and ghost.search(c))
            missing = [c for c in proved_req[name] if c not in stub]
            if missing:
                failures.append(f'{pname}: stub of {name} drops ghost requires: {missing[0][:120]}')
    for pname, text, fns in programs:
        failures += [f'{pname}: {f}' for f in check(text, fns)]
    return failures


GENERALIZER_INSTANCE = r'''
/*@ ghost
  /@ requires P(p, lzvn_proof_front_pos, lzvn_proof_front_slot);
     assigns \nothing;
     ensures P(p, x, t); @/
  void lzvn_proof_front_all(lzvn_pareto_scratch *p, int x, int t) { }
*/
'''

GENERALIZER_OK = r'''
/*@ ghost
  /@ requires P(p, lzvn_proof_front_pos, lzvn_proof_front_slot);
     assigns \nothing;
     ensures \forall integer x, t; P(p, x, t); @/
  void lzvn_proof_front_all(lzvn_pareto_scratch *p) { }
*/
'''


def self_test():
    """Each negative case must be rejected and the positive control accepted."""
    programs = family_programs()
    name, text, proved = next(p for p in programs if 'relax_match' in ' '.join(p[2]))
    relax = 'lzvn_pareto_relax_match'
    contract_end = text.index('*/\nstatic void ' + relax)
    pin = text[:contract_end] + '    requires lzvn_proof_front_slot == 0;\n' + text[contract_end:]
    read = text.replace('/*@ ghost L1: ; */', '/*@ ghost int z = lzvn_proof_front_slot; L1: ; */', 1)
    axiom = text.replace('logic integer lzvn_proof_front_slot; }',
                         'logic integer lzvn_proof_front_slot;\n    axiom pin: lzvn_proof_front_slot == 0; }', 1)
    assert read != text and axiom != text
    good = text + GENERALIZER_OK
    cases = [
        ('positive control: shipping relax program', text, proved, None),
        ('positive control: well-formed generalizer', good, proved, None),
        ('positive control: instance-form generalizer', text + GENERALIZER_INSTANCE, proved, None),
        ('instance-form generalizer pinning its parameter', text + GENERALIZER_INSTANCE.replace(
            'requires P(p, lzvn_proof_front_pos', 'requires x == 0 && P(p, lzvn_proof_front_pos'),
            proved, 'not fresh'),
        ('instance-form generalizer over a ghost-free body', text + GENERALIZER_INSTANCE.replace(
            'ensures P(p, x, t);', 'ensures P(p, x, 0);'), proved, 'not its requires generalized'),
        ('requires pins the ghost', pin, proved, 'constrains a ghost alone'),
        ('ghost code reads the ghost', read, proved, 'ghost read outside specifications'),
        ('axiom on the ghost', axiom, proved, 'more than bare declarations'),
        ('generalizer with a narrowed domain', text + GENERALIZER_OK.replace(
            'ensures \\forall integer x, t; P(p, x, t);',
            'ensures \\forall integer x, t; x == 0 ==> P(p, x, t);'), proved,
            'not its requires generalized'),
        ('generalizer reading Pre', text + GENERALIZER_OK.replace(
            'requires P(p, lzvn_proof_front_pos, lzvn_proof_front_slot);',
            'requires \\at(P(p, lzvn_proof_front_pos, lzvn_proof_front_slot), Pre);'), proved,
            'uses label Pre'),
        ('generalizer proved by WP', good, proved + ['lzvn_proof_front_all'], 'unproved step'),
    ]
    bad = []
    for label, program, fns, expect in cases:
        assert program != text or expect is None, label
        result = check(program, fns)
        ok = not result if expect is None else any(expect in r for r in result)
        if not ok:
            bad.append(f'{label}: expected {expect or "acceptance"}, got {result}')
        else:
            print(f'ok  {label}' + (f': {result[0]}' if result else ''))
    saved = FAMILY_PROVED
    globals()['FAMILY_PROVED'] = tuple(f for f in saved if f != 'lzvn_pareto_run_dp_generic')
    result = check(text, proved)
    globals()['FAMILY_PROVED'] = saved
    if not any('outside FAMILY_PROVED' in r for r in result):
        bad.append(f'caller outside the family: expected rejection, got {result}')
    else:
        print(f'ok  caller outside the family: {result[0]}')
    return bad


def main():
    if '--self-test' in sys.argv:
        bad = self_test()
    else:
        bad = family_failures(family_programs())
    for b in bad:
        print('FAIL ' + b)
    if not bad:
        print('ghost generalization: ok')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
