"""Translate CBMC contracts into ACSL, so WP consumes the clauses CBMC proved.

A WP script that calls a function proved by a CBMC target declares it with
the ACSL contract generate() returns, read from the C text CBMC compiles.
A WP proof that stands in for a CBMC contract attaches the translated
clauses to a wrapper that only calls the proved body (the bridge direction).

Primitives translate by a fixed table. Pointers are (object, offset) in both
models: same_object is base-address equality, r_ok/rw_ok/w_ok and
object_upto name the same byte ranges. Offsets appear only compared or
subtracted in pairs, which check_pairs() requires the contract itself to
place in one object; a lone offset becomes the distance from the base.

A range is the ACSL byte range plus \\object_pointer, which is what CBMC's
r_ok/rw_ok/w_ok also require of a zero-length range.
"""
import re

CONTRACT_KINDS = {
    'requires': 'requires', 'ensures': 'ensures', 'assigns': 'assigns',
}
# Spellings of the contract clause macros across the codecs.
CLAUSE = re.compile(r'\b(?:__CPROVER_|LZVN_|LZFSE_|CRUSHLZVN_)(requires|ensures|assigns|REQUIRES|ENSURES|ASSIGNS)\(')


def close(text, start):
    """Index of the parenthesis closing the group opened just before start."""
    depth = 1
    for i in range(start, len(text)):
        depth += {'(': 1, ')': -1}.get(text[i], 0)
        if depth == 0:
            return i
    raise AssertionError('unbalanced contract')


def split_args(text):
    args, depth, start = [], 0, 0
    for i, c in enumerate(text):
        depth += {'(': 1, ')': -1}.get(c, 0)
        if c == ',' and depth == 0:
            args.append(text[start:i].strip())
            start = i + 1
    return args + [text[start:].strip()]


def parse_clauses(text):
    """[(kind, expr)] for the clause macros in text; nothing else allowed."""
    text = ' '.join(re.sub(r'(?m)^\s*#.*$', ' ', text.replace('\\\n', ' ')).split())
    clauses, rest, i = [], '', 0
    for m in CLAUSE.finditer(text):
        if m.start() < i:
            continue
        rest += text[i:m.start()]
        end = close(text, m.end())
        clauses.append((m.group(1).lower(), text[m.end():end].strip()))
        i = end + 1
    assert not (rest + text[i:]).strip(), f'unparsed contract text: {(rest + text[i:]).strip()[:80]}'
    return clauses


def function_clauses(source, name):
    """Clauses between the parameter list of name's definition and its body."""
    for m in re.finditer(r'\b' + re.escape(name) + r'\s*\(', source):
        end = close(source, m.end())
        brace = source.find('{', end)
        semi = source.find(';', end)
        if brace < 0 or (0 <= semi < brace and not CLAUSE.search(source[end:semi])):
            continue
        between = source[end + 1:brace]
        if not CLAUSE.search(between):
            continue
        between = re.sub(r'#\s*(?:if|ifdef|ifndef|else|elif|endif)\b[^\n]*', ' ', between)
        between = re.sub(r'/\*.*?\*/|//[^\n]*', ' ', between, flags=re.S)
        return parse_clauses(between)
    raise AssertionError(f'no contract for {name}')


def expand_macros(expr, macros):
    """Expand function-like and object macros (name -> (params, body))."""
    changed = True
    while changed:
        changed = False
        for name, (params, body) in macros.items():
            if params is None:
                new = re.sub(r'\b' + re.escape(name) + r'\b', '(' + body + ')', expr)
            else:
                m = re.search(r'\b' + re.escape(name) + r'\(', expr)
                if not m:
                    continue
                end = close(expr, m.end())
                args = split_args(expr[m.end():end])
                assert len(args) == len(params), (name, args)
                text = body
                for p, a in zip(params, args):
                    text = re.sub(r'\b' + re.escape(p) + r'\b', '(' + a + ')', text)
                new = expr[:m.start()] + '(' + text + ')' + expr[end + 1:]
            if new != expr:
                expr, changed = new, True
    return expr


# Spellings of the offset and old-value primitives.
ALIASES = {
    'LZVN_OFFSET': '__CPROVER_POINTER_OFFSET', 'LZVN_DECODE_OFF': '__CPROVER_POINTER_OFFSET',
    'LZFSE_OFFSET': '__CPROVER_POINTER_OFFSET', 'LZVN_OLD': '__CPROVER_old',
    'LZFSE_OLD': '__CPROVER_old',
}
_GROUP = r'((?:[^()]|\((?:[^()]|\([^()]*\))*\))*)'
OFFSET_PAIR = re.compile(r'__CPROVER_POINTER_OFFSET\(' + _GROUP + r'\)\s*(-|<=|>=|<|>|==)\s*'
                         r'__CPROVER_POINTER_OFFSET\(' + _GROUP + r'\)')


def canonical(expr):
    for a, b in ALIASES.items():
        expr = re.sub(r'\b' + a + r'\(', b + '(', expr)
    return expr


# pointer text -> bytes per element, for scripts whose CBMC contracts size typed pointers in bytes
ELEMENT_BYTES = {}


def _elements(p, n):
    """CBMC sizes are bytes, ACSL ranges are elements: n written as
    COUNT * sizeof *p becomes COUNT. Any other n is taken as an element count,
    which is right only for byte pointers. A pointer listed in ELEMENT_BYTES
    (a script's own table, empty here) has CBMC byte sizes divided down to elements."""
    size = ELEMENT_BYTES.get(p.strip('() '))
    if size:
        return f'({n})/{size}'
    m = re.fullmatch(r'(.*\S)\s*\*\s*sizeof\s*\*\s*\(?\s*' + re.escape(p.strip('() ')) + r'\s*\)?', unparen(n))
    if m and split_args(m.group(1)) == [m.group(1).strip()] and m.group(1).count('(') == m.group(1).count(')'):
        return m.group(1)
    return n


def _subscripted(p):
    """p as the base of a [a .. b] range: a pointer sum or difference needs its parentheses."""
    return p if re.fullmatch(r'[\w>.()-]*[\w)]', p.strip()) and not re.search(r'[+-]\s*\w', re.sub(r'->', '', p)) else f'({p})'


def _range(p, n, kind):
    if re.fullmatch(r'sizeof\s*\*\s*\(?\s*' + re.escape(p.strip('() ')) + r'\s*\)?', n.strip()):
        return f'{kind}({p})'
    n = _elements(p, n)
    # CBMC also requires p to point into its live object (or one past it),
    # which is all it requires when n is 0.
    return f'(\\object_pointer({p}) && {kind}({p}+(0 .. ({n})-1)))'


TABLE = {
    '__CPROVER_same_object': lambda a, b: f'(\\base_addr({a})==\\base_addr({b}))',
    '__CPROVER_r_ok': lambda p, n: _range(p, n, '\\valid_read'),
    '__CPROVER_rw_ok': lambda p, n: _range(p, n, '\\valid'),
    '__CPROVER_w_ok': lambda p, n: _range(p, n, '\\valid'),
    '__CPROVER_old': lambda x: f'\\old({x})',
    '__CPROVER_object_upto': lambda p, n: f'{_subscripted(p)}[0 .. ({_elements(p, n)})-1]',
    '__CPROVER_POINTER_OFFSET': lambda p: f'({p}-\\base_addr({p}))',
    # Byte ranges of character pointers; the macro's own cases (an empty
    # range, distinct objects, ordered disjoint offsets) are \separated's.
    'LZVN_PROOF_RANGES_DISJOINT': lambda a, an, b, bn: f'\\separated({a}+(0 .. ({_elements(a, an)})-1), {b}+(0 .. ({_elements(b, bn)})-1))',
    'CRUSHLZVN_PROOF_RANGES_DISJOINT': lambda a, an, b, bn: f'\\separated({a}+(0 .. ({_elements(a, an)})-1), {b}+(0 .. ({_elements(b, bn)})-1))',
}


def to_acsl(expr):
    expr = canonical(expr)
    expr = OFFSET_PAIR.sub(lambda m: f'(({m.group(1)}) {m.group(2)} ({m.group(3)}))', expr)
    pattern = re.compile(r'(' + '|'.join(map(re.escape, TABLE)) + r')\(')
    while (m := pattern.search(expr)):
        end = close(expr, m.end())
        args = [to_acsl(a) for a in split_args(expr[m.end():end])]
        expr = expr[:m.start()] + TABLE[m.group(1)](*args) + expr[end + 1:]
    expr = re.sub(r'\b__CPROVER_return_value\b', '\\\\result', expr)
    assert '__CPROVER' not in expr, expr
    return expr


def unparen(t):
    t = ' '.join(t.split())
    while t.startswith('(') and close(t, 1) == len(t) - 1:
        t = t[1:-1].strip()
    return t


def check_pairs(clauses, minimum=0):
    """Every offset pair names one object, by the contract's own clauses.

    Pre-state terms are joined by requires same_object clauses, post-state
    terms by ensures same_object clauses, and an ensures X == old(X) joins
    the two states of X.
    """
    parent = {}

    def find(x):
        while parent.setdefault(x, x) != x:
            x = parent[x]
        return x

    def term(t, post):
        t = unparen(t)
        m = re.fullmatch(r'__CPROVER_old\((.*)\)', t)
        if m:
            return ('pre', unparen(m.group(1)))
        # A parameter's value is the same in both states.
        if re.fullmatch(r'[A-Za-z_]\w*', t) and t != '__CPROVER_return_value':
            return ('pre', t)
        return ('post' if post else 'pre'), t

    for kind, expr in clauses:
        expr = canonical(expr)
        post = kind == 'ensures'
        for a, b in re.findall(r'(?<!!)__CPROVER_same_object\(([^,()]+(?:\([^()]*\))?),\s*([^()]+?(?:\([^()]*\))?)\)', expr):
            parent[find(term(a, post))] = find(term(b, post))
        m = re.fullmatch(r'\(?([\w>.-]+) == __CPROVER_old\(([\w>.-]+)\)\)?', expr.strip())
        if post and m and m.group(1) == m.group(2):
            parent[find(('post', m.group(1)))] = find(('pre', m.group(1)))
    pairs = 0
    for kind, expr in clauses:
        for a, _, b in OFFSET_PAIR.findall(canonical(expr)):
            ta, tb = term(a, kind == 'ensures'), term(b, kind == 'ensures')
            assert find(ta) == find(tb), f'offset pair across objects: {a}, {b}'
            pairs += 1
    assert pairs >= minimum
    return pairs


def implied_offsets(clauses):
    """Indices of requires OFFSET(p) >= d that sit beside requires r_ok(p - d, d).
    CBMC needs the first to evaluate p - d at all. In ACSL, p - d with a valid
    range already lies in p's block, so the range implies it, and WP cannot
    state an offset against validity."""
    canon = [(k, unparen(canonical(e))) for k, e in clauses]
    out = set()
    for i, (k, e) in enumerate(canon):
        m = re.fullmatch(r'__CPROVER_POINTER_OFFSET\((\w+)\)\s*>=\s*(\w+)', e)
        if k != 'requires' or not m:
            continue
        p, d = m.groups()
        rng = re.compile(r'__CPROVER_(r|rw)_ok\(\s*' + p + r'\s*-\s*' + d + r'\s*,\s*' + d + r'\s*\)')
        if any(k2 == 'requires' and rng.fullmatch(e2) for k2, e2 in canon):
            out.add(i)
    return out


def acsl(clauses, macros=None, drop=(), assigns_from=None):
    """ACSL annotation lines for clauses. drop lists ensures indices to omit:
    a callee contract may assume less than CBMC proved, never require less.
    Requires found by implied_offsets are left out as already stated."""
    lines, frame = [], []
    implied = implied_offsets(clauses)
    for i, (kind, expr) in enumerate(clauses):
        if i in drop:
            assert kind == 'ensures', f'only an ensures clause may be dropped: {expr}'
            continue
        if i in implied:
            continue
        expr = expand_macros(expr, macros or {})
        if kind == 'assigns':
            if None not in lines:
                lines.append(None)  # where the merged frame goes
            for a in (split_args(expr) if expr.strip() else []):
                c = re.fullmatch(r'([^:?]+?)\s*:\s*(.+)', a)
                frame.append((to_acsl(c.group(1)), to_acsl(c.group(2))) if c else (None, to_acsl(a)))
        else:
            lines.append(f'{kind} {to_acsl(expr)};')
    if not any(k == 'assigns' for k, _ in clauses):
        raise AssertionError('contract without assigns: CBMC would allow no writes; state it')
    at = lines.index(None)
    return lines[:at] + frame_lines(frame, assigns_from) + lines[at + 1:]


def frame_lines(frame, assigns_from=None):
    """CBMC's assigns targets, some guarded by `cond: target`. ACSL assigns
    take no condition, so a guarded range p[0 .. n-1] becomes
    p[0 .. (cond ? n : 0)-1], empty when the condition is false."""
    items = []
    for cond, t in frame:
        if cond:
            m = re.fullmatch(r'(.+)\[0 \.\. (.+)-1\]', t)
            assert m, f'conditional assigns target is not a range: {t}'
            t = f'{m.group(1)}[0 .. (({cond}) ? ({m.group(2)}) : 0)-1]'
        items.append(t)
    body = ','.join(items) or '\\nothing'
    return [f'assigns {body}' + (f' \\from {assigns_from}' if assigns_from and items else '') + ';']


def result_from(prototype):
    """For a pointer-returning prototype, the \\result dependency WP asks for
    (it does not check \\from): every parameter."""
    head, params = prototype.split('(', 1)
    if not re.search(r'\*\s*\w+\s*$', head):
        return []
    names = [re.findall(r'\w+', a)[-1] for a in split_args(params.rsplit(')', 1)[0]) if a.strip() not in ('', 'void')]
    return [f'assigns \\result \\from {", ".join(names)};']


def declaration(prototype, clauses, macros=None, drop=(), assigns_from=None):
    """A bodiless ACSL-annotated declaration."""
    lines = acsl(clauses, macros, drop, assigns_from) + result_from(prototype)
    return '/*@ ' + '\n    '.join(lines) + '\n*/\n' + prototype.strip() + ';\n'


def define_macros(text, names):
    """Read #define NAME(params) body for each name from C text."""
    out = {}
    for name in names:
        m = re.search(r'#\s*define\s+' + re.escape(name) + r'(\(([^)]*)\))?[ \t]+((?:[^\n\\]|\\\n)*)', text)
        assert m, f'macro {name} not found'
        params = [p.strip() for p in m.group(2).split(',')] if m.group(1) else None
        out[name] = (params, ' '.join(m.group(3).replace('\\\n', ' ').split()))
    return out


PROOFS = __import__('pathlib').Path(__file__).resolve().parents[1]


def wrapper_contract(file, name, shipping, macros=None):
    """Clauses of a CBMC wrapper target's proof_ function, after checking that
    its body is one call of the shipping function with its own parameters,
    so the contract it proves is the shipping function's."""
    text = (PROOFS / file).read_text()
    for k, v in (macros or {}).items():
        text = re.sub(r'(?m)^#\s*define\s+' + re.escape(k) + r'\b.*$', '', text)
        text = re.sub(r'\b' + re.escape(k) + r'\b', v, text)
    m = re.search(r'\b' + re.escape(name) + r'\s*\(([^)]*)\)', text)
    assert m, name
    params = [re.findall(r'\w+', p)[-1] for p in m.group(1).split(',')]
    body = text[text.index('{', m.end()):]
    body = body[:body.index('\n}') + 2]
    call = re.fullmatch(r'\{\s*(?:return\s+)?(\w+)\(([^()]*)\);\s*\}', body.strip())
    assert call and call.group(1) == shipping and \
        [a.strip() for a in call.group(2).split(',')] == params, f'{name} is not a call of {shipping}'
    return function_clauses(text, name)


def bridge(name, prototype, call, clauses, macros=None, extra=(), assigns_from=None):
    """A wrapper whose ACSL contract is the translated CBMC contract and whose
    body only calls the proved function: WP proves the CBMC requires imply
    the proved contract's requires, and its ensures and frame imply the CBMC
    ones. extra adds requires clauses stating CBMC model facts."""
    lines = [f'requires {e};' for e in extra] + acsl(clauses, macros, assigns_from=assigns_from) + result_from(prototype)
    return ('/*@ ' + '\n    '.join(lines) + '\n*/\n' + prototype.strip() +
            ' {\n  ' + call.strip() + '\n}\n')


def proof_max_object():
    m = re.search(r'#define PROOF_MAX_OBJECT (.*)', (PROOFS / 'proof.h').read_text())
    return '#define PROOF_MAX_OBJECT ' + m.group(1).strip() + '\n'
