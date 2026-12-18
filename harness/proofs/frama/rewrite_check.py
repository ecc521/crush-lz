"""Exact-rewrite check for shipping functions that a WP script edits.

A script that proves a modified copy of a shipping function declares the
edit as a `Rewrite`; `wp_common.classify_functions` then requires

    normalize(generated body) == normalize(before + shipping body edited + after)

where the shipping body is cut from `crates/*/csrc`, optionally restricted to
a piece, and the edits are applied in order to its normalized text. Comments
(so ACSL annotations and ghost code) are invisible, as in the plain
extraction gate. Any difference not covered by a listed edit fails the gate,
so a script cannot silently change a function it declares, and a change of
the shipping text that makes an edit stop matching fails too.

Edits (`subs`):
  (old, new)             C text; both are normalized; `old` must occur.
  (regex, new, 're')     regex over the normalized text; must match.
  ('cut', start, end, new)
                         the text from the first `start` up to the first
                         `end` after it (end not included) becomes `new`;
                         both must be found. Used where a script moves a
                         region into its own function and calls it.

Every edit must match at least once and is applied to every match. Use
`Recorder` in a script that builds its text with a chain of replacements,
so the declared edits are the ones the script performs.
"""
import re


class Recorder:
    """Records the (old, new) pairs of the replacements a script performs."""

    def __init__(self):
        self.subs = []

    def sub(self, text, old, new, count=1):
        assert text.count(old) == count, (count, text.count(old), old)
        self.subs.append((old, new))
        return text.replace(old, new)

    def resub(self, text, pattern, repl, count=None):
        n = len(re.findall(pattern, text))
        assert n and (count is None or n == count), (pattern, n)
        self.subs.append((pattern, repl, 're'))
        return re.sub(pattern, repl, text)


class Rewrite:
    def __init__(self, reason, source=None, subs=(), piece=None, before='', after='', macro=None, pre=None, select=None, optional=False):
        """reason: why the edit is sound, in words.
        source: shipping function the body derives from (default: the name).
        piece: (start, end) C fragments; the shipping body is cut from the
               first occurrence of start (inclusive) to the first end
               after it (exclusive). start None means just after the
               body's opening brace, end None just before its closing one.
        before, after: C text the generated body has around the result.
        pre: callable on the comment-stripped (not normalized) shipping body,
             for edits that need line structure, such as choosing one
             branch of a preprocessor conditional.
        optional: plain edits that do not occur in the piece are ignored (a
                  shared edit list for several pieces); the result must still
                  equal the generated body exactly.
        select: callable on the raw shipping file text returning the shipping
                body, for a function defined once per preprocessor branch.
        macro: (macro name, argument text) of a shipping macro that defines
               the function; the function is
               checked as that macro's expansion text (generated function
               must be defined by the same macro, edited by `subs`)."""
        self.reason = reason
        self.source = source
        self.subs = [tuple(s) for s in subs]
        self.piece = piece
        self.before = before
        self.after = after
        self.macro = macro
        self.pre = pre
        self.select = select
        self.optional = optional


def _apply(text, subs, normalize, optional=False):
    for sub in subs:
        if sub[0] == 'cut':
            start, end, new = normalize(sub[1]), normalize(sub[2]), normalize(sub[3])
            i = text.find(start)
            if i < 0:
                return text, f'cut start not found: {sub[1].strip()[:100]!r}'
            j = text.find(end, i + len(start))
            if j < 0:
                return text, f'cut end not found: {sub[2].strip()[:100]!r}'
            text = text[:i] + new + text[j:]
            continue
        if len(sub) == 3 and sub[2] == 're':
            text, n = re.subn(sub[0], sub[1], text)
            if not n:
                return text, f'regex edit matched nothing: {sub[0]!r}'
            continue
        old, new = normalize(sub[0]), normalize(sub[1])
        if old == new:
            continue
        if old not in text:
            if optional:
                continue
            return text, f'edit does not apply (shipping text changed?): {sub[0].strip()[:120]!r}'
        text = text.replace(old, new)
    return text, None


def expected_text(fn, rw, ship_body, normalize):
    """The normalized body the generated function must have, or an error."""
    text = normalize(rw.pre(ship_body) if rw.pre else ship_body)
    if rw.piece:
        start, end = rw.piece
        start = normalize(start) if start else None
        end = normalize(end) if end else None
        i = 1 if start is None else text.find(start)
        if i < 0:
            return None, f'piece start not found: {rw.piece[0].strip()[:80]!r}'
        j = len(text) - 1 if end is None else text.find(end, i + len(start or ''))
        if j < 0:
            return None, f'piece end not found: {rw.piece[1].strip()[:80]!r}'
        text = text[i:j]
    text, err = _apply(text, rw.subs, normalize, rw.optional)
    if err:
        return None, err
    return normalize(rw.before + ' ' + text + ' ' + rw.after), None


def first_difference(expected, actual):
    n = 0
    while n < min(len(expected), len(actual)) and expected[n] == actual[n]:
        n += 1
    lo = max(0, n - 60)
    return f'first difference at offset {n}: expected ...{expected[lo:n + 100]!r} but generated ...{actual[lo:n + 100]!r}'


def check(fn, rw, generated_body, shipping_body, normalize):
    """None when the generated body is exactly the declared rewrite."""
    if shipping_body is None:
        return f'no shipping function {rw.source or fn!r} to compare with'
    expected, err = expected_text(fn, rw, shipping_body, normalize)
    if err:
        return err
    actual = normalize(generated_body)
    if expected == actual:
        return None
    return first_difference(expected, actual)


def declared(verify, harness=(), transformed=None):
    """`verify` with the script's extraction declarations filled in."""
    def wrapped(*args, **kwargs):
        kwargs.setdefault('harness_functions', tuple(harness))
        if transformed:
            kwargs.setdefault('transformed', dict(transformed))
        return verify(*args, **kwargs)
    return wrapped


def _define_text(text, name):
    """Normalized text of `#define NAME(...)` with its continuation lines."""
    m = re.search(r'^[ \t]*#[ \t]*define[ \t]+' + re.escape(name) + r'\b(?:[^\n\\]|\\\n|\\.)*', text, re.M)
    return m and m.group(0).replace('\\\n', ' ')


def check_macro(fn, rw, generated, files_text, normalize, strip_comments):
    """A function defined by a macro: the macro text must equal the shipping
    macro after the declared edits, and both programs must invoke it with the
    function's argument."""
    name, args = rw.macro
    gen, ship = _define_text(strip_comments(generated), name), None
    for text in files_text:
        ship = _define_text(strip_comments(text), name)
        if ship:
            ship_text = text
            break
    if not gen:
        return f'generated program does not define macro {name}'
    if not ship:
        return f'no shipping macro {name}'
    expected, err = _apply(normalize(ship), rw.subs, normalize)
    if err:
        return err
    if expected != normalize(gen):
        return first_difference(expected, normalize(gen))
    call = re.compile(r'^[ \t]*' + re.escape(name) + r'\(' + re.escape(args) + r'\)[ \t]*$', re.M)
    if not call.search(strip_comments(generated)) or not call.search(strip_comments(ship_text)):
        return f'{name}({args}) is not invoked in both programs'
    return None


def self_test():
    """The gate accepts exactly the declared rewrite, and nothing else."""
    sys_path = __import__('sys').path
    sys_path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
    from wp_common import normalize, function_body
    ship = 'int f(int *a, int n) { int i, t = 0; for(i = 0; i < n; ++i) t += a[i]; /* c */ return t; }'
    body = function_body(ship, 'f')

    def run(gen, **kw):
        rw = Rewrite('t', subs=kw.pop('subs', ()), **kw)
        return check('f', rw, function_body('int f(int *a, int n)' + gen, 'f'), body, normalize)

    exact = ' { int i, t = 0; for(i = 0; i < n; ++i) t += a[i]; return t; }'
    cases = [
        ('unchanged body', run(exact), None),
        ('annotation only', run(' { int i, t = 0; /*@ loop assigns i; */ for(i = 0; i < n; ++i) t += a[i]; return t; }'), None),
        ('undeclared edit', run(' { int i, t = 0; for(i = 0; i < n; ++i) t += a[i] + 1; return t; }'), 'difference'),
        ('declared edit', run(' { int i, t = 0; for(i = 0; i < n; ++i) t += pf(a[i]); return t; }',
                              subs=[('t += a[i];', 't += pf(a[i]);')]), None),
        ('declared edit, wrong result', run(' { int i, t = 0; for(i = 0; i < n; ++i) t += pf(a[i]) + 1; return t; }',
                                            subs=[('t += a[i];', 't += pf(a[i]);')]), 'difference'),
        ('stale edit', run(exact, subs=[('t += b[i];', 't += pf(b[i]);')]), 'does not apply'),
        ('regex edit', run(' { int i, t = 0; for(i = 0; i < n; ++i) t += P_a[i]; return t; }',
                           subs=[(r'\ba\[', 'P_a[', 're')]), None),
        ('cut', run(' { int i, t = 0; t = sum(a, n); return t; }',
                    subs=[('cut', 'for(i = 0;', 'return t;', 't = sum(a, n);')]), None),
        ('piece', run(' { int i, t = 0; }', piece=(None, 'for(i = 0;'), before='{', after='}'), None),
        ('piece with glue', run(' { X for(i = 0; i < n; ++i) t += a[i]; Y }', piece=('for(i = 0;', 'return t;'), before='{ X', after='Y }'), None),
        ('missing piece', run(exact, piece=('while(', None)), 'piece start not found'),
    ]
    failed = 0
    for name, got, want in cases:
        ok = (got is None) if want is None else (got is not None and want in got)
        print(('ok   ' if ok else 'FAIL ') + name + ('' if ok else f': {got!r}'))
        failed += not ok
    return failed


if __name__ == '__main__':
    raise SystemExit(1 if self_test() else 0)
