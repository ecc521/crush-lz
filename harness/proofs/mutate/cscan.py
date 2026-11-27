"""C tokenizer and guard finder for the mutant generator.

Not a parser: a tokenizer with balanced bracket matching, enough to find
function bodies, `if` conditions and the extent of the taken branch.
Preprocessor directives are single tokens; brace depth is restored at
#elif/#else and the first branch's depth is kept at #endif, so braces
opened in alternative branches stay balanced.
"""
import re
from dataclasses import dataclass, field

PUNCT = sorted('''>>= <<= ... -> ++ -- << >> <= >= == != && || += -= *= /= %= &= ^= |= ##
{ } ( ) [ ] ; , : ? . + - * / % & | ^ ! ~ < > = #'''.split(), key=len, reverse=True)
KEYWORDS = {'if', 'else', 'for', 'while', 'do', 'switch', 'case', 'default', 'return',
            'goto', 'break', 'continue', 'sizeof', 'struct', 'union', 'enum', 'typedef'}
RELOPS = {'<': '<=', '<=': '<', '>': '>=', '>=': '>'}
ERROR_NAME = re.compile(r'(ERROR|INVALID|FAIL|CORRUPT|OVERFLOW|EINVAL|ENOMEM|_ERR$)')
STATUS_LHS = re.compile(r'(^|_)(err|error|status)$', re.I)
ABORTS = {'abort', '__builtin_trap', '__builtin_unreachable', 'exit', '_Exit'}


@dataclass
class Tok:
    kind: str      # id num str chr punct pp
    text: str
    start: int
    end: int
    line: int


def tokenize(src):
    toks, i, line, n = [], 0, 1, len(src)
    bol = True  # only whitespace since the last newline
    while i < n:
        c = src[i]
        if c == '\n':
            line += 1; i += 1; bol = True; continue
        if c in ' \t\r\f\v' or (c == '\\' and src.startswith('\n', i + 1)):
            i += 1; continue
        if src.startswith('//', i):
            j = src.find('\n', i)
            i = n if j < 0 else j
            continue
        if src.startswith('/*', i):
            j = src.find('*/', i + 2)
            j = n if j < 0 else j + 2
            line += src.count('\n', i, j); i = j
            continue
        if c == '#' and bol:
            j = i
            while True:
                k = src.find('\n', j)
                if k < 0:
                    k = n; break
                # a comment may hide the newline; strip block comments crudely
                if src[k - 1] == '\\':
                    j = k + 1; continue
                break
            text = src[i:k]
            # block comment spanning lines inside a directive
            while text.count('/*') > text.count('*/') and k < n:
                k2 = src.find('*/', k)
                k2 = n if k2 < 0 else src.find('\n', k2)
                k = n if k2 < 0 else k2
                text = src[i:k]
            toks.append(Tok('pp', text, i, k, line))
            line += text.count('\n'); i = k
            continue
        bol = False
        if c.isalpha() or c == '_':
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] == '_'):
                j += 1
            toks.append(Tok('id', src[i:j], i, j, line)); i = j
            continue
        if c.isdigit() or (c == '.' and i + 1 < n and src[i + 1].isdigit()):
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] in '._' or
                             (src[j] in '+-' and src[j - 1] in 'eEpP')):
                j += 1
            toks.append(Tok('num', src[i:j], i, j, line)); i = j
            continue
        if c in '"\'':
            j = i + 1
            while j < n and src[j] != c:
                j += 2 if src[j] == '\\' else 1
            j += 1
            toks.append(Tok('str' if c == '"' else 'chr', src[i:j], i, j, line))
            line += src.count('\n', i, j); i = j
            continue
        for p in PUNCT:
            if src.startswith(p, i):
                toks.append(Tok('punct', p, i, i + len(p), line)); i += len(p)
                break
        else:
            toks.append(Tok('punct', c, i, i + 1, line)); i += 1
    return toks


def pp_word(text):
    m = re.match(r'#\s*(\w+)', text)
    return m.group(1) if m else ''


def code_tokens(toks):
    """Drop directives; return (code tokens, brace partner map, pp stack per token).

    The pp stack is the list of enclosing conditional directives (with
    #else/#elif branch markers) for display and filtering."""
    code, stack, snaps, ppstack = [], [], [], []
    opens = []
    partner = {}
    for t in toks:
        if t.kind == 'pp':
            w = pp_word(t.text)
            if w in ('if', 'ifdef', 'ifndef'):
                snaps.append([opens[:], None]); ppstack.append(' '.join(t.text.split()))
            elif w in ('elif', 'else') and snaps:
                if snaps[-1][1] is None:
                    snaps[-1][1] = opens[:]
                opens = snaps[-1][0][:]
                ppstack[-1] = ppstack[-1].split(' | ')[0] + ' | ' + ' '.join(t.text.split())
            elif w == 'endif' and snaps:
                at_if, first = snaps.pop()
                ppstack.pop()
                if first is not None:
                    opens = first
            continue
        idx = len(code)
        code.append(t)
        stack.append(tuple(ppstack))
        if t.text == '{' and t.kind == 'punct':
            opens.append(idx)
        elif t.text == '}' and t.kind == 'punct' and opens:
            partner[opens.pop()] = idx
    return code, partner, stack


def match_paren(code, i):
    """code[i] is '(' or '['; return index of the matching closer."""
    depth = 0
    for j in range(i, len(code)):
        t = code[j].text
        if code[j].kind != 'punct':
            continue
        if t in '([':
            depth += 1
        elif t in ')]':
            depth -= 1
            if depth == 0:
                return j
    raise ValueError(f'unbalanced paren at line {code[i].line}')


def match_paren_back(code, j):
    depth = 0
    for i in range(j, -1, -1):
        t = code[i].text
        if code[i].kind != 'punct':
            continue
        if t in ')]':
            depth += 1
        elif t in '([':
            depth -= 1
            if depth == 0:
                return i
    return -1


def is_annotation(t):
    return t.kind == 'id' and (re.match(r'^[A-Z][A-Z0-9_]*$', t.text) is not None or
                               t.text.startswith('__CPROVER') or t.text.startswith('__attribute'))


def functions(code, partner):
    """Return (name, open_brace_index, close_brace_index, templated) for top-level bodies.

    Walks back from the brace over call-shaped groups: `f(params)` plus any
    trailing annotation macros (contracts, attributes). `M(name)(params)` is a
    templated definition and is named `name`."""
    out = []
    i = 0
    while i < len(code):
        t = code[i]
        if t.kind == 'punct' and t.text == '{' and i in partner:
            groups = []  # (id or None, open, close), right to left
            j = i - 1
            while j >= 0 and is_annotation(code[j]) and code[j - 1].text == ')':
                j -= 1
            while j >= 0 and code[j].text == ')':
                k = match_paren_back(code, j)
                if k <= 0:
                    break
                ident = code[k - 1] if code[k - 1].kind == 'id' else None
                groups.append((ident, k, j))
                j = k - 2 if ident else k - 1
                if ident and (j < 0 or code[j].text != ')'):
                    break
            groups.reverse()
            name, templated = None, False
            if groups:
                first = groups[0]
                if (first[0] is not None and len(groups) > 1 and groups[1][0] is None and
                        first[2] - first[1] == 2 and code[first[1] + 1].kind == 'id'):
                    name, templated = code[first[1] + 1].text, True
                else:
                    named = [g for g in groups if g[0] is not None and g[0].text not in KEYWORDS
                             and not g[0].text.startswith(('__attribute', '__declspec', '_Alignas'))]
                    if named:
                        name = named[0][0].text
            if name:
                out.append((name, i, partner[i], templated))
            i = partner[i] + 1
            continue
        i += 1
    return out


def skip_annotations(code, i):
    while i < len(code) and is_annotation(code[i]) and code[i + 1].text == '(':
        i = match_paren(code, i + 1) + 1
    return i


def parse_stmt(code, partner, i, end):
    """Index of the last token of the statement starting at code[i]."""
    t = code[i]
    if t.text == '{' and t.kind == 'punct':
        return partner.get(i, end)
    if t.kind == 'id':
        if t.text == 'if':
            j = parse_stmt(code, partner, match_paren(code, i + 1) + 1, end)
            if j + 1 < end and code[j + 1].text == 'else':
                j = parse_stmt(code, partner, j + 2, end)
            return j
        if t.text in ('for', 'while', 'switch'):
            return parse_stmt(code, partner, skip_annotations(code, match_paren(code, i + 1) + 1), end)
        if t.text == 'do':
            j = parse_stmt(code, partner, i + 1, end)  # body
            j = match_paren(code, j + 2)                # while ( ... )
            return j + 1                                # ;
        if t.text in ('case', 'default'):
            j = i
            while code[j].text != ':':
                j += 1
            return parse_stmt(code, partner, j + 1, end)
        if j_label(code, i):
            return parse_stmt(code, partner, i + 2, end)
    depth = 0
    for j in range(i, end):
        x = code[j]
        if x.kind != 'punct':
            continue
        if x.text in '([{':
            depth += 1
        elif x.text in ')]}':
            depth -= 1
        elif x.text == ';' and depth == 0:
            return j
    return end


def j_label(code, i):
    return (code[i].kind == 'id' and i + 1 < len(code) and code[i + 1].text == ':'
            and code[i].text not in KEYWORDS)


def exiting_macros(toks):
    """Function-like or object-like macros whose body returns, jumps or aborts."""
    out = set()
    for t in toks:
        if t.kind != 'pp' or pp_word(t.text) != 'define':
            continue
        m = re.match(r'#\s*define\s+(\w+)', t.text)
        body = t.text[m.end():]
        if re.search(r'\b(return|goto|abort|__builtin_trap)\b', body):
            out.add(m.group(1))
    return out


def exit_kind(code, partner, a, b, macros, cond_ids=frozenset()):
    """How the branch code[a..b] leaves: return, goto, break, continue, status, abort,
    clamp (assigns a variable the condition tests); or ''."""
    skip_break, skip_cont = [], []
    for j in range(a, b + 1):
        t = code[j]
        if t.kind == 'id' and t.text in ('for', 'while', 'do', 'switch'):
            if t.text == 'while' and j > a and code[j - 1].text == '}':
                continue  # tail of do-while
            e = parse_stmt(code, partner, j, b + 1)
            skip_break.append((j, e))
            if t.text != 'switch':
                skip_cont.append((j, e))
    inside = lambda j, rs: any(s < j <= e for s, e in rs)
    kinds = []
    for j in range(a, b + 1):
        t = code[j]
        if t.kind != 'id':
            continue
        if t.text in ('return', 'goto'):
            kinds.append(t.text)
        elif t.text == 'break' and not inside(j, skip_break):
            kinds.append('break')
        elif t.text == 'continue' and not inside(j, skip_cont):
            kinds.append('continue')
        elif t.text in ABORTS and j + 1 <= b and code[j + 1].text == '(':
            kinds.append('abort')
        elif t.text in macros:
            kinds.append('macro:' + t.text)
        elif j + 1 <= b and code[j + 1].text == '=':
            lhs = t.text
            k = j + 2
            rhs = []
            while k <= b and code[k].text not in (';', ','):
                rhs.append(code[k]); k += 1
            if (STATUS_LHS.search(lhs) or
                    any(r.kind == 'id' and ERROR_NAME.search(r.text) for r in rhs) or
                    (len(rhs) == 2 and rhs[0].text == '-' and rhs[1].kind == 'num')):
                kinds.append('status')
            elif lhs in cond_ids:
                kinds.append('clamp')
    for k in ('return', 'goto', 'break', 'continue', 'abort', 'status', 'clamp'):
        if k in kinds:
            return k
    return next((k for k in kinds if k.startswith('macro:')), '')


def norm(toks):
    return ' '.join(t.text for t in toks)


def split_top(code, a, b, op):
    """Split code[a..b] (inclusive) on top-level `op`; None if other low-precedence ops occur."""
    parts, depth, s = [], 0, a
    for j in range(a, b + 1):
        x = code[j]
        if x.kind != 'punct':
            continue
        if x.text in '([{':
            depth += 1
        elif x.text in ')]}':
            depth -= 1
        elif depth == 0 and (x.text in ('?', ',') or (x.text.endswith('=') and
                             x.text not in ('==', '!=', '<=', '>='))):
            return None
        elif depth == 0 and x.text == op:
            parts.append((s, j - 1)); s = j + 1
    parts.append((s, b))
    return parts if len(parts) > 1 else None


@dataclass
class Guard:
    file: str
    func: str
    templated: bool
    line: int
    cond: str            # normalized condition text
    start: int           # byte span of the condition inside the parens
    end: int
    exit: str            # '' for a non-exiting if
    else_if: bool
    pp: tuple
    has_pp: bool         # a directive sits inside the condition
    in_macro: bool       # inside a #define body (func is macro:NAME)
    relops: list = field(default_factory=list)     # (index, op, start, end)
    disjuncts: list = field(default_factory=list)  # (text, start, end)


def scan_body(code, partner, ppst, lo, hi, name, templated, relpath, macros, pp_spans,
              in_macro=False, offset=0, line0=0):
    out = []
    for i in range(lo, hi):
        t = code[i]
        if t.kind != 'id' or t.text != 'if' or i + 1 >= hi or code[i + 1].text != '(':
            continue
        try:
            c = match_paren(code, i + 1)
            bend = parse_stmt(code, partner, c + 1, hi)
        except (ValueError, IndexError):
            continue
        if c == i + 2 or c >= hi:
            continue
        ca, cb = i + 2, c - 1
        start, end = code[ca].start, code[cb].end
        g = Guard(relpath, name, templated, t.line + line0, norm(code[ca:cb + 1]),
                  start + offset, end + offset,
                  exit_kind(code, partner, c + 1, bend, macros,
                            {x.text for x in code[ca:cb + 1] if x.kind == 'id'}),
                  i > 0 and code[i - 1].text == 'else', ppst[i],
                  any(start + offset < s < end + offset for s, _ in pp_spans), in_macro)
        k = 0
        for j in range(ca, cb + 1):
            x = code[j]
            if x.kind == 'punct' and x.text in RELOPS:
                g.relops.append((k, x.text, x.start + offset, x.end + offset)); k += 1
        parts = split_top(code, ca, cb, '||')
        if parts:
            g.disjuncts = [(norm(code[s:e + 1]), code[s].start + offset, code[e].end + offset)
                           for s, e in parts]
        out.append(g)
    return out


def guards(src, relpath):
    """Every `if` in a function body or a statement-like macro body, in source order."""
    toks = tokenize(src)
    macros = exiting_macros(toks)
    code, partner, ppst = code_tokens(toks)
    pp_spans = [(t.start, t.end) for t in toks if t.kind == 'pp']
    out = []
    for name, lo, hi, templated in functions(code, partner):
        out += scan_body(code, partner, ppst, lo + 1, hi, name, templated, relpath, macros, pp_spans)
    for t in toks:
        if t.kind != 'pp' or pp_word(t.text) != 'define' or not re.search(r'\bif\s*\(', t.text):
            continue
        m = re.match(r'#\s*define\s+(\w+)(\([^)]*\))?', t.text)
        body = t.text[m.end():]
        btoks = tokenize(body)
        bcode, bpartner, bpp = code_tokens(btoks)
        pp_in = []
        out += scan_body(bcode, bpartner, [ppst_at(toks, ppst, code, t)] * len(bcode), 0, len(bcode),
                         'macro:' + m.group(1), False, relpath, macros, pp_in, True,
                         t.start + m.end(), t.line - 1)
    out.sort(key=lambda g: g.start)
    return out


def ppst_at(toks, ppst, code, t):
    """The pp stack of the first code token after directive t."""
    for i, c in enumerate(code):
        if c.start > t.start:
            return ppst[i]
    return ()
