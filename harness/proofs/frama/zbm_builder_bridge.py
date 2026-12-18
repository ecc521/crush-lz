#!/usr/bin/env python3
"""Bridge between the CBMC and Frama-C contracts of the four LZBITMAP chunk
builders (row, fast, DP, beam).

CBMC callers (zbm_compress_single_chunk and everything above it) replace
each builder by the contract written beside it in libzbitmap.c
(ZBM_BUILDER_*, ZBM_CHUNK_OK, ZBM_*_CARVE_OK). The builder bodies are proved
by frama/row_chunk.py, fast_builder.py, dp.py and beam.py against their own
ACSL contracts. This script proves, for each builder, that the CBMC contract
implies the ACSL contract the body was proved against:

    CBMC requires   =>  ACSL requires          (the body may run there)
    ACSL ensures    =>  CBMC ensures           (callers may assume that)
    ACSL assigns    <=  CBMC assigns           (callers may expect that frame)

The ACSL contract is not retyped: the program is the proving script's own
generated program with the builder body cut off, so the callee has exactly the
contract that script proves. The CBMC contract is not retyped either: its
clauses and the macros they use are read from libzbitmap.c and translated by
cbmc_acsl.py. A wrapper carries the translated CBMC contract and only calls
the builder; WP proves the wrapper.

Three things cannot be stated in ACSL's typed memory model and are stated as
explicit `requires` of the wrapper, listed in EXTRAS below and in COVERAGE.md:

  * the carve geometry of DP and beam (row_tab2, dp_cand, dp_parent,
    beam_trace and beam_seen are typed ranges inside one byte allocation
    behind the state). CBMC states it as byte offsets; the bridge states the
    typed ranges' validity and separation. The CBMC target zbm_carve_layout
    checks, on the shipping zbm_state_begin, that the typed ranges lie inside
    the carve and are disjoint, so the two statements say the same thing;
  * the CBMC frame over the carve bytes, replaced by the typed ranges the
    ACSL frame names (zbm_carve_layout checks they lie inside the carve);
  * proof-only cells (the header cell, the fast staging cell) and the const
    pack table are separate objects from the state and the caller's buffers.
"""
from pathlib import Path
import argparse
import re
import sys
sys.dont_write_bytecode = True
from wp_common import POINTER_FRAMES, verify
import cbmc_acsl
import row_chunk, fast_builder, dp, beam

SOURCE = 'crates/lzbitmap/csrc/libzbitmap.c'
BUILDERS = ('row', 'fast', 'dp', 'beam')
NAME = {b: f'zbm_build_compressed_chunk_{b}' for b in BUILDERS}

# Macros of the CBMC builder contract that are translated as written.
MACROS = ('ZBM_ROW_PARAMS_OK', 'ZBM_FAST_PARAMS_OK', 'ZBM_NO_CARVE', 'ZBM_CARVE', 'ZBM_OFF',
          'ZBM_DP_CARVE_BYTES', 'ZBM_DP_CARVE_OK', 'ZBM_BEAM_CARVE_BYTES', 'ZBM_BEAM_CARVE_OK',
          'ZBM_CHUNK_OK', 'ZBM_BUILDER_OUT', 'ZBM_BUILDER_ENSURES', 'ZBM_SAME', 'ZBM_CHUNK_KEPT', 'ZBM_BUILDER_KEPT')

# The conjuncts of the carve predicates that name the carve's byte layout.
LAYOUT = re.compile(r'ZBM_CARVE|dp_parent ==|beam_trace ==|beam_seen,|ZBM_OFF\(\(s\)->beam_seen\)')

TYPED_TAB2 = 'state->row_tab2[0 .. 65535]'
TYPED = {
    'dp': ('state->row_tab2[0 .. 65535],state->dp_cand[0 .. ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride+ZBM_DP_CAND_PAD-1],'
           'state->dp_parent[0 .. ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride-1]'),
    'beam': ('state->row_tab2[0 .. 65535],state->dp_cand[0 .. ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride-1],'
             'state->beam_trace[0 .. ZBM_MAX_BITMAP_COUNT*state->params.p.beam.beam_width-1],'
             'state->beam_seen[0 .. (1<<ZBM_BEAM_SEEN_BITS)-1]'),
}
# The typed validity and separation of those ranges (the ACSL requires the
# builders' proofs use), implied by the carve geometry that zbm_carve_layout checks.
CAND_P = 'state->dp_cand+(0 .. ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride+ZBM_DP_CAND_PAD-1)'
PARENT = 'state->dp_parent+(0 .. ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride-1)'
CAND_B = 'state->dp_cand+(0 .. ZBM_MAX_BITMAP_COUNT*state->dp_cand_stride-1)'
TAB2 = 'state->row_tab2+(0 .. 65535)'
BUF = 'state->buf_base+(0 .. state->buf_len-1)'
LAYOUT_EXTRA = {
    'dp': [f'state->row_tab2!=\\null && state->dp_cand!=\\null',
           f'\\valid({TAB2}) && \\valid({CAND_P}) && \\valid({PARENT})',
           f'\\separated({TAB2},state,{BUF})',
           f'\\separated({CAND_P},{PARENT},state,{BUF},{TAB2})'],
    'beam': [f'state->row_tab2!=\\null && state->dp_cand!=\\null',
             f'\\valid({TAB2}) && \\valid({CAND_B}) && \\valid({beam.TRACE}) && \\valid({beam.SEEN})',
             f'\\separated({TAB2},state,{BUF})',
             f'\\separated({CAND_B},state,{BUF},{TAB2})',
             f'\\separated({beam.TRACE},{beam.SEEN},{CAND_B},state,{BUF},{TAB2})'],
}
# The row search reads state->params.p.row; DP and beam keep their row
# parameters in p.dp.row and p.beam.row, which the union overlays (the first
# member of both; the typedef below checks the offsets, and
# zbm_carve_layout checks the values on the shipping parameters).
ROW_FIELDS = ('hash_bits', 'depth', 'dist_cache_size', 'accept_diff', 'scan_window', 'lookahead')
for _b in ('dp', 'beam'):
    LAYOUT_EXTRA[_b].append(' && '.join(f'state->params.p.row.{f}==state->params.p.{_b}.row.{f}' for f in ROW_FIELDS))
OVERLAY = ('typedef char zbm_bridge_union_overlay[(offsetof(crushlzbitmap_params, p.dp.row) == offsetof(crushlzbitmap_params, p.row) &&\n'
           '    offsetof(crushlzbitmap_params, p.beam.row) == offsetof(crushlzbitmap_params, p.row)) ? 1 : -1];\n')

# Separation facts about objects that are not the caller's memory.
MODEL_CELLS = ('proof_hdr_cell', 'proof_stage_cell', 'zbm_pack_row')


# WP's typed-model hypotheses on a callee that assigns a global proof cell: the
# cell is a separate object from every state field and range. Only
# hypotheses naming a proof cell are accepted; the wrapper's requires state
# them for the whole state, the caller's buffers and the chunk's output.
HYPOTHESES = (r"\[wp\] [^\n]+: Warning: \n  Memory model hypotheses for function '\w+':\n  /\*@\n     behavior wp_typed:\n"
              r"(?:\s+(?:requires|ensures)\s+\\separated\((?:(?!\);).)*?proof_(?:hdr|stage)_cell(?:(?!\);).)*?\);\n)+"
              r"     \*/\n  [^\n]*;\n")
ALLOWED = tuple(re.compile(p, re.S) if p is HYPOTHESES else p for p in POINTER_FRAMES + (HYPOTHESES,))


def balanced_end(text, start):
    return cbmc_acsl.close(text, start)


def top_level_and(expr):
    parts, depth, start = [], 0, 0
    for i, c in enumerate(expr):
        depth += {'(': 1, ')': -1}.get(c, 0)
        if depth == 0 and expr.startswith('&&', i):
            parts.append(expr[start:i].strip())
            start = i + 2
    return parts + [expr[start:].strip()]


def struct_fields(source):
    """[(name, count or None)] of struct zbm_compress_state, in order."""
    a = source.index('struct zbm_compress_state {')
    body = source[a + len('struct zbm_compress_state {'):source.index('\n};', a)]
    body = re.sub(r'/\*.*?\*/', ' ', body, flags=re.S)
    fields = []
    for decl in body.split(';'):
        decl = ' '.join(decl.replace('__attribute__((aligned(16)))', ' ').split())
        if not decl:
            continue
        m = re.fullmatch(r'.*?\b(\w+)(?:\[(.+)\])?', decl)
        assert m, decl
        fields.append((m.group(1), m.group(2)))
    return fields


def read_macros(source):
    a = source.index('#define ZBM_ROW_PARAMS_OK')
    b = source.index('static int zbm_build_compressed_chunk_row(')
    text = source[a:b]
    macros = cbmc_acsl.define_macros(text, MACROS)
    return macros


def contract_text(source, name):
    a = source.index(f'static int {name}(')
    end = balanced_end(source, source.index('(', a) + 1)
    return source[end + 1:source.index('\n{', end)]


def leaf_paths(header, name):
    """The scalar members of the typedef'd struct `name`, as paths ('p.dp.row.depth'),
    unions flattened: every member of every union alternative."""
    typedefs = {}
    for m in re.finditer(r'typedef struct \{(.*?)\n\} (\w+);', header, re.S):
        typedefs[m.group(2)] = m.group(1)

    def members(body):
        body = re.sub(r'//[^\n]*|/\*.*?\*/', '', body, flags=re.S)
        out = []
        pos = 0
        while pos < len(body):
            m = re.compile(r'\s*union\s*\{').match(body, pos)
            if m:
                end = cbmc_acsl.close(body.replace('{', '(').replace('}', ')'), m.end())
                inner = body[m.end():end]
                label = re.match(r'\s*(\w+)\s*;', body[end + 1:]).group(1)
                out += [(label + '.' + path) for path in members(inner)]
                pos = body.index(';', end) + 1
                continue
            semi = body.find(';', pos)
            if semi < 0:
                break
            decl = ' '.join(body[pos:semi].split())
            pos = semi + 1
            if not decl:
                continue
            ty, field = decl.rsplit(' ', 1)
            if ty in typedefs:
                out += [field + '.' + path for path in members(typedefs[ty])]
            else:
                out.append(field)
        return out
    return members(typedefs[name])


def strip_parens(e):
    e = e.strip()
    while e.startswith('(') and cbmc_acsl.close(e, 1) == len(e) - 1:
        e = e[1:-1].strip()
    return e


def conjuncts(expr):
    parts = top_level_and(strip_parens(expr))
    return [expr.strip()] if len(parts) == 1 else [c for p in parts for c in conjuncts(p)]


def unwrap_offsets(text):
    """(OFFSET(p)) and OFFSET((p)) lose their macro-argument parentheses, so
    cbmc_acsl.OFFSET_PAIR sees the pairs it translates."""
    key = '__CPROVER_POINTER_OFFSET('
    i = 0
    while (i := text.find('(' + key, i)) >= 0:
        end = cbmc_acsl.close(text, i + 1 + len(key))
        if text[end + 1:end + 2] != ')':
            i += 1
            continue
        inner = text[i + 1 + len(key):end].strip()
        if inner.startswith('(') and cbmc_acsl.close(inner, 1) == len(inner) - 1:
            inner = inner[1:-1]
        text = text[:i] + key + inner + ')' + text[end + 2:]
    return text


def cbmc_clauses(source, builder, drop_layout=True):
    """(clauses, dropped layout conjuncts) of the builder's CBMC contract,
    with the macros expanded and the CBMC-only statements of memory layout
    split off."""
    macros = read_macros(source)
    text = contract_text(source, NAME[builder])
    dropped = []
    if builder in ('dp', 'beam'):
        key = 'ZBM_DP_CARVE_OK' if builder == 'dp' else 'ZBM_BEAM_CARVE_OK'
        params, body = macros[key]
        keep = []
        for c in top_level_and(body.strip().removeprefix('(').removesuffix(')')):
            (dropped if LAYOUT.search(c) else keep).append(c)
        assert dropped and keep
        macros[key] = (params, '(' + ' && '.join(keep) + ')')
    # ZBM_BUILDER_ENSURES is a sequence of clauses: paste it, do not group it.
    assert text.count('ZBM_BUILDER_ENSURES(state)') == 1
    text = text.replace('ZBM_BUILDER_ENSURES(state)', re.sub(r'\bs\b', '(state)', macros['ZBM_BUILDER_ENSURES'][1]))
    # The frame is the state's whole object: the struct and, behind it in the
    # same allocation, the carve. The struct is *state; the carve is the typed
    # ranges the builders' proofs name (zbm_carve_layout checks they lie in it).
    assert text.count('__CPROVER_object_whole(state)') == 1
    text = text.replace('__CPROVER_object_whole(state)', '*state' + (',' + TYPED[builder] if builder in TYPED else ''))
    expanded = cbmc_acsl.expand_macros(text, macros)
    expanded = expanded.replace('sizeof(struct zbm_compress_state)', 'sizeof *(state)')
    while '((state))' in expanded:
        expanded = expanded.replace('((state))', '(state)')
    expanded = expanded.replace('(state)->', 'state->')
    expanded = unwrap_offsets(expanded)
    expanded = re.sub(r'\bZBM_(REQUIRES|ENSURES|ASSIGNS|OLD)\b', lambda m: '__CPROVER_' + m.group(1).lower(), expanded)
    clauses = []
    for kind, expr in cbmc_acsl.parse_clauses(expanded):
        # An ensures conjunction is several ensures; cbmc_acsl.check_pairs
        # reads `x == old(x)` and same_object facts from whole clauses.
        for c in (conjuncts(expr) if kind == 'ensures' else [expr]):
            if re.fullmatch(r'\(*state->params\)* == \\?__CPROVER_old\(\(*state->params\)*\)\)*', c.replace('\\', '')) \
                    or re.fullmatch(r'\(*\(*state->params\)* == __CPROVER_old\(\(*state->params\)*\)\)*', c):
                # CBMC compares the struct; WP's typed model has no equality on the
                # union inside, so state it member by member (every alternative).
                header = Path('crates/lzbitmap/csrc/crushlzbitmap.h').read_text()
                for path in leaf_paths(header, 'crushlzbitmap_params'):
                    clauses.append((kind, f'state->params.{path} == __CPROVER_old(state->params.{path})'))
            else:
                clauses.append((kind, c))
    return clauses, dropped


def proving_program(source, builder):
    """The proving script's generated program with the builder body replaced
    by its declaration, and the builder's ACSL contract."""
    gen = {'row': row_chunk.generate, 'fast': fast_builder.generate_builder,
           'dp': dp.generate_builder, 'beam': beam.generate_builder}[builder]
    g = gen(source)
    sig = f'static int {NAME[builder]}(struct zbm_compress_state *state)'
    pos = g.rindex(sig)
    brace = g.index('\n{', pos)
    decl = g[:pos] + sig + ';\n'
    acsl = g[g.rindex('/*@', 0, pos):pos]
    return decl, acsl


def model_cell_extras(acsl):
    """The requires of the ACSL contract that only name proof cells and the
    const pack table: model facts, stated as such."""
    body = acsl[acsl.index('/*@') + 3:acsl.rindex('*/')]
    out = []
    for clause in re.findall(r'requires\s+(.*?);\s*(?=requires|assigns|ensures)', body, flags=re.S):
        clause = ' '.join(clause.split())
        if any(c in clause for c in MODEL_CELLS):
            out.append(clause)
    return out


def model_cell_frame(acsl):
    """The terms of the ACSL frame that name a proof cell: the header cell
    stands for bytes of the compressed chunk's reserved header (inside the
    CBMC frame's object_upto over the chunk), the fast staging cell for bytes
    of row_tab (inside the CBMC frame's row_tab slice)."""
    body = acsl[acsl.index('assigns') + len('assigns'):]
    body = body[:body.index(';')]
    return [t for t in cbmc_acsl.split_args(' '.join(body.split())) if 'proof_' in t]


def generate(source, builder, mutant=None):
    decl, acsl = proving_program(source, builder)
    clauses, dropped = cbmc_clauses(source, builder)
    if mutant:
        clauses = mutant(clauses)
    cbmc_acsl.check_pairs(clauses)
    extras = model_cell_extras(acsl) + LAYOUT_EXTRA.get(builder, [])
    cells = model_cell_frame(acsl)
    clauses = [(k, e + ',' + ','.join(cells) if k == 'assigns' and cells else e) for k, e in clauses]
    name = f'proof_{builder}_cbmc_contract'
    proto = f'int {name}(struct zbm_compress_state *state)'
    return decl + OVERLAY + cbmc_acsl.bridge(name, 'static ' + proto, f'return {NAME[builder]}(state);', clauses, extra=extras), \
        dict(extras=extras, dropped=dropped, name=name)


def add_requires(text):
    def mutate(clauses):
        return [('requires', text)] + clauses
    return mutate


# WP does not refute an unprovable implication here: it times out. What it does
# reject is a contract that holds for no state, through the smoke tests, which
# prove the wrapper is not dead code. Each mutant adds a precondition that
# contradicts ZBM_CHUNK_OK (read == 0), so the smoke tests must fail.
MUTANTS = [(f'bridge_{b}_contradictory_requires', b, add_requires('state->read == 1')) for b in BUILDERS]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutants', action='store_true')
    parser.add_argument('--only', choices=BUILDERS)
    parser.add_argument('--emit', action='store_true')
    args = parser.parse_args()
    source = Path(SOURCE).read_text()
    output = Path('harness/build/proofs-frama-zbm-builder-bridge')
    output.mkdir(parents=True, exist_ok=True)
    for b in BUILDERS:
        if args.only and args.only != b:
            continue
        g, info = generate(source, b)
        label = f'zbm_builder_bridge_{b}'
        if args.emit:
            (output / (label + '.c')).write_text(g)
            print(label, 'extras:', len(info['extras']), 'layout conjuncts dropped:', len(info['dropped']))
            continue
        verify(label, g, output, [info['name']], 1, split=True, allowed_warnings=ALLOWED,
               harness_functions=[info['name']])
    if args.mutants and not args.emit:
        for tag, b, mut in MUTANTS:
            if args.only and args.only != b:
                continue
            g, info = generate(source, b, mut)
            verify(tag, g, output, [info['name']], 1, False, split=True, allowed_warnings=ALLOWED,
                   harness_functions=[info['name']])


if __name__ == '__main__':
    main()
