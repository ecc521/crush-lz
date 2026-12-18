#!/usr/bin/env python3
"""The ACSL models of CBMC-enforced LZBITMAP callees agree with the CBMC contracts.

The Frama-C builder proofs (row_chunk.py, row_generic.py, fast_builder.py,
dp.py, beam.py) call zbm_row_prepare_index, zbm_row_index_range and
zbm_fast_prepare_index as bodiless ACSL declarations ("their CBMC contract
restated"). The bodies are proved by the CBMC targets zbm_row_prepare_index,
zbm_row_index_range and zbm_fast_prepare_index against the contracts written
beside them in libzbitmap.c. This script proves, for each model the Frama-C
scripts use, that the CBMC contract implies it:

    model requires  =>  CBMC requires        (every call the model allows is a
                                              call the CBMC proof covers)
    CBMC ensures    =>  model ensures
    CBMC assigns    <=  model assigns

The model is imported from the proving scripts (same text), the CBMC contract
is read from libzbitmap.c and translated by cbmc_acsl.py, byte sizes of the
typed row tables divided down to elements. A wrapper with the model's contract
calls a declaration with the translated CBMC contract; WP proves the wrapper.
"""
from pathlib import Path
import argparse
import re
import sys
sys.dont_write_bytecode = True
from wp_common import POINTER_FRAMES, verify
import cbmc_acsl
from zbm_builder_bridge import top_level_and, unwrap_offsets, struct_fields
import row_chunk, row_generic, fast_builder
from row_common import PREFIX_END, PREDICATES, row_defines

SOURCE = 'crates/lzbitmap/csrc/libzbitmap.c'
cbmc_acsl.ELEMENT_BYTES.update({'state->row_tab': 4, 'state->row_tab2': 4})
MACROS = ('ZBM_ROW_TABLES_OK', 'ZBM_ROW_TABLES_ASSIGNS')
# The row tables are typed uint32_t; 65536 elements is ZBM_ROW2_BYTES.
# CBMC states the table geometry with shifts, the ACSL models with the row_geom
# predicate; the lemma is the whole case analysis (5 depths, 16 shifts).
def shifts_lemma():
    bits = '\n    '.join(
        f'lemma rg_{w}_{k}: \\forall integer x; x=={w} ==> (((x << {32 - k}) <= (4 << 16)) <==> row_geom(x, {k}));'
        for k in range(16, 32) for w in (1, 2, 4, 8, 16))
    cases = ' &&\n      '.join(f'(s=={k} ==> (((w << {32 - k}) <= (4 << 16)) <==> row_geom(w, s)))' for k in range(16, 32))
    mul_eq = ' &&\n      '.join(
        f'(h=={h} ==> (w << {h}) == w * (1 << {h}))'
        for h in range(10, 17))
    mul_bits = '\n    '.join(
        f'lemma sm_{w}_{h}: \\forall integer x; x=={w} ==> ((x << {h}) == x * (1 << {h}));'
        for h in range(10, 17) for w in (1, 2, 4, 8, 16))
    return ('/*@ ' + bits + '\n    ' + mul_bits + '\n'
            '    lemma row_geom_shifts: \\forall integer w, s; (w==1 || w==2 || w==4 || w==8 || w==16) && 16<=s<=31 ==>\n      '
            + cases + ';\n'
            '    lemma shift_mul_eq: \\forall integer w, h; (w==1 || w==2 || w==4 || w==8 || w==16) && 10<=h<=16 ==>\n      '
            + mul_eq + ';\n*/\n')


SHIFTS = shifts_lemma()
LAYOUT = ('typedef char zbm_models_row2_bytes[(65536 * sizeof(uint32_t) == ZBM_ROW2_BYTES) ? 1 : -1];\n')


def cbmc_function(source, name):
    """(prototype, clauses) of a CBMC-contracted static function."""
    m = re.search(r'^static (\w[\w ]*?\s+\**)' + name + r'\(', source, re.M)
    open_ = source.index('(', m.start() + len('static '))
    end = cbmc_acsl.close(source, open_ + 1)
    proto = source[m.start():end + 1].replace('static ', '', 1)
    text = source[end + 1:source.index('\n{', end)]
    mac = cbmc_acsl.define_macros(source, MACROS)
    # ZBM_ROW_TABLES_ASSIGNS is a list of targets: paste it, ';' separating targets.
    text = text.replace('ZBM_ROW_TABLES_ASSIGNS(state)', re.sub(r'\bstate\b', 'state', mac['ZBM_ROW_TABLES_ASSIGNS'][1])
                        .replace('(state)', 'state').replace('(s)', 'state').replace(';', ','))
    text = cbmc_acsl.expand_macros(text, {k: v for k, v in mac.items() if k != 'ZBM_ROW_TABLES_ASSIGNS'})
    text = ' '.join(text.split())
    while re.search(r'(?<![\w])\(state\)', text):
        text = re.sub(r'(?<![\w])\(state\)', 'state', text)
    text = text.replace('sizeof(*state)', 'sizeof *state')
    # "Another object, or past the state's own fields": the tables' range is
    # separated from the state.
    apart = re.compile(r'\(!__CPROVER_same_object\(state->row_tab2, state\) \|\| \(uint8_t \*\)state->row_tab2 >= '
                       r'\(uint8_t \*\)state \+ sizeof \*state\)')
    text, n = apart.subn('__CPROVER_separated_row_tab2', text)
    assert n >= 1 or 'same_object' not in text
    text = unwrap_offsets(text)
    text = re.sub(r'\bZBM_(REQUIRES|ENSURES|ASSIGNS|OLD)\b', lambda m: '__CPROVER_' + m.group(1).lower(), text)
    clauses = []
    for kind, expr in cbmc_acsl.parse_clauses(text):
        expr = expr.replace('__CPROVER_separated_row_tab2', '\\separated(state->row_tab2+(0 .. 65535), state)')
        parts = top_level_and(expr) if kind == 'ensures' else [expr]
        clauses += [(kind, c[1:-1] if c.startswith('(') and cbmc_acsl.close(c, 1) == len(c) - 1 else c) for c in parts]
    return proto, clauses


def model_of(text, name):
    """(contract, prototype) of the ACSL declaration of name in text."""
    pos = text.index(name + '(')
    start = text.rfind('/*@', 0, pos)
    head = text.rfind('\n', 0, pos) + 1
    end = text.index(';', pos)
    return text[start:head], text[head:end + 1]


def preamble(source):
    return source[:source.index(PREFIX_END)] + PREDICATES + row_defines(source) + cbmc_acsl.proof_max_object() + LAYOUT + SHIFTS


def program(source, name, model_text, mutant=None):
    proto, clauses = cbmc_function(source, name)
    if mutant:
        clauses = mutant(clauses)
    cbmc_acsl.check_pairs(clauses)
    contract, mproto = model_of(model_text, name)
    ret = proto[:proto.index(name)]
    params = proto[proto.index('('):]
    callee = 'cbmc_' + name
    wrapper = f'proof_model_{name}'
    args = ', '.join(re.findall(r'(\w+)\s*(?:,|\))', params))
    g = preamble(source)
    g += cbmc_acsl.declaration('static ' + proto.replace(name, callee, 1), clauses)
    g += contract + f'static {ret}{wrapper}{params} {{\n  ' + ('return ' if ret.strip() != 'void' else '') + f'{callee}({args});\n}}\n'
    return g, wrapper


def drop(kind, match):
    def mutate(clauses):
        out = [(k, e) for k, e in clauses if not (k == kind and match in e)]
        assert len(out) < len(clauses), match
        return out
    return mutate


def add(kind, text):
    order = {'requires': 0, 'assigns': 1, 'ensures': 2}
    return lambda clauses: sorted(clauses + [(kind, text)], key=lambda c: order.get(c[0], 3))


def models():
    fast = fast_builder.BUILDER_MODELS
    return [
        ('row_prepare_index', 'zbm_row_prepare_index', row_chunk.PREPARE),
        ('row_index_range', 'zbm_row_index_range', row_chunk.PREPARE),
        ('row_index_range_generic', 'zbm_row_index_range', row_generic.INDEX),
        ('fast_prepare_index', 'zbm_fast_prepare_index', fast),
    ]


MUTANTS = [
    ('models_prepare_stronger_requires', 'row_prepare_index', add('requires', 'state->row_epoch == 0')),
    ('models_prepare_no_ways_ensures', 'row_prepare_index', drop('ensures', 'row_ways ==')),
    ('models_range_wider_frame', 'row_index_range', add('assigns', 'state->params')),
    ('models_fast_no_sh_ensures', 'fast_prepare_index', drop('ensures', 'row_sh >=')),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutants', action='store_true')
    parser.add_argument('--emit', action='store_true')
    args = parser.parse_args()
    source = Path(SOURCE).read_text()
    output = Path('harness/build/proofs-frama-zbm-models')
    output.mkdir(parents=True, exist_ok=True)
    failed = []
    for label, name, text in models():
        g, wrapper = program(source, name, text)
        (output / f'zbm_models_{label}.c').write_text(g)
        if args.emit:
            continue
        try:
            verify(f'zbm_models_{label}', g, output, [wrapper], 1, split=True, allowed_warnings=POINTER_FRAMES,
                   harness_functions=[wrapper])
        except AssertionError as e:
            # Report every model before failing, not only the first.
            failed.append(label)
            print(f'zbm_models_{label}: FAILED\n{str(e)[-600:]}', flush=True)
    if failed:
        raise SystemExit('unproved models: ' + ', '.join(failed))
    if args.mutants and not args.emit:
        by = {l: (n, t) for l, n, t in models()}
        for tag, label, mut in MUTANTS:
            name, text = by[label]
            g, wrapper = program(source, name, text, mut)
            verify(tag, g, output, [wrapper], 1, False, split=True, allowed_warnings=POINTER_FRAMES,
                   harness_functions=[wrapper])


if __name__ == '__main__':
    main()
