#!/usr/bin/env python3
"""Shipping zopt_seed_costs_greedy (the optimal parse's greedy pre-pass) proof."""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import lzfse_zopt_dp_common as common
C = common

STUBS = r'''
/*@ requires 0 <= value <= 315;
    assigns \nothing;
    ensures \result < 20;
*/
uint8_t l_base_from_value(int32_t value);

/*@ requires 0 <= value <= 2359;
    assigns \nothing;
    ensures \result < 20;
*/
uint8_t m_base_from_value(int32_t value);

/*@ requires d <= 262139;
    assigns \nothing;
    ensures \result < 64;
*/
uint32_t lzfse_d_symbol(uint32_t d);

/*@ requires \valid(z);
    requires \valid_read(l_occ + (0 .. 19)) && \valid_read(m_occ + (0 .. 19));
    requires \valid_read(d_occ + (0 .. 63)) && \valid_read(lit_occ + (0 .. 255));
    assigns z->costq_lit[0 .. 255], z->costq_l[0 .. 19], z->costq_m[0 .. 19], z->costq_d[0 .. 63];
'''+C.req(C.costq_clauses('z'),'ensures')+'''
*/
double zopt_refill_costs(lzfse_zopt_scratch *z, const uint32_t *l_occ, const uint32_t *m_occ,
                         const uint32_t *d_occ, const uint32_t *lit_occ);
'''

HDR = '''
/*@ requires n >= 0 && \\valid(dst + (0 .. n - 1)) && \\valid_read(src + (0 .. n - 1));
    requires \\separated(dst + (0 .. n - 1), src + (0 .. n - 1));
    assigns dst[0 .. n - 1];
    ensures \\forall integer i; 0 <= i < n ==> dst[i] == src[i];
*/
void proof_copy_u32(uint32_t *dst, const uint32_t *src, size_t n);
'''

COPIES = [
    ('memcpy(l_occ0, lmd_seed, sizeof l_occ0);',
     'proof_copy_u32(l_occ0, lmd_seed, LZFSE_ENCODE_L_SYMBOLS);'),
    ('memcpy(m_occ0, lmd_seed + LZFSE_ENCODE_L_SYMBOLS, sizeof m_occ0);',
     'proof_copy_u32(m_occ0, lmd_seed + LZFSE_ENCODE_L_SYMBOLS, LZFSE_ENCODE_M_SYMBOLS);'),
    ('memcpy(d_occ0, lmd_seed + LZFSE_ENCODE_L_SYMBOLS + LZFSE_ENCODE_M_SYMBOLS, sizeof d_occ0);',
     'proof_copy_u32(d_occ0, lmd_seed + LZFSE_ENCODE_L_SYMBOLS + LZFSE_ENCODE_M_SYMBOLS, LZFSE_ENCODE_D_SYMBOLS);'),
]

TRANSFORMED = {
    'zopt_seed_costs_greedy': 'the three memcpy calls from lmd_seed into the local L, M and D histograms '
                              'become proof_copy_u32 with the same element counts; generate() asserts the '
                              'three shipping statements verbatim. proof_copy_u32 is C memcpy semantics on '
                              'uint32_t arrays and has no enforcing proof.',
}


def generate(source, mutant=None):
    start = source.index('{\n  uint32_t l_occ0[LZFSE_ENCODE_L_SYMBOLS] = {0};')
    end = source.index('\n}\n', start) + 3
    fn = source[start:end]
    for old, new in COPIES:
        assert fn.count(old) == 1, old
        fn = fn.replace(old, new)
    lines = fn.split('\n')

    def before(anchor, text, nth=0):
        hits = [n for n, l in enumerate(lines) if l.strip() == anchor.strip()]
        assert len(hits) > nth, anchor
        lines[hits[nth]:hits[nth]] = text.split('\n')

    before('uint16_t cnt = z->cand_count[pos];', '''      /*@ assert pos * cstride + cstride <= 65536 * cstride && (size_t)pos * cstride == pos * cstride; */''')
    before('while (pos < end_pos) {', '''
  /*@ loop invariant start_pos <= pos <= end_pos;
      loop invariant d_prev0 <= 262139;
      loop assigns pos, run_len, l_total0, d_prev0, l_occ0[0 .. 19], m_occ0[0 .. 19], d_occ0[0 .. 63], lit_occ0[0 .. 255];
      loop variant end_pos - pos;
  */''')
    before('for (uint16_t k = 0; k < cnt; k++) {', '''
      /*@ assert lens == z->cand_len + pos * cstride && dists == z->cand_dist + pos * cstride; */
      /*@ assert pos < (search_end < end_pos ? search_end : end_pos); */
      /*@ loop invariant 0 <= k <= cnt;
          loop invariant 0 <= best_len <= 2359;
          loop invariant 0 <= best_dist <= pos;
          loop assigns k, best_len, best_dist;
          loop variant cnt - k;
      */''')
    before('int32_t l = lens[k] & 0xffff;', '''        /*@ assert 0 <= (lens[k] & 65535) <= 2359 && 1 <= dists[k] <= pos; */''')
    before('if (best_len >= ZOPT_MIN_MATCH_LEN && pos + best_len <= end_pos) {', '''
    /*@ assert 0 <= best_len <= 2359 && 0 <= best_dist <= 65536; */''')
    before('while (Lrem > LZFSE_ENCODE_MAX_L_VALUE) {', '''
      /*@ loop assigns Lrem, l_occ0[0 .. 19], l_total0;
          loop variant Lrem;
      */''', 0)
    before('while (Lrem > LZFSE_ENCODE_MAX_L_VALUE) {', '''
    /*@ loop assigns Lrem, l_occ0[0 .. 19], l_total0;
        loop variant Lrem;
    */''', 1)
    fn = '\n'.join(lines)
    if mutant == 'literal_index_past_table':
        fn = fn.replace('lit_occ0[s->src[pos]]++;', 'lit_occ0[s->src[pos] + 256]++;', 1)
    elif mutant == 'm_symbol_past_table':
        fn = fn.replace('m_occ0[m_base_from_value((uint32_t)best_len)]++;', 'm_occ0[m_base_from_value((uint32_t)best_len) + 20]++;', 1)
    elif mutant == 'd_symbol_past_table':
        fn = fn.replace('d_occ0[lzfse_d_symbol(d_sym_val)]++;', 'd_occ0[lzfse_d_symbol(d_sym_val) + 64]++;', 1)
    elif mutant == 'l_symbol_past_table':
        fn = fn.replace('l_occ0[l_base_from_value(Lrem)]++;', 'l_occ0[l_base_from_value(Lrem) + 20]++;', 1)

    contract = r'''
/*@ requires \valid(s) && \valid(z) && \separated(s, z);
    requires 0 <= s->src_end <= 65536;
    requires \valid_read(s->src + (0 .. s->src_end - 1));
    requires \valid(z->cand_len + (0 .. 65536 * z->cand_capacity - 1));
    requires \valid(z->cand_dist + (0 .. 65536 * z->cand_capacity - 1));
    requires \valid(z->cand_count + (0 .. 65535));
    requires 1 <= z->cand_capacity <= 64;
    requires 0 <= start_pos <= end_pos <= s->src_end;
    requires search_end + 8 <= s->src_end;
    requires (integer)cstride == z->cand_capacity;
'''+C.req(C.cand_clauses('z','cstride','(search_end < end_pos ? search_end : end_pos)'))+r'''
    requires lmd_seed == \null || \valid_read(lmd_seed + (0 .. 103));
    assigns z->costq_lit[0 .. 255], z->costq_l[0 .. 19], z->costq_m[0 .. 19], z->costq_d[0 .. 63];
'''+C.req(C.costq_clauses('z'),'ensures')+r'''
*/
void zopt_seed_costs_greedy(lzfse_encoder_state *s, lzfse_zopt_scratch *z,
                            lzfse_offset start_pos, lzfse_offset end_pos,
                            lzfse_offset search_end, size_t cstride,
                            const uint32_t *lmd_seed) '''
    return (common.DEFINES + HDR + common.TYPES + common.PREDICATES + STUBS + contract + fn)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    source = (root / 'crates/crushlzfse/csrc/lzfse_encode_base.c').read_text()
    output = root / 'harness/build/proofs-frama-lzfse-zopt-seed-greedy'
    output.mkdir(parents=True, exist_ok=True)
    verify('lzfse_zopt_seed_greedy', generate(source), output, ['zopt_seed_costs_greedy'], 10, split=False, timeout=30,
           transformed=TRANSFORMED)
    if args.mutants:
        for m in ('literal_index_past_table', 'm_symbol_past_table', 'd_symbol_past_table', 'l_symbol_past_table'):
            verify('lzfse_zopt_seed_greedy_' + m, generate(source, mutant=m), output, ['zopt_seed_costs_greedy'], 10,
                   False, split=False, timeout=5, parallelism=2, transformed=TRANSFORMED)


if __name__ == '__main__':
    main()
