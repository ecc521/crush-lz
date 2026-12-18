#!/usr/bin/env python3
"""Shipping zopt_dp_forward (one round of the optimal parse's DP) proof."""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import lzfse_zopt_dp_common as C

UNR = C.UNR
FWD_ARRAYS = ['cand_len', 'cand_dist', 'cand_count', 'dp_cost0', 'dp_via_len', 'dp_via_dist', 'dp_nslot', 'dp_slot']
# dp_cost0, dp_via_len, dp_via_dist are written; cand_len and cand_dist are read.
DPW = ('dp_cost0', 'dp_via_len', 'dp_via_dist')
FWD_GROUPS = (('cand_len',) + DPW, ('cand_dist',) + DPW)
LIMIT = '(search_end < end_pos ? search_end : end_pos)'

STUBS = r'''
/*@ requires 0 <= value <= 315;
    assigns \nothing;
    ensures \result < 20;
    ensures value == 0 ==> \result == 0;
    ensures value >= 1 ==> \result >= 1;
*/
uint8_t l_base_from_value(int32_t value);

/*@ requires 0 <= value <= 2359;
    assigns \nothing;
    ensures \result < 20;
*/
uint8_t m_base_from_value(int32_t value);

/*@ requires \valid(dst) && \valid_read(src) && \separated(dst, src);
    assigns *dst;
    ensures *dst == *src;
*/
void copy_slot(lzfse_dp_slot *dst, const lzfse_dp_slot *src);

/*@ requires \valid_read((const uint8_t *)ptr + (0 .. 1));
    assigns \nothing;
*/
uint16_t load2(const void *ptr);

/*@ requires max_length <= 4294967295 - 16;
    requires \valid_read(a + (0 .. (size_t)max_length + 6));
    requires \valid_read(b + (0 .. (size_t)max_length + 6));
    assigns \nothing;
    ensures \result <= max_length;
    ensures length <= max_length ==> \result >= length;
*/
uint32_t match_extend(const uint8_t *a, const uint8_t *b, uint32_t length, uint32_t max_length);
'''


def cslot(q, i='i', live0=None):
    live0 = live0 or f'c0 < {UNR}'
    return (f'0 <= cand[{q}].bucket < 20 && 0 <= cand[{q}].run_len <= 315 && '
            f'{C.lo(i)} <= cand[{q}].cost <= {C.hi(i)} && (cand[{q}].bucket == 0 ==> ({live0}))')


def generate(source, mutant=None):
    start = source.index('{\n  int32_t *__restrict const dp_cost0 = z->dp_cost0;')
    end = source.index('\n}\n', start) + 3
    fn = source[start:end]
    lines = fn.split('\n')

    def find(anchor, nth=0):
        hits = [n for n, l in enumerate(lines) if l.strip() == anchor.strip()]
        assert len(hits) > nth, (anchor, len(hits))
        return hits[nth]

    def before(anchor, text, nth=0):
        n = find(anchor, nth)
        lines[n:n] = text.split('\n')

    core = C.core_clauses('z', 'start_pos', 'end_pos')
    live_i = f'i == start_pos || dp_cost0[i - 1] < {UNR}'
    live_next = f'dp_cost0[i] < {UNR}'

    # row reset
    before('for (lzfse_offset i = start_pos + 1; i <= end_pos; i++) {', f'''
  /*@ loop invariant start_pos + 1 <= i <= end_pos + 1;
      loop invariant \\forall integer p; start_pos + 1 <= p < i ==> dp_cost0[p] == {UNR} && dp_nslot[p] == 0;
      loop assigns i, dp_cost0[start_pos + 1 .. end_pos], dp_nslot[start_pos + 1 .. end_pos];
      loop variant end_pos + 1 - i;
  */''')
    before('for (int m = 0; m <= LZFSE_ENCODE_MAX_M_VALUE; m++)', '''
  /*@ loop invariant 0 <= m <= 2360;
      loop invariant \\forall integer k; 0 <= k < m ==> 0 <= costq_m_len[k] <= 6144;
      loop assigns m, costq_m_len[0 .. 2359];
      loop variant 2360 - m;
  */''')
    before('for (int l = 0; l <= LZFSE_ENCODE_MAX_L_VALUE; l++) {', '''
  /*@ loop invariant 0 <= l <= 316;
      loop invariant \\forall integer k; 0 <= k < l ==> 0 <= l_sym_len[k] < 20 && 0 <= costq_l_len[k] <= 6144;
      loop invariant \\forall integer k; 1 <= k < l ==> l_sym_len[k] >= 1;
      loop assigns l, l_sym_len[0 .. 315], costq_l_len[0 .. 315];
      loop variant 316 - l;
  */''')
    before('const int32_t *lens_ptr = cand_len + (size_t)start_pos * cstride;',
           '  /*@ assert dp_cost0[start_pos] == 0 && dp_nslot[start_pos] == 0; */\n'
           '  /*@ assert (size_t)start_pos * cstride == start_pos * cstride && 0 <= start_pos * cstride <= 65536 * cstride; */')

    main_inv = f'''
  /*@ loop invariant start_pos <= i <= end_pos;
      loop invariant lens_ptr == cand_len + i * cstride && dists_ptr == cand_dist + i * cstride;
      loop invariant i * cstride <= 65536 * cstride;
{C.inv(core, '      ')}
      loop invariant {C.reach_clause('z', 'start_pos', 'i')};
      loop invariant \\forall integer k; 0 <= k <= 2359 ==> 0 <= costq_m_len[k] <= 6144;
      loop invariant \\forall integer k; 0 <= k <= 315 ==> 0 <= l_sym_len[k] < 20 && 0 <= costq_l_len[k] <= 6144;
      loop invariant \\forall integer k; 1 <= k <= 315 ==> l_sym_len[k] >= 1;
      loop assigns i, lens_ptr, dists_ptr,
                   dp_cost0[start_pos .. end_pos], dp_via_len[start_pos .. end_pos],
                   dp_via_dist[start_pos .. end_pos], dp_nslot[start_pos .. end_pos],
                   z->dp_slot[(start_pos + 1) * z->dp_nslots .. (end_pos + 1) * z->dp_nslots - 1];
      loop variant end_pos - i;
  */'''
    before('for (lzfse_offset i = start_pos; i < end_pos; i++, lens_ptr += cstride, dists_ptr += cstride) {', main_inv)

    def rowhint(p):
        return (f'/*@ assert (size_t){p} * dp_nslots == {p} * z->dp_nslots && 0 <= {p} * z->dp_nslots && '
                f'{p} * z->dp_nslots + z->dp_nslots <= (end_pos + 1) * z->dp_nslots; */')

    d = [n for n, l in enumerate(lines) if 'const lzfse_dp_slot *row = dp_slot + (size_t)i * dp_nslots;' in l]
    assert len(d) == 1
    lines[d[0]:d[0]] = ['      ' + rowhint('i')]
    d = [n for n, l in enumerate(lines) if 'lzfse_dp_slot *next_row = dp_slot + (size_t)(i + 1) * dp_nslots;' in l]
    assert len(d) == 1
    lines[d[0]:d[0]] = ['      ' + rowhint('(i + 1)')]

    # pass 1
    before('for (int t = 0; t < ns; t++) {', f'''
      /*@ assert row == z->dp_slot + i * z->dp_nslots && ns == z->dp_nslot[i]; */
      /*@ assert {C.row_text('row', 'ns', C.lo('i'), C.hi('i'), live_i)}; */
      /*@ loop invariant 0 <= t <= ns;
          loop invariant ncand == t + (c0 < 2147352575 ? 1 : 0);
          loop invariant 0 <= ncand <= 21;
          loop invariant \\forall integer q; 0 <= q < ncand ==> ({cslot('q')});
          loop invariant ncand == 0 ==> best_b == -1 && best_here == {UNR};
          loop invariant ncand > 0 ==> best_b >= 0 && {C.lo('i')} <= best_here <= {C.hi('i')};
          loop assigns t, ncand, best_here, best_b, best_ld, cand[0 .. 20];
          loop variant ns - t;
      */''')
    before('for (int t = 1; t < ncand; t++) if (cand[t].cost >= cand[drop].cost) drop = t;', '''
        /*@ loop invariant 1 <= t <= ncand && 0 <= drop < ncand;
            loop assigns t, drop;
            loop variant ncand - t;
        */''')
    before('for (int t = drop; t + 1 < ncand; t++) copy_slot(&cand[t], &cand[t + 1]);', f'''
        /*@ loop invariant drop <= t < ncand;
            loop invariant \\forall integer q; 0 <= q < ncand ==> ({cslot('q')});
            loop assigns t, cand[0 .. 20];
            loop variant ncand - t;
        */''')
    before('// Pass 2: the literal steps, over the survivors.', f'''
    /*@ assert (best_b >= 0) <==> (ncand > 0); */
    /*@ assert best_b >= 0 ==> {C.lo('i')} <= best_here <= {C.hi('i')}; */
    /*@ assert \\forall integer q; 0 <= q < ncand ==> ({cslot('q', live0=f'dp_cost0[i] < {UNR}')}); */''')

    # pass 2
    before('for (int ci = 0; ci < ncand; ci++) {', f'''
      /*@ assert next_row == z->dp_slot + (i + 1) * z->dp_nslots && next_ns == z->dp_nslot[i + 1]; */
      /*@ assert {C.row_text('next_row', 'next_ns', C.lo('i + 1'), C.hi('i + 1'), live_next).replace('(i + 1) - start_pos', 'i + 1 - start_pos')}; */
      /*@ loop invariant 0 <= ci <= ncand;
          loop invariant ci > 0 ==> next_ns >= 1;
          loop invariant 0 <= next_ns <= z->dp_nslots;
          loop invariant next_row == z->dp_slot + (i + 1) * z->dp_nslots;
          loop invariant {C.row_text('next_row', 'next_ns', C.lo('i + 1'), C.hi('i + 1'), live_next)};
          loop assigns ci, next_ns, next_row[0 .. z->dp_nslots - 1];
          loop variant ncand - ci;
      */''')
    before('int t = 0;', f'''
        /*@ assert 1 <= newb < 20 && 1 <= newR <= 315 && {C.lo('i + 1')} <= newc <= {C.hi('i + 1')}; */''')
    before('while (t < next_ns && next_row[t].bucket < (int8_t)newb) t++;', '''
        /*@ loop invariant 0 <= t <= next_ns;
            loop assigns t;
            loop variant next_ns - t;
        */''')
    shift_slot = C.slot_text('next_row', 'q', C.lo('i + 1'), C.hi('i + 1'), live_next)
    before('for (int u = next_ns; u > t; u--) copy_slot(&next_row[u], &next_row[u - 1]);', f'''
          /*@ loop invariant t <= u <= next_ns;
              loop invariant \\forall integer q; 0 <= q <= next_ns ==> (q != next_ns || u < next_ns) ==> ({shift_slot});
              loop assigns u, next_row[0 .. z->dp_nslots - 1];
              loop variant u - t;
          */''')

    # match steps
    inv_core = C.inv(core, '              ')
    match_common = (inv_core + f'\n              loop invariant {C.reach_clause("z", "start_pos", "i")};')
    before('for (int32_t m = rlo; m <= rhi; m++) {', f'''
          /*@ loop invariant rlo <= m <= rhi + 1;
{match_common}
              loop assigns m, cost0_i[rlo .. rhi], via_len_i[rlo .. rhi], via_dist_i[rlo .. rhi];
              loop variant rhi + 1 - m;
          */''')
    before('for (uint16_t k = 0; k < cnt; k++) {', f'''
        /*@ loop invariant 0 <= k <= cnt;
{match_common}
            loop assigns k, dp_cost0[i + 1 .. end_pos], dp_via_len[i + 1 .. end_pos], dp_via_dist[i + 1 .. end_pos];
            loop variant cnt - k;
        */''')
    before('for (int32_t m = m_lo; m <= m_hi; m++) {', f'''
          /*@ loop invariant m_lo <= m <= m_hi + 1;
{match_common}
              loop assigns m, cost0_i[m_lo .. m_hi], via_len_i[m_lo .. m_hi], via_dist_i[m_lo .. m_hi];
              loop variant m_hi + 1 - m;
          */''')
    fn = '\n'.join(lines)

    lim = LIMIT
    contract = f'''
/*@ requires \\valid(s) && \\separated(s, z);
{C.req(C.layout_clauses('z', FWD_ARRAYS, FWD_GROUPS))}
{C.req(C.costq_clauses('z'))}
    requires 0 <= s->src_end <= 65536;
    requires \\valid_read(s->src + (0 .. s->src_end - 1));
    requires \\separated(s->src + (0 .. s->src_end - 1), z, z->dp_nslot + (0 .. 65536));
    requires 0 <= start_pos <= end_pos <= s->src_end;
    requires search_end + 8 <= s->src_end;
    requires (integer)cstride == z->cand_capacity;
    requires 1 <= max_live <= z->dp_nslots;
    requires 0 <= tuple_tax <= 4096;
    requires bucket0 == 0 && 0 <= maxb < 20;
{C.req(C.cand_clauses('z', 'cstride', lim))}
    assigns z->dp_cost0[start_pos .. end_pos],
            z->dp_via_len[start_pos .. end_pos],
            z->dp_via_dist[start_pos .. end_pos],
            z->dp_nslot[start_pos .. end_pos],
            z->dp_slot[(start_pos + 1) * z->dp_nslots .. (end_pos + 1) * z->dp_nslots - 1];
{C.req(core, 'ensures')}
    ensures {C.reach_clause('z', 'start_pos', 'end_pos')};
*/
void zopt_dp_forward(lzfse_encoder_state *s, lzfse_zopt_scratch *z,
                     lzfse_offset start_pos, lzfse_offset end_pos,
                     lzfse_offset search_end, size_t cstride,
                     int max_live, int32_t tuple_tax,
                     const uint8_t bucket0, const uint8_t maxb) '''
    return C.DEFINES + C.TYPES + C.PREDICATES + STUBS + contract + fn


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    source = (root / 'crates/crushlzfse/csrc/lzfse_encode_base.c').read_text()
    output = root / 'harness/build/proofs-frama-lzfse-zopt-dp-forward'
    output.mkdir(parents=True, exist_ok=True)
    verify('lzfse_zopt_dp_forward', generate(source), output, ['zopt_dp_forward'], 10, split=False,
           timeout=int(__import__('os').environ.get('DP_TIMEOUT', 60)))


if __name__ == '__main__':
    main()
