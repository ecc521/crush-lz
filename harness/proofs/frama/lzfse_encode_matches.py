#!/usr/bin/env python3
"""Shipping lzfse_encode_matches over any block the block invariant allows.

Proves memory safety and the contract of the FSE back end for every
n_matches <= 10000 and n_literals <= 40000 - 16, with the quantified block
invariant as the precondition. The body is proved as five functions composed
by contract: the normalizations, the header and table building, and the
literal and LMD payload blocks are each the shipping statements, cut out by
generate() and proved against their own contracts; the rest stays in
lzfse_encode_matches. Callees are contracts, each proved elsewhere against
the same text: the normalizer's by fse_normalize_freq.py, the table
builder's and one encoder step's by lzfse_fast_encoder_table.py (x86-64
entry layout; the lzfse_fast_encoder_entry CBMC targets cover both), the
table search's by lzfse_table_search.py, the symbol maps' by the
lzfse_encode_symbols CBMC target and the v1-to-v2 header writers' by the
lzfse_encode_v1_header CBMC target. Those contracts state tables with
entry_ok_i, which this script declares without a body or axioms: nothing here
depends on what it means.
"""
from pathlib import Path
import argparse
import re
import sys
sys.dont_write_bytecode = True
from wp_common import verify
from lzfse_fast_encoder_table import TABLE_LOGIC, BUILDER_CONTRACT, STEP_CONTRACT
from lzfse_table_search import TABLE_SEARCH_CONTRACT
from fse_normalize_freq import NORMALIZE_LOGIC, NORMALIZE_CONTRACT

# entry_ok_i's body matters only to the builder and step proofs; here it is an
# opaque predicate (no axioms), so table frames reduce to equal entries.
ENTRY_OK_BODY = TABLE_LOGIC[TABLE_LOGIC.index('/*@ predicate entry_ok_i'):TABLE_LOGIC.index('    predicate entry_ok(')]
ABSTRACT_TABLE_LOGIC = TABLE_LOGIC.replace(
    ENTRY_OK_BODY,
    '/*@ axiomatic EntryOk { predicate entry_ok_i(integer dnb, integer dstate, integer n); }\n')

HEADER = r'''
#include <stdint.h>
#include <stddef.h>

#define LZFSE_STATUS_OK 0
#define LZFSE_STATUS_DST_FULL -2
#define LZFSE_MATCHES_PER_BLOCK 10000
#define LZFSE_LITERALS_PER_BLOCK (4 * LZFSE_MATCHES_PER_BLOCK)
#define LZFSE_ENCODE_L_STATES 64
#define LZFSE_ENCODE_M_STATES 64
#define LZFSE_ENCODE_D_STATES 256
#define LZFSE_ENCODE_LITERAL_STATES 1024
#define LZFSE_STATS_WORDS (LZFSE_ENCODE_L_SYMBOLS + LZFSE_ENCODE_M_SYMBOLS + LZFSE_ENCODE_D_SYMBOLS)

typedef int64_t lzfse_offset;
typedef int32_t fse_bit_count;
/* The x86-64 entry layout, the one lzfse_fast_encoder_table.py proves. */
typedef struct { uint32_t dnb, dstate; } lzfse_fast_encoder_entry;
typedef uint32_t lzfse_fast_state;
typedef struct { uint64_t accum; fse_bit_count accum_nbits; } fse_out_stream;

typedef struct {
  uint8_t *ts_sym;
  int32_t table_search;
} lzfse_zopt_scratch;

/* The fields lzfse_encode_matches reads or writes. */
typedef struct {
  lzfse_offset src_literal;
  uint8_t *dst;
  uint8_t *dst_begin;
  uint8_t *dst_end;
  lzfse_zopt_scratch *zopt;
  uint32_t *lmd_stats;
  uint32_t n_matches;
  uint32_t n_literals;
  uint32_t l_values[LZFSE_MATCHES_PER_BLOCK];
  uint32_t m_values[LZFSE_MATCHES_PER_BLOCK];
  uint32_t d_values[LZFSE_MATCHES_PER_BLOCK];
  uint8_t literals[LZFSE_LITERALS_PER_BLOCK];
} lzfse_encoder_state;

/*@ predicate BLOCK_VALUES_OK(lzfse_encoder_state *s) =
      \forall integer i; 0 <= i < s->n_matches ==>
        s->l_values[i] <= 315 && s->m_values[i] <= 2359 && s->d_values[i] <= 262139;
*/

/*@ axiomatic Sums {
      logic integer rsum16{L}(uint16_t *a, integer n) reads a[0 .. n - 1];
      logic integer rsum32{L}(uint32_t *a, integer n) reads a[0 .. n - 1];
      axiom rsum16_zero{L}: \forall uint16_t *a; rsum16(a, 0) == 0;
      axiom rsum16_step{L}: \forall uint16_t *a, integer n; 0 <= n ==>
        rsum16(a, n + 1) == rsum16(a, n) + a[n];
      axiom rsum32_zero{L}: \forall uint32_t *a; rsum32(a, 0) == 0;
      axiom rsum32_step{L}: \forall uint32_t *a, integer n; 0 <= n ==>
        rsum32(a, n + 1) == rsum32(a, n) + a[n];
      axiom rsum16_frame{L1,L2}: \forall uint16_t *a, integer n;
        (\forall integer j; 0 <= j < n ==> \at(a[j], L1) == \at(a[j], L2)) ==>
        rsum16{L1}(a, n) == rsum16{L2}(a, n);
    }
    predicate byte_value(integer y) = 0 <= y <= 255;
    axiomatic Bits {
      axiom low2: \forall integer x; 0 <= x <= 0xFFFFFFFF ==> (x & 3) == x % 4;
      axiom low8: \forall integer x; byte_value(255 & x);
    }
    lemma low8_nonneg: \forall integer x; 0 <= (255 & x);
    lemma low8_le: \forall integer x; (255 & x) <= 255;
    lemma mask8_small: \forall integer x; 0 <= x < 64 ==> (x & 0xFFFFFFF8) == x - x % 8;
    lemma shr3_small: \forall integer x; 0 <= x < 64 ==> (x >> 3) == x / 8;
    lemma shr24_byte: \forall integer x; 0 <= x <= 0xFFFFFFFF ==> (x >> 24) <= 255;
*/
TABLE_LOGIC_HERE

/* fse_normalize_freq.py proves this contract of the shipping body. */
NORMALIZE_CONTRACT_HERE
void fse_normalize_freq(int nstates, int nsymbols, const uint32_t *t, uint16_t *freq);

/* lzfse_encode_symbols proves the symbol maps index their tables. */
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

/* lzfse_table_search.py proves this contract of the shipping body. */
TABLE_SEARCH_CONTRACT_HERE
void lzfse_table_search(lzfse_encoder_state *s, lzfse_compressed_block_header_v1 *h);

/* Byte-based header boundaries: the shipping casts dst to the v2 header.
   The lzfse_encode_v1_header CBMC target proves both on the cast. */
/*@ requires \valid(out + (0 .. sizeof(lzfse_compressed_block_header_v2) - 1));
    requires \valid_read(in);
    requires \separated(out + (0 .. sizeof(lzfse_compressed_block_header_v2) - 1), in);
    assigns out[0 .. sizeof(lzfse_compressed_block_header_v2) - 1];
    ensures 0 <= \result <= sizeof(lzfse_compressed_block_header_v2);
*/
size_t proof_encode_v1_freq_table(uint8_t *out, const lzfse_compressed_block_header_v1 *in);
/*@ requires \valid(out + (0 .. 31));
    requires \valid_read(in);
    requires \separated(out + (0 .. 31), in);
    requires -7 <= in->literal_bits <= 0 && -7 <= in->lmd_bits <= 0;
    assigns out[0 .. 31];
*/
void proof_encode_v1_state(uint8_t *out, const lzfse_compressed_block_header_v1 *in);

/* lzfse_fast_encoder_table.py proves these two contracts of the shipping bodies. */
BUILDER_CONTRACT_HERE
void lzfse_fast_encoder_table(int nstates, int nsymbols, const uint16_t *freq,
                              lzfse_fast_encoder_entry *t);
STEP_CONTRACT_HERE
void lzfse_fast_encode(lzfse_fast_state *state, const lzfse_fast_encoder_entry *t,
                       uint64_t *accum, uint32_t *accum_nbits, uint32_t symbol);

/*@ requires \valid_read(p + (0 .. 3));
    assigns \nothing;
*/
uint32_t load4(const uint8_t *p);
/*@ requires \valid(p + (0 .. 7));
    assigns p[0 .. 7];
*/
void store8(uint8_t *p, uint64_t data);
/*@ requires \valid(p + (0 .. 7));
    requires \valid_read(q);
    requires \separated(p + (0 .. 7), q);
    assigns p[0 .. 7];
*/
void proof_memcpy8(uint8_t *p, const uint64_t *q);
/*@ requires c == 0 && n == 4 * 20 && \valid(p + (0 .. 19));
    assigns p[0 .. 19];
    ensures \forall integer k; 0 <= k < 20 ==> p[k] == 0;
*/
void proof_zero_l_occ(uint32_t *p, int c, size_t n);
/*@ requires c == 0 && n == 4 * 20 && \valid(p + (0 .. 19));
    assigns p[0 .. 19];
    ensures \forall integer k; 0 <= k < 20 ==> p[k] == 0;
*/
void proof_zero_m_occ(uint32_t *p, int c, size_t n);
/*@ requires c == 0 && n == 4 * 64 && \valid(p + (0 .. 63));
    assigns p[0 .. 63];
    ensures \forall integer k; 0 <= k < 64 ==> p[k] == 0;
*/
void proof_zero_d_occ(uint32_t *p, int c, size_t n);
/*@ requires c == 0 && n == 4 * 4 * 256 && \valid(p + (0 .. 3));
    assigns p[0 .. 3][0 .. 255];
    ensures \forall integer r, k; 0 <= r < 4 && 0 <= k < 256 ==> p[r][k] == 0;
*/
void proof_zero_literal_occ(uint32_t (*p)[256], int c, size_t n);
/* Each occupancy clear, as typed zero stores of the array's size. */
#define memset(p, c, n) proof_zero_##p((p), (c), (n))
'''

# The shipping bit writers, each with the contract the loops use.
WRITERS = r'''
/*@ requires \valid(accum) && \valid(accum_nbits) && \separated(accum, accum_nbits);
    requires *accum_nbits < 64 && *accum_nbits + nbits <= 64;
    assigns *accum, *accum_nbits;
    ensures *accum_nbits == \old(*accum_nbits) + nbits;
*/
void lzfse_fast_push(uint64_t *accum, uint32_t *accum_nbits, uint32_t nbits, uint32_t bits) {
  *accum |= (uint64_t)bits << *accum_nbits;
  *accum_nbits += nbits;
}

/*@ requires \valid(accum) && \valid(accum_nbits) && \valid(buf) && \valid(*buf + (0 .. 7));
    requires \separated(accum, accum_nbits, buf, *buf + (0 .. 7));
    requires *accum_nbits < 64;
    assigns *accum, *accum_nbits, *buf, (*buf)[0 .. 7];
    ensures *buf == \old(*buf) + (\old(*accum_nbits) / 8);
    ensures *accum_nbits == \old(*accum_nbits) % 8;
*/
void lzfse_fast_flush(uint64_t *accum, uint32_t *accum_nbits, uint8_t **buf) {
  uint32_t nbits = *accum_nbits & ~7u;
  store8(*buf, *accum);
  *buf += nbits >> 3;
  *accum >>= nbits;
  *accum_nbits -= nbits;
}

/*@ requires \valid(s) && \valid(pbuf) && \valid(*pbuf + (0 .. 7));
    requires \separated(s, pbuf, *pbuf + (0 .. 7));
    requires 0 <= s->accum_nbits <= 63;
    assigns s->accum, s->accum_nbits, *pbuf, (*pbuf)[0 .. 7];
    ensures \old(*pbuf) <= *pbuf <= \old(*pbuf) + 8 && \base_addr(*pbuf) == \base_addr(\old(*pbuf));
    ensures -7 <= s->accum_nbits <= 0;
*/
void fse_out_finish(fse_out_stream *s, uint8_t **pbuf) {
  fse_bit_count nbits = (s->accum_nbits + 7) & -8;
  proof_memcpy8(*pbuf, &(s->accum));
  *pbuf += (nbits >> 3);
  s->accum = 0;
  s->accum_nbits -= nbits;
}
'''

CONTRACT = r'''
/*@ requires \valid(s);
    requires s->n_matches <= LZFSE_MATCHES_PER_BLOCK;
    requires s->n_literals <= LZFSE_LITERALS_PER_BLOCK - 16;
    requires BLOCK_VALUES_OK(s);
    requires s->dst_begin <= s->dst <= s->dst_end && \object_pointer(s->dst_begin);
    requires \base_addr(s->dst) == \base_addr(s->dst_begin) == \base_addr(s->dst_end);
    requires \valid(s->dst_begin + (0 .. s->dst_end - s->dst_begin - 1));
    requires s->lmd_stats == \null || \valid(s->lmd_stats + (0 .. LZFSE_STATS_WORDS - 1));
    requires s->zopt == \null || \valid(s->zopt);
    requires s->zopt != \null && s->zopt->ts_sym != \null ==>
               \valid(s->zopt->ts_sym + (0 .. 3 * LZFSE_MATCHES_PER_BLOCK - 1));
    requires \separated(s, s->dst_begin + (0 .. s->dst_end - s->dst_begin - 1));
    requires s->lmd_stats != \null ==>
               \separated(s->lmd_stats + (0 .. LZFSE_STATS_WORDS - 1), s,
                          s->dst_begin + (0 .. s->dst_end - s->dst_begin - 1));
    requires s->zopt != \null ==>
               \separated(s->zopt, s, s->dst_begin + (0 .. s->dst_end - s->dst_begin - 1));
    requires s->zopt != \null && s->zopt->ts_sym != \null ==>
               \separated(s->zopt->ts_sym + (0 .. 3 * LZFSE_MATCHES_PER_BLOCK - 1), s, s->zopt,
                          s->dst_begin + (0 .. s->dst_end - s->dst_begin - 1));
    requires s->zopt != \null && s->zopt->ts_sym != \null && s->lmd_stats != \null ==>
               \separated(s->zopt->ts_sym + (0 .. 3 * LZFSE_MATCHES_PER_BLOCK - 1),
                          s->lmd_stats + (0 .. LZFSE_STATS_WORDS - 1));
    assigns s->dst, s->n_matches, s->n_literals,
            s->literals[0 .. LZFSE_LITERALS_PER_BLOCK - 1],
            s->dst_begin[0 .. s->dst_end - s->dst_begin - 1],
            s->lmd_stats[0 .. LZFSE_STATS_WORDS - 1],
            s->zopt->ts_sym[0 .. 3 * LZFSE_MATCHES_PER_BLOCK - 1];
    ensures \result == LZFSE_STATUS_OK || \result == LZFSE_STATUS_DST_FULL;
    ensures s->dst_begin <= s->dst <= s->dst_end;
    ensures \result == LZFSE_STATUS_OK ==> s->n_matches == 0 && s->n_literals == 0;
    ensures \result == LZFSE_STATUS_DST_FULL ==>
              s->n_matches == \old(s->n_matches) && s->n_literals == \old(s->n_literals) &&
              s->dst == \old(s->dst);
    ensures BLOCK_VALUES_OK(s);
*/
'''

# Each rewrite: (shipping text, replacement). Replacements only add ACSL,
# except where TRANSFORMED says otherwise.
LITERAL_OPEN_TEXT = '  {\n    uint64_t accum = 0;\n    uint32_t accum_nbits = 0;\n    lzfse_fast_state state0'
LMD_OPEN_TEXT = '  {\n    uint64_t accum = 0;\n    uint32_t accum_nbits = 0;\n    lzfse_fast_state l_state'

REWRITES = [
    ('  lzfse_compressed_block_header_v2 *header2 = 0;\n',
     '  uint8_t *header2 = 0;\n'),
    ('  header2 = (lzfse_compressed_block_header_v2 *)(s->dst);\n',
     '  header2 = s->dst;\n'),
    ('  s->dst += lzfse_encode_v1_freq_table(header2, &header1);\n',
     '  s->dst += proof_encode_v1_freq_table(header2, &header1);\n'),
    ('  lzfse_encode_v1_state(header2, &header1);\n',
     '  proof_encode_v1_state(header2, &header1);\n'),
    ('#if defined(__GNUC__) || defined(__clang__)\n'
     '    __asm__("" : "+r"(l_sym), "+r"(m_sym)); // held in registers, not rebuilt per match\n'
     '#endif\n', ''),
    ('    uint32_t l_symbol = l_sym[l_value];\n',
     '    uint32_t l_symbol = l_base_from_value((int32_t)l_value);\n'),
    ('    uint32_t m_symbol = m_sym[m_value];\n',
     '    uint32_t m_symbol = m_base_from_value((int32_t)m_value);\n'),
    ('    const uint8_t *l_sym = l_sym_from_value, *m_sym = m_sym_from_value;\n', ''),
    # Padding loop.
    ('  while (s->n_literals & 3) {\n',
     '''  /*@ loop invariant n_literals0 <= s->n_literals <= n_literals0 + 3;
      loop invariant s->n_literals - n_literals0 <= (4 - n_literals0 % 4) % 4;
      loop assigns s->n_literals, s->literals[0 .. LZFSE_LITERALS_PER_BLOCK - 1];
      loop variant n_literals0 + 3 - s->n_literals;
  */
  while (s->n_literals & 3) {
'''),
    # Match tally.
    ('  for (uint32_t i = 0; i < n_matches; i++) {\n    uint32_t l = l_values[i]',
     '''  /*@ loop invariant 0 <= i <= n_matches;
      loop invariant d_prev <= 262139;
      loop invariant \\forall integer k; 0 <= k < 20 ==> l_occ[k] <= i;
      loop invariant \\forall integer k; 0 <= k < 20 ==> m_occ[k] <= i;
      loop invariant \\forall integer k; 0 <= k < 64 ==> d_occ[k] <= i;
      loop assigns i, l_sum, m_sum, d_prev, l_occ[0 .. 19], m_occ[0 .. 19], d_occ[0 .. 63];
      loop variant n_matches - i;
  */
  for (uint32_t i = 0; i < n_matches; i++) {
    uint32_t l = l_values[i]'''),
    # Literal tally.
    ('  for (uint32_t i = 0; i < n_literals; i += 4) {\n',
     '''  /*@ loop invariant 0 <= i <= n_literals && i % 4 == 0;
      loop invariant \\forall integer r, c; 0 <= r < 4 && 0 <= c < 256 ==> literal_occ[r][c] <= i / 4;
      loop assigns i, literal_occ[0 .. 3][0 .. 255];
      loop variant n_literals - i;
  */
  for (uint32_t i = 0; i < n_literals; i += 4) {
'''),
    ('  for (int c = 0; c < LZFSE_ENCODE_LITERAL_SYMBOLS; c++)\n    literal_occ[0][c] +=',
     '''  /*@ loop invariant 0 <= c <= 256;
      loop invariant \\forall integer j; 0 <= j < c ==> literal_occ[0][j] <= n_literals;
      loop invariant \\forall integer j; c <= j < 256 ==> literal_occ[0][j] <= n_literals / 4;
      loop invariant \\forall integer r, j; 1 <= r < 4 && 0 <= j < 256 ==> literal_occ[r][j] <= n_literals / 4;
      loop assigns c, literal_occ[0][0 .. 255];
      loop variant 256 - c;
  */
  for (int c = 0; c < LZFSE_ENCODE_LITERAL_SYMBOLS; c++)
    literal_occ[0][c] +='''),
    ('  if ((size_t)(s->dst_end - s->dst) < sizeof(lzfse_compressed_block_header_v2))\n',
     '''  //@ assert s->n_matches == n_matches && s->n_literals == n_literals && BLOCK_VALUES_OK(s);
  if ((size_t)(s->dst_end - s->dst) < sizeof(lzfse_compressed_block_header_v2))
'''),
    ('  fse_normalize_freq(LZFSE_ENCODE_L_STATES,',
     '''  //@ ghost proof_rsum32_le(l_occ, 20);
  //@ ghost proof_rsum32_le(m_occ, 20);
  //@ ghost proof_rsum32_le(d_occ, 64);
  //@ ghost proof_rsum32_le(&literal_occ[0][0], 256);
  fse_normalize_freq(LZFSE_ENCODE_L_STATES,'''),
    ('  fse_normalize_freq(LZFSE_ENCODE_M_STATES,',
     '''  //@ ghost after_l: ;
  fse_normalize_freq(LZFSE_ENCODE_M_STATES,'''),
    ('  fse_normalize_freq(LZFSE_ENCODE_D_STATES,',
     '''  //@ assert \\forall integer j; 0 <= j < 20 ==> header1.l_freq[j] == \\at(header1.l_freq[j], after_l);
  //@ assert rsum16(&header1.l_freq[0], 20) == \\at(rsum16(&header1.l_freq[0], 20), after_l);
  //@ ghost after_m: ;
  fse_normalize_freq(LZFSE_ENCODE_D_STATES,'''),
    ('  fse_normalize_freq(LZFSE_ENCODE_LITERAL_STATES,',
     '''  //@ assert \\forall integer j; 0 <= j < 20 ==> header1.l_freq[j] == \\at(header1.l_freq[j], after_m);
  //@ assert \\forall integer j; 0 <= j < 20 ==> header1.m_freq[j] == \\at(header1.m_freq[j], after_m);
  //@ assert rsum16(&header1.l_freq[0], 20) == \\at(rsum16(&header1.l_freq[0], 20), after_m);
  //@ assert rsum16(&header1.m_freq[0], 20) == \\at(rsum16(&header1.m_freq[0], 20), after_m);
  //@ ghost after_d: ;
  fse_normalize_freq(LZFSE_ENCODE_LITERAL_STATES,'''),
    ('  if (s->zopt && s->zopt->ts_sym)\n',
     '''  //@ assert \\forall integer j; 0 <= j < 20 ==> header1.l_freq[j] == \\at(header1.l_freq[j], after_d);
  //@ assert \\forall integer j; 0 <= j < 20 ==> header1.m_freq[j] == \\at(header1.m_freq[j], after_d);
  //@ assert \\forall integer j; 0 <= j < 64 ==> header1.d_freq[j] == \\at(header1.d_freq[j], after_d);
  //@ assert rsum16(&header1.l_freq[0], 20) == \\at(rsum16(&header1.l_freq[0], 20), after_d);
  //@ assert rsum16(&header1.m_freq[0], 20) == \\at(rsum16(&header1.m_freq[0], 20), after_d);
  //@ assert rsum16(&header1.d_freq[0], 64) == \\at(rsum16(&header1.d_freq[0], 64), after_d);
  //@ assert s->n_matches == n_matches && s->n_literals == n_literals && BLOCK_VALUES_OK(s);
  if (s->zopt && s->zopt->ts_sym)
'''),
    # Encoder tables: carry each table's state count across the later writes.
    ('  lzfse_fast_encoder_table(LZFSE_ENCODE_M_STATES,',
     '''  //@ assert s->n_matches == n_matches && s->n_literals == n_literals && BLOCK_VALUES_OK(s);
  //@ ghost built_l: ;
  lzfse_fast_encoder_table(LZFSE_ENCODE_M_STATES,'''),
    ('  lzfse_fast_encoder_table(LZFSE_ENCODE_D_STATES,',
     '''
  //@ assert \\forall integer j; 0 <= j < 20 ==> l_encoder[j] == \\at(l_encoder[j], built_l);
  //@ assert fast_table(&l_encoder[0], 20, 64);
  //@ ghost built_m: ;
  lzfse_fast_encoder_table(LZFSE_ENCODE_D_STATES,'''),
    ('  lzfse_fast_encoder_table(LZFSE_ENCODE_LITERAL_STATES,',
     '''
  //@ assert \\forall integer j; 0 <= j < 20 ==> l_encoder[j] == \\at(l_encoder[j], built_m);
  //@ assert \\forall integer j; 0 <= j < 20 ==> m_encoder[j] == \\at(m_encoder[j], built_m);
  //@ assert fast_table(&l_encoder[0], 20, 64);
  //@ assert fast_table(&m_encoder[0], 20, 64);
  //@ ghost built_d: ;
  lzfse_fast_encoder_table(LZFSE_ENCODE_LITERAL_STATES,'''),
    ('  lzfse_fast_encoder_table(LZFSE_ENCODE_LITERAL_STATES, LZFSE_ENCODE_LITERAL_SYMBOLS, header1.literal_freq, literal_encoder);\n',
     '''  lzfse_fast_encoder_table(LZFSE_ENCODE_LITERAL_STATES, LZFSE_ENCODE_LITERAL_SYMBOLS, header1.literal_freq, literal_encoder);
  //@ assert \\forall integer j; 0 <= j < 20 ==> l_encoder[j] == \\at(l_encoder[j], built_d);
  //@ assert \\forall integer j; 0 <= j < 20 ==> m_encoder[j] == \\at(m_encoder[j], built_d);
  //@ assert \\forall integer j; 0 <= j < 64 ==> d_encoder[j] == \\at(d_encoder[j], built_d);
  //@ assert fast_table(&l_encoder[0], 20, 64);
  //@ assert fast_table(&m_encoder[0], 20, 64);
  //@ assert fast_table(&d_encoder[0], 64, 256);
'''),
    (LITERAL_OPEN_TEXT,
     '''  //@ ghost built_lit: ;
  //@ assert s->n_matches == n_matches && s->n_literals == n_literals && BLOCK_VALUES_OK(s);
''' + LITERAL_OPEN_TEXT),
    (LMD_OPEN_TEXT,
     '''
  //@ assert fast_table(&l_encoder[0], 20, 64);
  //@ assert fast_table(&m_encoder[0], 20, 64);
  //@ assert fast_table(&d_encoder[0], 64, 256);
  //@ assert s->n_matches == n_matches && s->n_literals == n_literals && BLOCK_VALUES_OK(s);
''' + LMD_OPEN_TEXT),
    # The top byte indexes the table: the low three are masked to 8 bits.
    ('      uint32_t q = load4(s->literals + i);\n',
     '''      uint32_t q = load4(s->literals + i);
      //@ assert 0 <= (q >> 24) <= 255;
      //@ assert entry_ok(literal_encoder[q >> 24], 1024);
'''),
    # Literal payload loop.
    ('    for (uint32_t i = n_literals; i > 0;) {\n      if (checked && (size_t)(s->dst_end - buf) < 16) goto FULL;\n',
     '''    //@ ghost uint8_t *lit_start = buf;
    /*@ loop invariant 0 <= i <= n_literals && i % 4 == 0;
        loop invariant lit_start <= buf <= s->dst_end && \\base_addr(buf) == \\base_addr(lit_start);
        loop invariant 0 <= accum_nbits <= 7;
        loop invariant 8 * (buf - lit_start) + accum_nbits <= 10 * (n_literals - i);
        loop invariant 1024 <= state0 < 2048 && 1024 <= state1 < 2048;
        loop invariant 1024 <= state2 < 2048 && 1024 <= state3 < 2048;
        loop assigns i, buf, accum, accum_nbits, state0, state1, state2, state3,
                     s->dst_begin[0 .. s->dst_end - s->dst_begin - 1];
        loop variant i;
    */
    for (uint32_t i = n_literals; i > 0;) {
      if (checked && (size_t)(s->dst_end - buf) < 16) goto FULL;
      //@ assert !checked ==> s->dst_end - lit_start >= n_literals * 10 / 8 + 16;
      //@ assert 4 <= i;
'''),
    # LMD budget, stated where it is computed.
    ('    int checked = (size_t)(s->dst_end - buf) < (size_t)n_matches * 7 + 16;\n',
     '''    int checked = (size_t)(s->dst_end - buf) < (size_t)n_matches * 7 + 16;
    //@ assert !checked ==> s->dst_end - buf >= n_matches * 7 + 16;
'''),
    # LMD payload loop.
    ('    for (uint32_t i = n_matches; i > 0;) {\n      if (checked && (size_t)(s->dst_end - buf) < 16) goto FULL;\n',
     '''    //@ ghost uint8_t *lmd_start = buf;
    /*@ loop invariant 0 <= i <= n_matches;
        loop invariant lmd_start <= buf <= s->dst_end && \\base_addr(buf) == \\base_addr(lmd_start);
        loop invariant 0 <= accum_nbits <= 7;
        loop invariant 8 * (buf - lmd_start) + accum_nbits <= 54 * (n_matches - i);
        loop invariant 64 <= l_state < 128 && 64 <= m_state < 128 && 256 <= d_state < 512;
        loop invariant i > 0 ==> d_next == d_values[i - 1];
        loop invariant d_next <= 262139;
        loop assigns i, buf, accum, accum_nbits, l_state, m_state, d_state, d_next,
                     s->dst_begin[0 .. s->dst_end - s->dst_begin - 1];
        loop variant i;
    */
    for (uint32_t i = n_matches; i > 0;) {
      if (checked && (size_t)(s->dst_end - buf) < 16) goto FULL;
      //@ assert !checked ==> s->dst_end - lmd_start >= n_matches * 7 + 16;
'''),
    # Info tables.
    ('    for (int k = 0; k < LZFSE_ENCODE_L_SYMBOLS; k++) l_info[k] =',
     '''    //@ ghost proof_info_ok();
    /*@ loop invariant 0 <= k <= 20;
        loop invariant \\forall integer j; 0 <= j < k ==> (l_info[j] & 31) <= 8;
        loop assigns k, l_info[0 .. 19];
        loop variant 20 - k;
    */
    for (int k = 0; k < LZFSE_ENCODE_L_SYMBOLS; k++) l_info[k] ='''),
    ('    for (int k = 0; k < LZFSE_ENCODE_M_SYMBOLS; k++) m_info[k] =',
     '''    /*@ loop invariant 0 <= k <= 20;
        loop invariant \\forall integer j; 0 <= j < k ==> (m_info[j] & 31) <= 11;
        loop assigns k, m_info[0 .. 19];
        loop variant 20 - k;
    */
    for (int k = 0; k < LZFSE_ENCODE_M_SYMBOLS; k++) m_info[k] ='''),
    ('    for (int k = 0; k < LZFSE_ENCODE_D_SYMBOLS; k++) d_info[k] =',
     '''    /*@ loop invariant 0 <= k <= 64;
        loop invariant \\forall integer j; 0 <= j < k ==> (d_info[j] & 31) <= 15;
        loop assigns k, d_info[0 .. 63];
        loop variant 64 - k;
    */
    for (int k = 0; k < LZFSE_ENCODE_D_SYMBOLS; k++) d_info[k] ='''),
    # Stats loops.
    ('  if (s->lmd_stats) {\n',
     '''  //@ assert s->n_matches == n_matches && s->n_literals == n_literals && BLOCK_VALUES_OK(s);
  if (s->lmd_stats) {
'''),
    ('    for (int i = 0; i < LZFSE_ENCODE_L_SYMBOLS; i++) *o++ += l_occ[i];\n',
     '''    /*@ loop invariant 0 <= i <= 20 && o == s->lmd_stats + i;
        loop assigns i, o, s->lmd_stats[0 .. 19];
        loop variant 20 - i;
    */
    for (int i = 0; i < LZFSE_ENCODE_L_SYMBOLS; i++) *o++ += l_occ[i];
'''),
    ('    for (int i = 0; i < LZFSE_ENCODE_M_SYMBOLS; i++) *o++ += m_occ[i];\n',
     '''    /*@ loop invariant 0 <= i <= 20 && o == s->lmd_stats + 20 + i;
        loop assigns i, o, s->lmd_stats[20 .. 39];
        loop variant 20 - i;
    */
    for (int i = 0; i < LZFSE_ENCODE_M_SYMBOLS; i++) *o++ += m_occ[i];
'''),
    ('    for (int i = 0; i < LZFSE_ENCODE_D_SYMBOLS; i++) *o++ += d_occ[i];\n',
     '''    /*@ loop invariant 0 <= i <= 64 && o == s->lmd_stats + 40 + i;
        loop assigns i, o, s->lmd_stats[40 .. 103];
        loop variant 64 - i;
    */
    for (int i = 0; i < LZFSE_ENCODE_D_SYMBOLS; i++) *o++ += d_occ[i];
'''),
]

TRANSFORMED = {
    'lzfse_encode_matches':
        'dst is passed to the header writers as bytes (proof_encode_v1_freq_table, '
        'proof_encode_v1_state) instead of through the v2 header cast; the asm '
        'register hint is removed and l_sym[v], m_sym[v] are read through '
        'l_base_from_value and m_base_from_value, which return the same entries. '
        'generate() asserts each rewrite applies once.',
    'fse_out_finish':
        'fse_out_finish64 on the model stream type, with its memcpy as proof_memcpy8',
    'proof_normalize':
        'the four fse_normalize_freq calls of lzfse_encode_matches, with header1 as *h; '
        'generate() cuts them from the rewritten body',
    'proof_tables':
        'the header and table building statements of lzfse_encode_matches, from header1.magic '
        'to the last lzfse_fast_encoder_table call, with header1 as *h; generate() cuts them '
        'from the rewritten body',
    'proof_literal_payload':
        'the literal payload block of lzfse_encode_matches, with header1 as *h and goto FULL '
        'as return LZFSE_STATUS_DST_FULL; cut_block() asserts the gotos it replaces',
    'proof_lmd_payload':
        'the LMD payload block of lzfse_encode_matches, with header1 as *h and goto FULL '
        'as return LZFSE_STATUS_DST_FULL; cut_block() asserts the gotos it replaces',
}

LEMMA = r'''
/*@ ghost
  /@ assigns \nothing;
     ensures \forall integer k; 0 <= k < 20 ==>
       (((uint32_t)l_extra_bits[k] | (uint32_t)((uint32_t)l_base_value[k] << 5)) & 31) <= 8;
     ensures \forall integer k; 0 <= k < 20 ==>
       (((uint32_t)m_extra_bits[k] | (uint32_t)((uint32_t)m_base_value[k] << 5)) & 31) <= 11;
     ensures \forall integer k; 0 <= k < 64 ==>
       (((uint32_t)d_extra_bits[k] | (uint32_t)((uint32_t)d_base_value[k] << 5)) & 31) <= 15;
  @/
  void proof_info_ok(void) {}
*/
/*@ ghost
  /@ requires n == 20 || n == 64 || n == 256;
     requires \valid_read(a + (0 .. n - 1));
     requires \forall integer j; 0 <= j < n ==> a[j] <= 40000;
     assigns \nothing;
     ensures rsum32(a, n) <= 40000 * n;
  @/
  void proof_rsum32_le(uint32_t *a, int n) {
    /@ loop invariant 0 <= i <= n;
       loop invariant rsum32(a, i) <= 40000 * i;
       loop assigns i;
       loop variant n - i;
    @/
    for (int i = 0; i < n; i++) ;
  }
*/
'''


def shipping_types(internal):
    out = []
    for name in ['lzfse_compressed_block_header_v1', 'lzfse_compressed_block_header_v2']:
        end = internal.index(name + ';') + len(name + ';')
        start = internal.rfind('typedef struct {', 0, end)
        out.append(internal[start:end])
    consts = '\n'.join(line for line in internal.splitlines() if line.startswith('#define LZFSE_') and
                       ('_BLOCK_MAGIC ' in line or re.match(r'#define LZFSE_ENCODE_\w+_SYMBOLS ', line)))
    tables = []
    for name in ['l_extra_bits', 'l_base_value', 'm_extra_bits', 'm_base_value',
                 'd_extra_bits', 'd_base_value']:
        start = internal.index('static const', internal.index(name + '[') - 40)
        end = internal.index('};', start) + 2
        tables.append(internal[start:end])
    return consts, '\n'.join(out), '\n'.join(tables)


def function_text(source, header, name):
    start = source.index(header)
    end = source.index('\n}\n', start) + 3
    return source[start:end]


PAYLOADS = r'''
/* The four normalizations of the shipping body, as a function. */
/*@ requires \valid(h);
    requires \valid(l_occ + (0 .. 19)) && \valid(m_occ + (0 .. 19)) && \valid(d_occ + (0 .. 63));
    requires \valid(literal_occ + (0 .. 3));
    requires \forall integer k; 0 <= k < 20 ==> l_occ[k] <= 40000 && m_occ[k] <= 40000;
    requires \forall integer k; 0 <= k < 64 ==> d_occ[k] <= 40000;
    requires \forall integer k; 0 <= k < 256 ==> literal_occ[0][k] <= 40000;
    requires \separated(h, l_occ + (0 .. 19), m_occ + (0 .. 19), d_occ + (0 .. 63),
                        literal_occ + (0 .. 3));
    assigns h->l_freq[0 .. 19], h->m_freq[0 .. 19], h->d_freq[0 .. 63], h->literal_freq[0 .. 255];
    ensures rsum16(&h->l_freq[0], 20) == 64 && rsum16(&h->m_freq[0], 20) == 64;
    ensures rsum16(&h->d_freq[0], 64) == 256 && rsum16(&h->literal_freq[0], 256) == 1024;
*/
void proof_normalize(lzfse_compressed_block_header_v1 *h, uint32_t *l_occ, uint32_t *m_occ,
                     uint32_t *d_occ, uint32_t (*literal_occ)[256])
#define header1 (*h)
{
NORMALIZE_BLOCK}
#undef header1

/* The header and table building statements of the shipping body, as a function. */
/*@ requires \valid(s) && \valid(h);
    requires n_matches == s->n_matches && n_literals == s->n_literals && BLOCK_VALUES_OK(s);
    requires n_literals % 4 == 0;
    requires n_matches <= LZFSE_MATCHES_PER_BLOCK && n_literals <= LZFSE_LITERALS_PER_BLOCK;
    requires s->dst_begin <= s->dst <= s->dst_end && \object_pointer(s->dst_begin);
    requires \base_addr(s->dst) == \base_addr(s->dst_begin) == \base_addr(s->dst_end);
    requires \valid(s->dst_begin + (0 .. s->dst_end - s->dst_begin - 1));
    requires header2 == s->dst && s->dst_end - s->dst >= sizeof(lzfse_compressed_block_header_v2);
    requires \valid(l_occ + (0 .. 19)) && \valid(m_occ + (0 .. 19)) && \valid(d_occ + (0 .. 63));
    requires \valid(literal_occ + (0 .. 3));
    requires \forall integer k; 0 <= k < 20 ==> l_occ[k] <= 40000 && m_occ[k] <= 40000;
    requires \forall integer k; 0 <= k < 64 ==> d_occ[k] <= 40000;
    requires \forall integer k; 0 <= k < 256 ==> literal_occ[0][k] <= 40000;
    requires \valid(l_encoder + (0 .. 19)) && \valid(m_encoder + (0 .. 19));
    requires \valid(d_encoder + (0 .. 63)) && \valid(literal_encoder + (0 .. 255));
    requires \separated(s, h, l_occ + (0 .. 19), m_occ + (0 .. 19), d_occ + (0 .. 63),
                        literal_occ + (0 .. 3), l_encoder + (0 .. 19), m_encoder + (0 .. 19),
                        d_encoder + (0 .. 63), literal_encoder + (0 .. 255),
                        s->dst_begin + (0 .. s->dst_end - s->dst_begin - 1));
    requires s->zopt == \null || \valid(s->zopt);
    requires s->zopt != \null && s->zopt->ts_sym != \null ==>
               \valid(s->zopt->ts_sym + (0 .. 3 * LZFSE_MATCHES_PER_BLOCK - 1));
    requires s->zopt != \null ==>
               \separated(s->zopt, s, h, s->dst_begin + (0 .. s->dst_end - s->dst_begin - 1));
    requires s->zopt != \null && s->zopt->ts_sym != \null ==>
               \separated(s->zopt->ts_sym + (0 .. 3 * LZFSE_MATCHES_PER_BLOCK - 1), s, s->zopt, h,
                          l_occ + (0 .. 19), m_occ + (0 .. 19), d_occ + (0 .. 63), literal_occ + (0 .. 3),
                          s->dst_begin + (0 .. s->dst_end - s->dst_begin - 1));
    assigns *h, s->dst, s->dst_begin[0 .. s->dst_end - s->dst_begin - 1],
            s->zopt->ts_sym[0 .. 3 * LZFSE_MATCHES_PER_BLOCK - 1],
            l_encoder[0 .. 19], m_encoder[0 .. 19], d_encoder[0 .. 63], literal_encoder[0 .. 255];
    ensures fast_table(l_encoder, 20, 64) && fast_table(m_encoder, 20, 64);
    ensures fast_table(d_encoder, 64, 256) && fast_table(literal_encoder, 256, 1024);
    ensures \old(s->dst) <= s->dst <= \old(s->dst) + sizeof(lzfse_compressed_block_header_v2);
    ensures \base_addr(s->dst) == \base_addr(\old(s->dst));
*/
void proof_tables(lzfse_encoder_state *s, lzfse_compressed_block_header_v1 *h, uint8_t *header2,
                  uint32_t l_sum, uint32_t m_sum, uint32_t n_matches, uint32_t n_literals,
                  uint32_t *l_occ, uint32_t *m_occ, uint32_t *d_occ, uint32_t (*literal_occ)[256],
                  lzfse_fast_encoder_entry *l_encoder, lzfse_fast_encoder_entry *m_encoder,
                  lzfse_fast_encoder_entry *d_encoder, lzfse_fast_encoder_entry *literal_encoder)
#define header1 (*h)
{
TABLES_BLOCK}
#undef header1

/* The literal payload block of the shipping body, as a function. */
/*@ requires \valid(s) && \valid(h);
    requires n_literals % 4 == 0 && n_literals <= LZFSE_LITERALS_PER_BLOCK;
    requires s->dst_begin <= s->dst <= s->dst_end && \object_pointer(s->dst_begin);
    requires \base_addr(s->dst) == \base_addr(s->dst_begin) == \base_addr(s->dst_end);
    requires \valid(s->dst_begin + (0 .. s->dst_end - s->dst_begin - 1));
    requires \valid_read(literal_encoder + (0 .. 255));
    requires fast_table(literal_encoder, 256, 1024);
    requires \separated(s, h, literal_encoder + (0 .. 255),
                        s->dst_begin + (0 .. s->dst_end - s->dst_begin - 1));
    assigns s->dst, s->dst_begin[0 .. s->dst_end - s->dst_begin - 1],
            h->literal_bits, h->n_literal_payload_bytes, h->literal_state[0 .. 3];
    ensures \result == LZFSE_STATUS_OK || \result == LZFSE_STATUS_DST_FULL;
    ensures \result == LZFSE_STATUS_OK ==> \old(s->dst) <= s->dst <= s->dst_end;
    ensures \base_addr(s->dst) == \base_addr(\old(s->dst));
    ensures \result == LZFSE_STATUS_DST_FULL ==> s->dst == \old(s->dst);
    ensures \result == LZFSE_STATUS_OK ==> -7 <= h->literal_bits <= 0;
*/
int proof_literal_payload(lzfse_encoder_state *s, uint32_t n_literals,
                          const lzfse_fast_encoder_entry *literal_encoder,
                          lzfse_compressed_block_header_v1 *h)
#define header1 (*h)
LITERAL_BLOCK
#undef header1

/* The LMD payload block of the shipping body, as a function. */
/*@ requires \valid(s) && \valid(h);
    requires n_matches <= LZFSE_MATCHES_PER_BLOCK;
    requires l_values == s->l_values && m_values == s->m_values && d_values == s->d_values;
    requires BLOCK_VALUES_OK(s) && n_matches == s->n_matches;
    requires s->dst_begin <= s->dst <= s->dst_end && \object_pointer(s->dst_begin);
    requires \base_addr(s->dst) == \base_addr(s->dst_begin) == \base_addr(s->dst_end);
    requires \valid(s->dst_begin + (0 .. s->dst_end - s->dst_begin - 1));
    requires \valid_read(l_encoder + (0 .. 19)) && \valid_read(m_encoder + (0 .. 19));
    requires \valid_read(d_encoder + (0 .. 63));
    requires fast_table(l_encoder, 20, 64) && fast_table(m_encoder, 20, 64);
    requires fast_table(d_encoder, 64, 256);
    requires \separated(s, h, l_encoder + (0 .. 19), m_encoder + (0 .. 19), d_encoder + (0 .. 63),
                        s->dst_begin + (0 .. s->dst_end - s->dst_begin - 1));
    assigns s->dst, s->dst_begin[0 .. s->dst_end - s->dst_begin - 1],
            h->lmd_bits, h->n_lmd_payload_bytes, h->l_state, h->m_state, h->d_state;
    ensures \result == LZFSE_STATUS_OK || \result == LZFSE_STATUS_DST_FULL;
    ensures \result == LZFSE_STATUS_OK ==> \old(s->dst) <= s->dst <= s->dst_end;
    ensures \base_addr(s->dst) == \base_addr(\old(s->dst));
    ensures \result == LZFSE_STATUS_DST_FULL ==> s->dst == \old(s->dst);
    ensures \result == LZFSE_STATUS_OK ==> -7 <= h->lmd_bits <= 0;
*/
int proof_lmd_payload(lzfse_encoder_state *s, uint32_t n_matches, const uint32_t *l_values,
                      const uint32_t *m_values, const uint32_t *d_values,
                      const lzfse_fast_encoder_entry *l_encoder,
                      const lzfse_fast_encoder_entry *m_encoder,
                      const lzfse_fast_encoder_entry *d_encoder,
                      lzfse_compressed_block_header_v1 *h)
#define header1 (*h)
LMD_BLOCK
#undef header1
'''

LITERAL_OPEN = LITERAL_OPEN_TEXT
TABLES_START = '  header1.magic = LZFSE_COMPRESSEDV1_BLOCK_MAGIC;\n'
TABLES_CALL = ('  proof_tables(s, &header1, header2, l_sum, m_sum, n_matches, n_literals,\n'
               '               l_occ, m_occ, d_occ, literal_occ,\n'
               '               l_encoder, m_encoder, d_encoder, literal_encoder);\n')
LMD_OPEN = LMD_OPEN_TEXT
LITERAL_CALL = ('  if (proof_literal_payload(s, n_literals, literal_encoder, &header1) != LZFSE_STATUS_OK)\n'
                '    goto FULL;\n')
LMD_CALL = ('  if (proof_lmd_payload(s, n_matches, l_values, m_values, d_values,\n'
            '                        l_encoder, m_encoder, d_encoder, &header1) != LZFSE_STATUS_OK)\n'
            '    goto FULL;\n')


def cut_block(body, opener, call, gotos):
    """Replace the block at `opener` with `call`; return the block as a function body."""
    assert body.count(opener) == 1
    start = body.index(opener)
    end = body.index('\n  }\n', start) + len('\n  }\n')
    block = body[start:end]
    assert block.count('goto FULL;') == gotos
    block = block.replace('goto FULL;', 'return LZFSE_STATUS_DST_FULL;')
    block = block[:-len('  }\n')] + '    return LZFSE_STATUS_OK;\n  }\n'
    return body[:start] + call + body[end:], block


def generate(source, internal, mutant=None):
    start = source.index('static int lzfse_encode_matches(lzfse_encoder_state *s)\n#endif\n{')
    brace = source.index('{', start)
    end = source.index('\n}\n', source.index('\nFULL:', brace)) + 3
    body = source[brace:end]
    for old, new in REWRITES:
        assert body.count(old) == 1, old
        body = body.replace(old, new, 1)
    if mutant == 'no_header_check':
        old = '  if ((size_t)(s->dst_end - s->dst) < sizeof(lzfse_compressed_block_header_v2))\n    goto FULL;\n'
        assert body.count(old) == 1
        body = body.replace(old, '')
    if mutant == 'lit_budget':
        old = '(size_t)n_literals * 10 / 8 + 16'
        assert body.count(old) == 1
        body = body.replace(old, '(size_t)n_literals * 9 / 8 + 16')
    if mutant == 'lmd_budget':
        old = '(size_t)n_matches * 7 + 16'
        assert body.count(old) == 1
        body = body.replace(old, '(size_t)n_matches * 6 + 16')
    if mutant == 'no_pad':
        old = '  while (s->n_literals & 3) {\n'
        assert body.count(old) == 1
        body = body.replace(old, '  while (s->n_literals & 1) {\n')
    assert body.count(TABLES_START) == 1
    start = body.index(TABLES_START)
    end = body.index('  //@ ghost built_lit: ;\n', start)
    table_part = body[start:end]
    keep = '  //@ assert s->n_matches == n_matches && s->n_literals == n_literals && BLOCK_VALUES_OK(s);\n'
    nstart = table_part.index('  //@ ghost proof_rsum32_le(l_occ, 20);\n')
    nend = table_part.index(keep + '  if (s->zopt && s->zopt->ts_sym)\n')
    normalize = table_part[nstart:nend]
    table_part = (table_part[:nstart] + '  proof_normalize(&header1, l_occ, m_occ, d_occ, literal_occ);\n' +
                  table_part[nend:])
    assert 'goto' not in table_part and 'return' not in table_part
    body = body[:start] + TABLES_CALL + body[end:]
    body, literal = cut_block(body, LITERAL_OPEN, LITERAL_CALL, 2)
    body, lmd = cut_block(body, LMD_OPEN, LMD_CALL, 3)
    payloads = (PAYLOADS.replace('NORMALIZE_BLOCK', normalize).replace('TABLES_BLOCK', table_part)
                .replace('LITERAL_BLOCK', literal).replace('LMD_BLOCK', lmd))
    consts, types, tables = shipping_types(internal)
    return ('#include <stdint.h>\n#include <stddef.h>\n' + consts + '\n' + types + '\n' +
            tables + '\n' + HEADER.replace('TABLE_LOGIC_HERE', ABSTRACT_TABLE_LOGIC)
            .replace('BUILDER_CONTRACT_HERE', BUILDER_CONTRACT).replace('STEP_CONTRACT_HERE', STEP_CONTRACT)
            .replace('TABLE_SEARCH_CONTRACT_HERE', TABLE_SEARCH_CONTRACT)
            .replace('NORMALIZE_CONTRACT_HERE', NORMALIZE_LOGIC.strip('\n') + '\n' + NORMALIZE_CONTRACT.strip('\n')) + WRITERS + LEMMA + payloads + CONTRACT +
            'int lzfse_encode_matches(lzfse_encoder_state *s)\n' + body)


# Bit-Shift turns constant shifts into divisions, Range splits a bounded
# variable into cases Qed evaluates, Bit-Range bounds a mask.
TACTICS = ('-wp-auto', 'wp:bitshift,wp:range,wp:bitrange')

# The writers and payload contracts frame the stream pointers without from
# clauses. WP's typed model asks proof_lmd_payload's callers to keep the
# static const symbol tables apart from its pointer arguments; the tables'
# addresses never escape.
WARNINGS = (r"\[wp:pedantic-assigns\] [^\n]+:\d+: Warning: \n"
            r"  No \\from specification for assigned pointer '(?:\*buf|\*pbuf|s->dst)'\.\n"
            r"  Callers assumptions might be imprecise\.",
            r"(?s)\[wp\] [^\n]+:\d+: Warning: \n  Memory model hypotheses for function "
            r"'proof_lmd_payload':\n  /\*@.*?\n  int proof_lmd_payload\([^;]*\);\n")

FUNCTIONS = ['lzfse_encode_matches', 'proof_normalize', 'proof_tables', 'proof_literal_payload',
             'proof_lmd_payload', 'lzfse_fast_push', 'lzfse_fast_flush', 'fse_out_finish']
LEMMAS = ['proof_rsum32_le', 'proof_info_ok']


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    csrc = root / 'crates/crushlzfse/csrc'
    source = (csrc / 'lzfse_encode_base.c').read_text()
    internal = (csrc / 'lzfse_internal.h').read_text()
    output = root / 'harness/build/proofs-frama-lzfse-encode-matches'
    output.mkdir(parents=True, exist_ok=True)
    verify('lzfse_encode_matches', generate(source, internal), output, FUNCTIONS + LEMMAS, 20,
           split=True, timeout=30, harness_functions=LEMMAS, transformed=TRANSFORMED,
           extra_args=TACTICS, allowed_warnings=WARNINGS)
    if args.mutants:
        # Each mutant runs the one function its change is in; the others are unchanged.
        for m, fn in [('no_header_check', 'lzfse_encode_matches'),
                      ('lit_budget', 'proof_literal_payload'),
                      ('lmd_budget', 'proof_lmd_payload'),
                      ('no_pad', 'lzfse_encode_matches')]:
            verify('lzfse_encode_matches_' + m, generate(source, internal, m), output,
                   [fn], 10, False, split=True, timeout=30,
                   harness_functions=LEMMAS, transformed=TRANSFORMED, extra_args=TACTICS,
                   allowed_warnings=WARNINGS)


if __name__ == '__main__':
    main()
