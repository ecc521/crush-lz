#!/usr/bin/env python3
"""Shipping lzfse_table_search keeps each frequency table's sum.

Proves lzfse_table_search, ts_search and ts_exact_bits (x86-64 entry layout)
against the contract lzfse_encode_matches.py uses, which imports
TABLE_SEARCH_CONTRACT from here: every symbol the search records indexes
its table, every trial table sums to its state count, so each encoder step
stays in range, and each table still sums to its state count afterwards.
Callees are contracts: the table builder's is proved by
lzfse_fast_encoder_table.py and the symbol maps' by the lzfse_encode_symbols
CBMC target. The three memcpy calls are typed copies.

Trusted: rsum as a prefix sum and its frame across a call, and 32-bit
unsigned wrap (declared in axioms.json). Copies and the two-entry update
keep the sum by lemma functions proved here. ts_search's two-move loop is
cut into proof_moves, so each move is proved in a small context; TS_STEP is a call to a function holding the macro
statements.
"""
from pathlib import Path
import argparse
import re
import sys
sys.dont_write_bytecode = True
from wp_common import verify
from lzfse_fast_encoder_table import TABLE_LOGIC, BUILDER_CONTRACT

TABLE_SEARCH_CONTRACT = r'''
/*@ requires \valid(s) && \valid(h) && \valid(s->zopt);
    requires s->n_matches <= LZFSE_MATCHES_PER_BLOCK && s->n_literals <= LZFSE_LITERALS_PER_BLOCK;
    requires s->n_literals % 4 == 0 && BLOCK_VALUES_OK(s);
    requires \valid(s->zopt->ts_sym + (0 .. 3 * LZFSE_MATCHES_PER_BLOCK - 1));
    requires \separated(s, h, s->zopt, s->zopt->ts_sym + (0 .. 3 * LZFSE_MATCHES_PER_BLOCK - 1));
    requires rsum16(&h->l_freq[0], 20) == 64 && rsum16(&h->m_freq[0], 20) == 64;
    requires rsum16(&h->d_freq[0], 64) == 256 && rsum16(&h->literal_freq[0], 256) == 1024;
    assigns h->l_freq[0 .. 19], h->m_freq[0 .. 19], h->d_freq[0 .. 63], h->literal_freq[0 .. 255],
            s->zopt->ts_sym[0 .. 3 * LZFSE_MATCHES_PER_BLOCK - 1];
    ensures rsum16(&h->l_freq[0], 20) == 64 && rsum16(&h->m_freq[0], 20) == 64;
    ensures rsum16(&h->d_freq[0], 64) == 256 && rsum16(&h->literal_freq[0], 256) == 1024;
*/
'''

HEADER = r'''
#include <stdint.h>
#include <stddef.h>
#define LZFSE_MATCHES_PER_BLOCK 10000
#define LZFSE_LITERALS_PER_BLOCK (4 * LZFSE_MATCHES_PER_BLOCK)
#define LZFSE_ENCODE_L_STATES 64
#define LZFSE_ENCODE_M_STATES 64
#define LZFSE_ENCODE_D_STATES 256
#define LZFSE_ENCODE_LITERAL_STATES 1024

/* The x86-64 entry layout, the one lzfse_fast_encoder_table.py proves. */
typedef struct { uint32_t dnb, dstate; } lzfse_fast_encoder_entry;
typedef uint32_t lzfse_fast_state;
#define LZFSE_FAST_DNB(e) ((e).dnb)
#define LZFSE_FAST_DSTATE(e) ((e).dstate)

typedef struct {
  uint8_t *ts_sym;
  int32_t table_search;
} lzfse_zopt_scratch;

/* The fields lzfse_table_search reads. */
typedef struct {
  lzfse_zopt_scratch *zopt;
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
      axiom rsum16_zero{L}: \forall uint16_t *a; rsum16(a, 0) == 0;
      axiom rsum16_step{L}: \forall uint16_t *a, integer n; 0 <= n ==>
        rsum16(a, n + 1) == rsum16(a, n) + a[n];
      axiom rsum16_frame{L1,L2}: \forall uint16_t *a, integer n;
        (\forall integer j; 0 <= j < n ==> \at(a[j], L1) == \at(a[j], L2)) ==>
        rsum16{L1}(a, n) == rsum16{L2}(a, n);
    }
    axiomatic Wrap {
      axiom wrap32_neg: \forall integer x; -0x100000000 <= x < 0 ==>
        (unsigned int)x == x + 0x100000000;
      axiom wrap32: \forall integer x; 0x100000000 <= x < 0x200000000 ==>
        (unsigned int)x == x - 0x100000000;
    }
*/
''' + TABLE_LOGIC + '/*@ ' + '\n    '.join(
    f'lemma shr_{j}: \\forall integer x; 0 <= x ==> (x >> {j}) == x / {1 << j};' for j in range(1, 11)) + '\n*/\n' + r'''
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

/* lzfse_fast_encoder_table.py proves this contract of the shipping body. */
''' + BUILDER_CONTRACT + r'''
void lzfse_fast_encoder_table(int nstates, int nsymbols, const uint16_t *freq,
                              lzfse_fast_encoder_entry *t);

/* The memcpy calls, as typed copies of n bytes. */
/*@ requires n % 2 == 0 && 0 <= n / 2 <= 256;
    requires \valid(d + (0 .. n / 2 - 1)) && \valid_read(s + (0 .. n / 2 - 1));
    requires \separated(d + (0 .. n / 2 - 1), s + (0 .. n / 2 - 1));
    assigns d[0 .. n / 2 - 1];
    ensures \forall integer j; 0 <= j < n / 2 ==> d[j] == s[j];
*/
void proof_copy16(uint16_t *d, const uint16_t *s, size_t n);
/*@ requires n % 8 == 0 && 0 <= n / 8 <= 256;
    requires \valid(d + (0 .. n / 8 - 1)) && \valid_read(s + (0 .. n / 8 - 1));
    requires \separated(d + (0 .. n / 8 - 1), s + (0 .. n / 8 - 1));
    assigns d[0 .. n / 8 - 1];
    ensures \forall integer j; 0 <= j < n / 8 ==> d[j].dnb == s[j].dnb && d[j].dstate == s[j].dstate;
*/
void proof_copy_entries(lzfse_fast_encoder_entry *d, const lzfse_fast_encoder_entry *s, size_t n);

/*@ ghost
  /@ requires 0 <= n <= 256;
     requires \valid_read(a + (0 .. n - 1)) && \valid_read(b + (0 .. n - 1));
     requires \forall integer j; 0 <= j < n ==> a[j] == b[j];
     assigns \nothing;
     ensures rsum16(a, n) == rsum16(b, n);
  @/
  void proof_rsum16_copy(const uint16_t *a, const uint16_t *b, int n) {
    /@ loop invariant 0 <= j <= n;
       loop invariant rsum16(a, j) == rsum16(b, j);
       loop assigns j;
       loop variant n - j;
    @/
    for (int j = 0; j < n; j++) {
      /@ assert rsum16(a, j + 1) == rsum16(a, j) + a[j]; @/
      /@ assert rsum16(b, j + 1) == rsum16(b, j) + b[j]; @/
    }
  }
*/
/*@ ghost
  /@ requires 0 <= n <= 256 && 0 <= x < n && 0 <= y < n && x != y;
     requires \valid_read(a + (0 .. n - 1)) && \valid_read(b + (0 .. n - 1));
     requires \forall integer j; 0 <= j < n && j != x && j != y ==> a[j] == b[j];
     assigns \nothing;
     ensures rsum16(b, n) == rsum16(a, n) - a[x] - a[y] + b[x] + b[y];
  @/
  void proof_rsum16_update2(const uint16_t *a, const uint16_t *b, int n, int x, int y) {
    /@ loop invariant 0 <= j <= n;
       loop invariant rsum16(b, j) == rsum16(a, j) + (x < j ? b[x] - a[x] : 0) + (y < j ? b[y] - a[y] : 0);
       loop assigns j;
       loop variant n - j;
    @/
    for (int j = 0; j < n; j++) {
      /@ assert rsum16(a, j + 1) == rsum16(a, j) + a[j]; @/
      /@ assert rsum16(b, j + 1) == rsum16(b, j) + b[j]; @/
    }
  }
*/
/*@ ghost
  /@ requires 0 <= n <= 256;
     requires \valid_read(a + (0 .. n - 1));
     assigns \nothing;
     ensures \forall integer k; 0 <= k < n ==> 0 <= rsum16(a, k) && rsum16(a, k) + a[k] <= rsum16(a, n);
  @/
  void proof_rsum16_bounds(const uint16_t *a, int n) {
    /@ loop invariant 0 <= j <= n;
       loop invariant 0 <= rsum16(a, j);
       loop invariant \forall integer k; 0 <= k < j ==> 0 <= rsum16(a, k) && rsum16(a, k) + a[k] <= rsum16(a, j);
       loop assigns j;
       loop variant n - j;
    @/
    for (int j = 0; j < n; j++) {
      /@ assert rsum16(a, j + 1) == rsum16(a, j) + a[j]; @/
    }
  }
*/
'''

CODE_BITS_CONTRACT = r'''
/*@ assigns \nothing;
    ensures 2 <= \result <= 14;
*/
'''

EXACT_CONTRACT = r'''
/*@ requires nstates == 64 || nstates == 256 || nstates == 1024;
    requires 1 <= nsymbols <= 256 && (ncand == 1 || ncand == 2);
    requires \valid_read(freq + (0 .. 1));
    requires \forall integer c; 0 <= c < ncand ==> rsum16(&freq[c][0], nsymbols) <= nstates;
    requires n <= LZFSE_LITERALS_PER_BLOCK && \valid_read(syms + (0 .. n - 1));
    requires \forall integer i; 0 <= i < n ==> syms[i] < nsymbols;
    requires nways == 1 || (nways == 4 && n % 4 == 0);
    requires \valid(bits + (0 .. 1));
    requires \separated(bits + (0 .. 1), freq + (0 .. 1), syms + (0 .. n - 1));
    assigns bits[0 .. 1];
    ensures bits[0] <= 10 * n && bits[1] <= 10 * n;
*/
'''

SEARCH_CONTRACT = r'''
/*@ requires nstates == 64 || nstates == 256 || nstates == 1024;
    requires 1 <= nsymbols <= 256;
    requires \valid(freq + (0 .. nsymbols - 1));
    requires n <= LZFSE_LITERALS_PER_BLOCK && \valid_read(syms + (0 .. n - 1));
    requires \forall integer i; 0 <= i < n ==> syms[i] < nsymbols;
    requires nways == 1 || (nways == 4 && n % 4 == 0);
    requires \separated(freq + (0 .. nsymbols - 1), syms + (0 .. n - 1));
    requires rsum16(freq, nsymbols) == nstates;
    assigns freq[0 .. nsymbols - 1];
    ensures rsum16(freq, nsymbols) == nstates;
*/
'''

STATES_OK = 'n{s} <= {v} < 2 * n{s}'

TS_STEP_MACRO = '''#define TS_STEP(S, tab, sym, acc) do { \\
    lzfse_fast_encoder_entry e_ = tab[sym]; \\
    uint32_t nb_ = ((uint32_t)S + LZFSE_FAST_DNB(e_)) >> 16; \\
    S = (S >> nb_) + LZFSE_FAST_DSTATE(e_); \\
    acc += nb_; \\
  } while (0)
'''

# TS_STEP's statements as a function on a local copy of the state, so they
# can carry the step's asserts.
TS_STEP_FUNCTION = r'''
/*@ ghost
  /@ requires 64 <= S < 128 && entry_ok_i(dnb, dstate, 64);
     assigns \nothing;
     ensures (unsigned int)(S + dnb) / 65536 <= 6;
     ensures 64 <= (S >> ((unsigned int)(S + dnb) / 65536)) + dstate < 128;
  @/
  void proof_entry_at_64(unsigned int S, unsigned int dnb, unsigned int dstate) { }
*/
/*@ ghost
  /@ requires 256 <= S < 512 && entry_ok_i(dnb, dstate, 256);
     assigns \nothing;
     ensures (unsigned int)(S + dnb) / 65536 <= 8;
     ensures 256 <= (S >> ((unsigned int)(S + dnb) / 65536)) + dstate < 512;
  @/
  void proof_entry_at_256(unsigned int S, unsigned int dnb, unsigned int dstate) { }
*/
/*@ ghost
  /@ requires 1024 <= S < 2048 && entry_ok_i(dnb, dstate, 1024);
     assigns \nothing;
     ensures (unsigned int)(S + dnb) / 65536 <= 10;
     ensures 1024 <= (S >> ((unsigned int)(S + dnb) / 65536)) + dstate < 2048;
  @/
  void proof_entry_at_1024(unsigned int S, unsigned int dnb, unsigned int dstate) { }
*/
/*@ requires \valid(Sp) && \valid(acc) && \valid_read(e) && \separated(Sp, acc, e);
    requires *acc <= 400000;
    requires (64 <= *Sp < 128 && entry_ok(*e, 64)) || (256 <= *Sp < 512 && entry_ok(*e, 256)) ||
             (1024 <= *Sp < 2048 && entry_ok(*e, 1024));
    assigns *Sp, *acc;
    ensures \old(*Sp) < 128 ==> 64 <= *Sp < 128;
    ensures 256 <= \old(*Sp) < 512 ==> 256 <= *Sp < 512;
    ensures 1024 <= \old(*Sp) ==> 1024 <= *Sp < 2048;
    ensures \old(*acc) <= *acc <= \old(*acc) + 10;
*/
static void proof_ts_step(lzfse_fast_state *Sp, const lzfse_fast_encoder_entry *e, uint32_t *acc) {
    lzfse_fast_state S = *Sp;
    lzfse_fast_encoder_entry e_ = *e;
    /*@ ghost
      if (S < 128) proof_entry_at_64(S, e_.dnb, e_.dstate);
      else if (S < 512) proof_entry_at_256(S, e_.dnb, e_.dstate);
      else proof_entry_at_1024(S, e_.dnb, e_.dstate);
    */
    uint32_t nb_ = ((uint32_t)S + LZFSE_FAST_DNB(e_)) >> 16;
    //@ assert nb_ == (unsigned int)(S + e_.dnb) / 65536;
    //@ assert nb_ <= 10;
    S = (S >> nb_) + LZFSE_FAST_DSTATE(e_);
    *acc += nb_;
    *Sp = S;
}
'''

EXACT_REWRITES = [
    (TS_STEP_MACRO, '#define TS_STEP(S, tab, sym, acc) proof_ts_step(&(S), &(tab)[sym], &(acc))\n'),
    ('  for (int c = 0; c < ncand; c++)\n    lzfse_fast_encoder_table(nstates, nsymbols, freq[c], t[c]);\n'
     '  if (ncand == 1)\n    memcpy(t[1], t[0], (size_t)nsymbols * sizeof t[0][0]);\n',
     '''  /*@ loop invariant 0 <= c <= ncand;
      loop invariant \\forall integer q; 0 <= q < c ==> fast_table(&t[q][0], nsymbols, nstates);
      loop assigns c, t[0][0 .. 255], t[1][0 .. 255];
      loop variant ncand - c;
  */
  for (int c = 0; c < ncand; c++)
    lzfse_fast_encoder_table(nstates, nsymbols, freq[c], t[c]);
  if (ncand == 1)
    proof_copy_entries(t[1], t[0], (size_t)nsymbols * sizeof t[0][0]);
  //@ assert fast_table(&t[0][0], nsymbols, nstates) && fast_table(&t[1][0], nsymbols, nstates);
'''),
    ('    for (uint32_t i = n; i > 0;) {\n      uint32_t sy = syms[--i];\n',
     '''    /*@ loop invariant 0 <= i <= n;
        loop invariant nstates <= A < 2 * nstates && nstates <= B < 2 * nstates;
        loop invariant xa <= 10 * (n - i) && xb <= 10 * (n - i);
        loop assigns i, A, B, xa, xb;
        loop variant i;
    */
    for (uint32_t i = n; i > 0;) {
      uint32_t sy = syms[--i];
      //@ assert entry_ok(ta[sy], nstates) && entry_ok(tb[sy], nstates);
'''),
    ('    for (uint32_t i = n; i > 0;) {\n      i -= 4;\n',
     '''    /*@ loop invariant 0 <= i <= n && i % 4 == 0;
        loop invariant nstates <= A0 < 2 * nstates && nstates <= A1 < 2 * nstates;
        loop invariant nstates <= A2 < 2 * nstates && nstates <= A3 < 2 * nstates;
        loop invariant nstates <= B0 < 2 * nstates && nstates <= B1 < 2 * nstates;
        loop invariant nstates <= B2 < 2 * nstates && nstates <= B3 < 2 * nstates;
        loop invariant xa <= 10 * (n - i) && xb <= 10 * (n - i);
        loop assigns i, A0, A1, A2, A3, B0, B1, B2, B3, xa, xb;
        loop variant i;
    */
    for (uint32_t i = n; i > 0;) {
      i -= 4;
'''),
    ('      uint32_t s3 = syms[i + 3], s2 = syms[i + 2], s1 = syms[i + 1], s0 = syms[i];\n',
     '''      uint32_t s3 = syms[i + 3], s2 = syms[i + 2], s1 = syms[i + 1], s0 = syms[i];
      //@ assert entry_ok(ta[s3], nstates) && entry_ok(tb[s3], nstates) && entry_ok(ta[s2], nstates) && entry_ok(tb[s2], nstates);
      //@ assert entry_ok(ta[s1], nstates) && entry_ok(tb[s1], nstates) && entry_ok(ta[s0], nstates) && entry_ok(tb[s0], nstates);
'''),
]

SEARCH_REWRITES = [
    ('  int big = 0, used = 0;\n  for (int i = 0; i < nsymbols; i++) {\n',
     '''  int big = 0, used = 0;
  /*@ loop invariant 0 <= i <= nsymbols && 0 <= big < nsymbols && 0 <= used <= i;
      loop assigns i, big, used;
      loop variant nsymbols - i;
  */
  for (int i = 0; i < nsymbols; i++) {
'''),
    ('  memcpy(cand[0], freq, (size_t)nsymbols * sizeof *freq);\n',
     '''  proof_copy16(cand[0], freq, (size_t)nsymbols * sizeof *freq);
  //@ ghost proof_rsum16_copy(&cand[0][0], freq, nsymbols);
'''),
    ('  for (int pass = 0; pass < passes; pass++) {\n',
     '''  /*@ loop invariant pass_sum: rsum16(freq, nsymbols) == nstates;
      loop invariant pass_big: 0 <= big < nsymbols;
      loop invariant pass_cur: 0 <= cur <= 400000;
      loop assigns pass, cur, freq[0 .. nsymbols - 1], cand[0][0 .. 255], cand[1][0 .. 255], b[0 .. 1],
                   loss[0 .. 255][0 .. 1];
  */
  for (int pass = 0; pass < passes; pass++) {
'''),
    ('    for (int i = 0; i < nsymbols; i++) {\n      // A single state cannot shrink, and growing one rarely pays.\n',
     '''    /*@ loop invariant 0 <= i <= nsymbols && 0 <= cur <= 400000;
        loop invariant rsum16(freq, nsymbols) == nstates;
        loop assigns i, moved, cur, freq[0 .. nsymbols - 1], cand[0][0 .. 255], cand[1][0 .. 255], b[0 .. 1],
                     loss[0 .. 255][0 .. 1];
        loop variant nsymbols - i;
    */
    for (int i = 0; i < nsymbols; i++) {
      // A single state cannot shrink, and growing one rarely pays.
'''),
    ('      int f = freq[i], g = freq[big];\n',
     '''      int f = freq[i], g = freq[big];
      //@ ghost proof_rsum16_bounds(freq, nsymbols);
      //@ assert 2 <= f <= nstates && 0 <= g <= nstates && i != big;
      //@ assert f <= 1024 && g <= 1024;
      //@ ghost body: ;
'''),
    ('        memcpy(freq, cand[best], (size_t)nsymbols * sizeof *freq);\n',
     '''        //@ assert rsum16(&cand[best][0], nsymbols) == nstates;
        //@ assert best == 0 || best == 1;
        //@ ghost copy_back: ;
        proof_copy16(freq, cand[best], (size_t)nsymbols * sizeof *freq);
        //@ assert \\forall integer j; 0 <= j < nsymbols ==> (&cand[best][0])[j] == \\at((&cand[best][0])[j], copy_back);
        //@ assert rsum16(&cand[best][0], nsymbols) == \\at(rsum16(&cand[best][0], nsymbols), copy_back);
        //@ assert rsum16(&cand[best][0], nsymbols) == nstates;
        //@ ghost proof_rsum16_copy(freq, &cand[best][0], nsymbols);
'''),
    ('        cur = b[best];\n',
     '''        //@ assert b[best] <= 400000;
        cur = b[best];
'''),
    ('      if (!nc) continue;\n',
     '''      //@ assert \\forall integer j; 0 <= j < nsymbols ==> freq[j] == \\at(freq[j], body);
      //@ assert rsum16(freq, nsymbols) == \\at(rsum16(freq, nsymbols), body);
      //@ assert rsum16(freq, nsymbols) == nstates;
      if (!nc) continue;
      //@ assert freq[i] == f && freq[big] == g;
      //@ ghost proof_rsum16_update2(freq, &cand[0][0], nsymbols, i, big);
      //@ ghost if (nc == 2) proof_rsum16_update2(freq, &cand[1][0], nsymbols, i, big);
      //@ assert rsum16(&cand[0][0], nsymbols) == nstates;
      //@ assert nc == 2 ==> rsum16(&cand[1][0], nsymbols) == nstates;
      //@ assert \\forall integer c; 0 <= c < nc ==> rsum16(&cand[c][0], nsymbols) == nstates;
'''),
    ('      for (int c = 0; c < nc; c++) {\n',
     '''      /*@ loop invariant 0 <= c <= nc && -1 <= best < c;
          loop assigns c, best, bv, loss[0 .. 255][0 .. 1];
          loop variant nc - c;
      */
      for (int c = 0; c < nc; c++) {
'''),
]

SEARCH_REWRITES += [
    ('      ts_exact_bits(nstates, nsymbols, cand, nc, syms, n, nways, b);\n',
     '''      ts_exact_bits(nstates, nsymbols, cand, nc, syms, n, nways, b);
      //@ assert rsum16(freq, nsymbols) == nstates;
'''),
    ('      if (best >= 0) {\n',
     '''      //@ assert rsum16(freq, nsymbols) == nstates;
      if (best >= 0) {
'''),
]

# ts_search's two-move loop, cut into proof_moves so each candidate is proved
# in a small context. generate() asserts the cut text and the call.
MOVES_OPEN = '      for (int k = 0; k < 2; k++) {\n'
MOVES_CALL = '      nc = proof_moves(cand, freq, nsymbols, i, big, f, g, pass, loss, saved, dirs);\n'
MOVES_CONTRACT = r"""
/*@ requires 1 <= nsymbols <= 256 && 0 <= i < nsymbols && 0 <= big < nsymbols && i != big;
    requires 2 <= f <= 1024 && 0 <= g <= 1024;
    requires \valid_read(freq + (0 .. nsymbols - 1)) && freq[i] == f && freq[big] == g;
    requires \valid(cand + (0 .. 1)) && \valid_read(loss + (0 .. 255));
    requires \valid(saved + (0 .. 1)) && \valid(dirs + (0 .. 1));
    requires \separated(cand + (0 .. 1), freq + (0 .. nsymbols - 1), saved + (0 .. 1),
                        dirs + (0 .. 1), loss + (0 .. 255));
    assigns cand[0][0 .. 255], cand[1][0 .. 255], saved[0 .. 1], dirs[0 .. 1];
    ensures 0 <= \result <= 2;
    ensures \forall integer c; 0 <= c < \result ==> 0 <= dirs[c] <= 1 && -24 <= saved[c] <= 24;
    ensures \forall integer c; 0 <= c < \result ==> cand[c][i] + cand[c][big] == f + g;
    ensures \forall integer c, j; 0 <= c < \result && 0 <= j < nsymbols && j != i && j != big ==>
              cand[c][j] == freq[j];
*/
static int proof_moves(uint16_t cand[2][LZFSE_ENCODE_LITERAL_SYMBOLS], const uint16_t *freq,
                       int nsymbols, int i, int big, int f, int g, int pass,
                       int32_t loss[LZFSE_ENCODE_LITERAL_SYMBOLS][2], int32_t *saved, int *dirs) {
  int nc = 0;
"""

MOVES_REWRITES = [
    ('      for (int k = 0; k < 2; k++) {\n',
     '''      /*@ loop invariant 0 <= k <= 2 && 0 <= nc <= k;
          loop invariant \\forall integer c; 0 <= c < nc ==>
            0 <= dirs[c] <= 1 && -24 <= saved[c] <= 24 && cand[c][i] + cand[c][big] == f + g;
          loop invariant \\forall integer c, j; 0 <= c < nc && 0 <= j < nsymbols && j != i && j != big ==>
            cand[c][j] == freq[j];
          loop assigns k, nc, saved[0 .. 1], dirs[0 .. 1], cand[0][0 .. 255], cand[1][0 .. 255];
          loop variant 2 - k;
      */
      for (int k = 0; k < 2; k++) {
'''),
    ('        memcpy(cand[nc], freq, (size_t)nsymbols * sizeof *freq);\n'
     '        cand[nc][i] = (uint16_t)fi;\n        cand[nc][big] = (uint16_t)fb;\n',
     '''        //@ assert k_range: 1 <= fi <= 1025 && 1 <= fb <= 1025 && fi + fb == f + g;
        proof_copy16(cand[nc], freq, (size_t)nsymbols * sizeof *freq);
        //@ assert k_copied: \\forall integer j; 0 <= j < nsymbols ==> cand[nc][j] == freq[j];
        cand[nc][i] = (uint16_t)fi;
        cand[nc][big] = (uint16_t)fb;
        //@ assert k_moved: cand[nc][i] == fi && cand[nc][big] == fb;
        //@ assert k_rest: \\forall integer j; 0 <= j < nsymbols && j != i && j != big ==> cand[nc][j] == freq[j];
'''),

]


def cut_moves(search):
    """Replace ts_search's k loop with MOVES_CALL; return proof_moves."""
    assert search.count(MOVES_OPEN) == 1
    start = search.index(MOVES_OPEN)
    end = search.index('\n      }\n', start) + len('\n      }\n')
    loop = search[start:end]
    assert loop.count('dirs[nc++] = k;') == 1 and 'return' not in loop and 'break' not in loop
    assert search[:start].endswith('      int dirs[2], nc = 0;\n      int32_t saved[2];\n')
    moves = MOVES_CONTRACT + rewrite(loop, MOVES_REWRITES) + '  return nc;\n}\n'
    return search[:start] + MOVES_CALL + search[end:], moves


TOP_REWRITES = [
    ('  for (uint32_t i = 0; i < s->n_matches; i++) {\n',
     '''  // ms and ds facts are stated as ls offsets, which the provers instantiate.
  /*@ loop invariant 0 <= i <= s->n_matches;
      loop invariant \\forall integer j; 0 <= j < i ==> ls[j] < 20;
      loop invariant \\forall integer j; LZFSE_MATCHES_PER_BLOCK <= j < LZFSE_MATCHES_PER_BLOCK + i ==> ls[j] < 20;
      loop invariant \\forall integer j; 2 * LZFSE_MATCHES_PER_BLOCK <= j < 2 * LZFSE_MATCHES_PER_BLOCK + i ==> ls[j] < 64;
      loop assigns i, d_prev, ls[0 .. s->n_matches - 1], ms[0 .. s->n_matches - 1],
                   ds[0 .. s->n_matches - 1];
      loop variant s->n_matches - i;
  */
  for (uint32_t i = 0; i < s->n_matches; i++) {
'''),
    ('    d_prev = d;\n',
     '''    //@ assert ls[i] < 20 && ms[i] < 20 && ds[i] < 64;
    d_prev = d;
'''),
    ('  ts_search(LZFSE_ENCODE_L_STATES,',
     '  //@ ghost before_l: ;\n  ts_search(LZFSE_ENCODE_L_STATES,'),
    ('  ts_search(LZFSE_ENCODE_M_STATES,',
     '''  //@ assert \\forall integer j; 0 <= j < 20 ==> h->m_freq[j] == \\at(h->m_freq[j], before_l);
  //@ assert \\forall integer j; 0 <= j < 64 ==> h->d_freq[j] == \\at(h->d_freq[j], before_l);
  //@ assert \\forall integer j; 0 <= j < 256 ==> h->literal_freq[j] == \\at(h->literal_freq[j], before_l);
  //@ assert rsum16(&h->m_freq[0], 20) == 64 && rsum16(&h->d_freq[0], 64) == 256;
  //@ assert rsum16(&h->literal_freq[0], 256) == 1024;
  //@ ghost before_m: ;
  ts_search(LZFSE_ENCODE_M_STATES,'''),
    ('  ts_search(LZFSE_ENCODE_D_STATES,',
     '''  //@ assert \\forall integer j; 0 <= j < 20 ==> h->l_freq[j] == \\at(h->l_freq[j], before_m);
  //@ assert \\forall integer j; 0 <= j < 64 ==> h->d_freq[j] == \\at(h->d_freq[j], before_m);
  //@ assert \\forall integer j; 0 <= j < 256 ==> h->literal_freq[j] == \\at(h->literal_freq[j], before_m);
  //@ assert rsum16(&h->l_freq[0], 20) == 64 && rsum16(&h->d_freq[0], 64) == 256;
  //@ assert rsum16(&h->literal_freq[0], 256) == 1024;
  //@ ghost before_d: ;
  ts_search(LZFSE_ENCODE_D_STATES,'''),
    ('  ts_search(LZFSE_ENCODE_LITERAL_STATES,',
     '''  //@ assert \\forall integer j; 0 <= j < 20 ==> h->l_freq[j] == \\at(h->l_freq[j], before_d);
  //@ assert \\forall integer j; 0 <= j < 20 ==> h->m_freq[j] == \\at(h->m_freq[j], before_d);
  //@ assert \\forall integer j; 0 <= j < 256 ==> h->literal_freq[j] == \\at(h->literal_freq[j], before_d);
  //@ assert rsum16(&h->l_freq[0], 20) == 64 && rsum16(&h->m_freq[0], 20) == 64;
  //@ assert rsum16(&h->literal_freq[0], 256) == 1024;
  //@ ghost before_lit: ;
  ts_search(LZFSE_ENCODE_LITERAL_STATES,'''),
    ('            s->literals, s->n_literals, 4, p);\n',
     '''            s->literals, s->n_literals, 4, p);
  //@ assert \\forall integer j; 0 <= j < 20 ==> h->l_freq[j] == \\at(h->l_freq[j], before_lit);
  //@ assert \\forall integer j; 0 <= j < 20 ==> h->m_freq[j] == \\at(h->m_freq[j], before_lit);
  //@ assert \\forall integer j; 0 <= j < 64 ==> h->d_freq[j] == \\at(h->d_freq[j], before_lit);
'''),
]


def function_text(source, header):
    start = source.index(header)
    end = source.index('\n}\n', start) + 3
    return source[start:end]


def rewrite(text, rewrites):
    for old, new in rewrites:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    return text


def shipping_types(internal):
    consts = '\n'.join(line for line in internal.splitlines()
                       if re.match(r'#define LZFSE_ENCODE_\w+_SYMBOLS ', line))
    end = internal.index('lzfse_compressed_block_header_v1;') + len('lzfse_compressed_block_header_v1;')
    start = internal.rfind('typedef struct {', 0, end)
    return consts + '\n' + internal[start:end] + '\n'


def generate(base_c, internal, mutant=None):
    code_bits = function_text(base_c, 'static inline int32_t ts_freq_code_bits(int f) {')
    exact = function_text(base_c, 'static void ts_exact_bits(')
    search = function_text(base_c, 'static void ts_search(')
    top = function_text(base_c, 'static void lzfse_table_search(')
    if mutant == 'move_unbalanced':
        search = search.replace('fb = g - dir;', 'fb = g;')
    defines = ('#define TS_RETRY_MAX_LOSS 8\n#define LZFSE_ENCODE_L_SYMBOLS 20\n'
               '#define LZFSE_ENCODE_M_SYMBOLS 20\n#define LZFSE_ENCODE_D_SYMBOLS 64\n'
               '#define LZFSE_ENCODE_LITERAL_SYMBOLS 256\n')
    header = HEADER.replace('#include <stddef.h>\n', '#include <stddef.h>\n' + shipping_types(internal), 1)
    search, moves = cut_moves(search)
    top = rewrite(top, TOP_REWRITES)
    if mutant == 'nways_odd':
        top = rewrite(top, [('s->literals, s->n_literals, 4, p);', 's->literals, s->n_literals + 1, 4, p);')])
    return (header + defines + CODE_BITS_CONTRACT + code_bits + '\n' + TS_STEP_FUNCTION + EXACT_CONTRACT + rewrite(exact, EXACT_REWRITES) + '\n' +
            moves + '\n' + SEARCH_CONTRACT + rewrite(search, SEARCH_REWRITES) + '\n' +
            TABLE_SEARCH_CONTRACT + top)


TACTICS = ('-wp-auto', 'wp:split,wp:range,wp:bitshift')
LEMMAS = ['proof_ts_step', 'proof_entry_at_64', 'proof_entry_at_256', 'proof_entry_at_1024', 'proof_rsum16_copy', 'proof_rsum16_update2', 'proof_rsum16_bounds']
FUNCTIONS = ['lzfse_table_search', 'ts_search', 'proof_moves', 'ts_exact_bits', 'ts_freq_code_bits']
TRANSFORMED = {
    'ts_exact_bits': 'its memcpy as proof_copy_entries, the same arguments; TS_STEP as a call '
                     'to proof_ts_step, which holds the macro statements',
    'ts_search': 'its three memcpy calls as proof_copy16, the same arguments; its k loop as a '
                 'call to proof_moves, which cut_moves() asserts',
    'proof_moves': 'the k loop of ts_search, with nc = 0 before it and return nc after it; '
                   'cut_moves() cuts it from the shipping body',
}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output')
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    csrc = root / 'crates/crushlzfse/csrc'
    base_c = (csrc / 'lzfse_encode_base.c').read_text()
    internal = (csrc / 'lzfse_internal.h').read_text()
    output = Path(args.output or root / 'harness/build/proofs-frama-lzfse-table-search')
    output.mkdir(parents=True, exist_ok=True)
    # The rsum frame across the copy back needs about a minute under load.
    verify('lzfse_table_search', generate(base_c, internal), output, FUNCTIONS + LEMMAS, 20,
           split=True, timeout=90, harness_functions=LEMMAS, transformed=TRANSFORMED,
           extra_args=TACTICS)
    if args.mutants:
        # A D symbol one too large (d_symbol + 1) gets no verdict, only timeouts.
        for m, fn in [('move_unbalanced', 'proof_moves'), ('nways_odd', 'lzfse_table_search')]:
            verify('lzfse_table_search_' + m, generate(base_c, internal, m), output,
                   [fn], 10, False, split=True, timeout=30, harness_functions=LEMMAS,
                   transformed=TRANSFORMED, extra_args=TACTICS)


if __name__ == '__main__':
    main()
