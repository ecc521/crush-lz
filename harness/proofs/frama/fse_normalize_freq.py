#!/usr/bin/env python3
"""Shipping fse_normalize_freq and fse_adjust_freqs: the normalized
frequencies sum to nstates and every used symbol keeps a nonzero frequency.

Trusted facts, all C or integer arithmetic rather than properties of the code:
rsum as a prefix sum (zero and step axioms, stated as axioms rather than a
recursive definition so a refuted mutant ends in a verdict, not an unfolding
timeout), its frame and point-update facts (induction over two memory
states), and __builtin_clz at the three shipping state counts.
"""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify


# Proves shift_right: Bit-Shift rewrites a constant shift as a division.
BITSHIFT = ('-wp-auto', 'wp:split,wp:bitshift')

HEADER = r'''
#include <stdint.h>
#include <stddef.h>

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
      axiom rsum16_update{L1,L2}: \forall uint16_t *a, integer n, k; 0 <= k < n ==>
        (\forall integer j; 0 <= j < n && j != k ==> \at(a[j], L1) == \at(a[j], L2)) ==>
        rsum16{L2}(a, n) == rsum16{L1}(a, n) - \at(a[k], L1) + \at(a[k], L2);
    }
    lemma shift_right: \forall integer x, k; 0 <= x <= 0x80000000 ==>
      (k == 0 ==> (x >> k) == x) && (k == 1 ==> (x >> k) == x / 2) &&
      (k == 2 ==> (x >> k) == x / 4) && (k == 3 ==> (x >> k) == x / 8) &&
      (k == 20 ==> (x >> k) == x / 0x100000) && (k == 22 ==> (x >> k) == x / 0x400000) &&
      (k == 24 ==> (x >> k) == x / 0x1000000);
*/

/*@ requires x == 64 || x == 256 || x == 1024;
    assigns \nothing;
    ensures x == 64 ==> \result == 25;
    ensures x == 256 ==> \result == 23;
    ensures x == 1024 ==> \result == 21;
*/
int proof_clz(unsigned int x);
#define __builtin_clz proof_clz

/* Lemma functions: WP proves each as a target, and ghost calls in the
   annotated shipping body instantiate them. */
/*@ ghost
  /@ requires 0 <= n <= 1024;
     requires \valid_read(a + (0 .. n - 1));
     assigns \nothing;
     ensures \forall integer i; 0 <= i <= n ==> 0 <= rsum16(a, i) <= rsum16(a, n);
     ensures \forall integer k; 0 <= k < n ==> a[k] <= rsum16(a, n);
  @/
  void proof_rsum16_bounds(uint16_t *a, int n) {
    /@ loop invariant 0 <= j <= n;
       loop invariant \forall integer i; 0 <= i <= j ==> 0 <= rsum16(a, i) <= rsum16(a, j);
       loop invariant \forall integer k; 0 <= k < j ==> a[k] <= rsum16(a, j);
       loop assigns j;
       loop variant n - j;
    @/
    for (int j = 0; j < n; j++) {
      /@ assert rsum16(a, j + 1) == rsum16(a, j) + a[j]; @/
    }
  }
*/
/*@ ghost
  /@ requires 0 <= n <= 1024;
     requires \valid_read(a + (0 .. n - 1));
     assigns \nothing;
     ensures \forall integer i; 0 <= i <= n ==> 0 <= rsum32(a, i) <= rsum32(a, n);
     ensures \forall integer k; 0 <= k < n ==> a[k] <= rsum32(a, n);
  @/
  void proof_rsum32_bounds(const uint32_t *a, int n) {
    /@ loop invariant 0 <= j <= n;
       loop invariant \forall integer i; 0 <= i <= j ==> 0 <= rsum32(a, i) <= rsum32(a, j);
       loop invariant \forall integer k; 0 <= k < j ==> a[k] <= rsum32(a, j);
       loop assigns j;
       loop variant n - j;
    @/
    for (int j = 0; j < n; j++) {
      /@ assert rsum32(a, j + 1) == rsum32(a, j) + a[j]; @/
    }
  }
*/
/*@ ghost
  /@ requires t <= s;
     assigns \nothing;
     ensures 0 <= (0x80000000 / s) * t;
     ensures s != 0 ==> (0x80000000 / s) * t <= 0x80000000;
  @/
  void proof_step_bound(uint32_t t, uint32_t s) { }
*/
'''

ADJUST_CONTRACT = r'''
/*@ requires 1 <= nsymbols <= 1024;
    requires \valid(freq + (0 .. nsymbols - 1));
    requires 0 <= overrun;
    requires rsum16(freq, nsymbols) - overrun >= nsymbols;
    assigns freq[0 .. nsymbols - 1];
    ensures rsum16(freq, nsymbols) == \old(rsum16(freq, nsymbols)) - overrun;
    ensures \forall integer j; 0 <= j < nsymbols ==> freq[j] <= \old(freq[j]);
    ensures \forall integer j; 0 <= j < nsymbols ==> \old(freq[j]) >= 1 ==> freq[j] >= 1;
*/
'''

ADJUST_LOOPS = (
    ('  for (int shift = 3; overrun != 0; shift--) {\n',
     r'''  /*@ loop invariant 0 <= overrun;
      loop invariant -1 <= shift <= 3;
      loop invariant overrun != 0 ==> shift >= 0;
      loop invariant rsum16(freq, nsymbols) - overrun ==
        \at(rsum16(freq, nsymbols), Pre) - \at(overrun, Pre);
      loop invariant \forall integer j; 0 <= j < nsymbols ==> freq[j] <= \at(freq[j], Pre);
      loop invariant \forall integer j; 0 <= j < nsymbols ==> \at(freq[j], Pre) >= 1 ==> freq[j] >= 1;
      loop assigns shift, overrun, freq[0 .. nsymbols - 1];
      loop variant shift + 1;
  */
  for (int shift = 3; overrun != 0; shift--) {
'''),
    ('    for (int sym = 0; sym < nsymbols; sym++) {\n      if (freq[sym] > 1) {\n',
     r'''    /*@ loop invariant 0 <= sym <= nsymbols;
        loop invariant 0 < overrun;
        loop invariant rsum16(freq, nsymbols) - overrun ==
          \at(rsum16(freq, nsymbols), Pre) - \at(overrun, Pre);
        loop invariant \forall integer j; 0 <= j < nsymbols ==> freq[j] <= \at(freq[j], Pre);
        loop invariant \forall integer j; 0 <= j < nsymbols ==> \at(freq[j], Pre) >= 1 ==> freq[j] >= 1;
        loop invariant shift == 0 ==> rsum16(freq, sym) <= sym;
        loop assigns sym, overrun, freq[0 .. nsymbols - 1];
        loop variant nsymbols - sym;
    */
    for (int sym = 0; sym < nsymbols; sym++) {
      if (freq[sym] > 1) {
'''),
)

# lzfse_encode_matches.py imports both texts; inventory.py checks the
# contracts match. A named predicate keeps the shift assertion provable.
NORMALIZE_LOGIC = r'''
/*@ predicate STATES_OK(integer nstates, integer nsymbols) =
      (nstates == 64 || nstates == 256 || nstates == 1024) && 1 <= nsymbols <= nstates;
*/
'''
NORMALIZE_CONTRACT = r'''
/*@ requires STATES_OK(nstates, nsymbols);
    requires \valid_read(t + (0 .. nsymbols - 1));
    requires \valid(freq + (0 .. nsymbols - 1));
    requires \separated(t + (0 .. nsymbols - 1), freq + (0 .. nsymbols - 1));
    requires rsum32(t, nsymbols) <= 0xFFFFFFFF;
    assigns freq[0 .. nsymbols - 1];
    ensures rsum16(freq, nsymbols) == nstates;
    ensures \forall integer j; 0 <= j < nsymbols ==> t[j] != 0 ==> freq[j] >= 1;
    ensures \forall integer j; 0 <= j < nsymbols ==> freq[j] <= nstates;
*/
'''

NORMALIZE_LOOPS = (
    ('  for (int i = 0; i < nsymbols; i++)\n    s_count += t[i];\n',
     r'''  //@ ghost proof_rsum32_bounds(t, nsymbols);
  /*@ loop invariant 0 <= i <= nsymbols;
      loop invariant s_count == rsum32(t, i);
      loop assigns i, s_count;
      loop variant nsymbols - i;
  */
  for (int i = 0; i < nsymbols; i++)
    s_count += t[i];
'''),
    ('  int shift = __builtin_clz(nstates) - 1;\n',
     r'''  int shift = __builtin_clz(nstates) - 1;
  /*@ assert (nstates == 64 && shift == 24) || (nstates == 256 && shift == 22) ||
             (nstates == 1024 && shift == 20); */
'''),
    ('    highprec_step = ((uint32_t)1 << 31) / s_count;\n',
     r'''    highprec_step = ((uint32_t)1 << 31) / s_count;
  //@ assert s_count != 0 ==> highprec_step == 0x80000000 / s_count;
'''),
    ('    freq[i] = f;\n',
     r'''    freq[i] = f;
    //@ assert freq[i] == f;
    //@ assert t[i] != 0 ==> freq[i] >= 1;
    //@ assert rsum16(freq, i) == \at(rsum16(freq, i), LoopCurrent);
    //@ assert rsum16(freq, i + 1) == rsum16(freq, i) + f;
'''),
    ('  if (-remaining < (max_freq >> 2)) {\n    freq[max_freq_sym] += remaining;\n',
     r'''  //@ ghost proof_rsum16_bounds(freq, nsymbols);
  //@ assert 0 <= (max_freq >> 2) <= max_freq;
  if (-remaining < (max_freq >> 2)) {
    //@ assert 0 <= max_freq + remaining <= nstates;
    //@ assert rsum16(freq, nsymbols) == nstates - remaining && freq[max_freq_sym] == max_freq;
    //@ ghost before_update: ;
    freq[max_freq_sym] += remaining;
    //@ assert freq[max_freq_sym] == max_freq + remaining;
    /*@ assert \forall integer j; 0 <= j < nsymbols && j != max_freq_sym ==>
          freq[j] == \at(freq[j], before_update); */
    /*@ assert rsum16(freq, nsymbols) == \at(rsum16(freq, nsymbols), before_update) -
          \at(freq[max_freq_sym], before_update) + freq[max_freq_sym]; */
    //@ assert rsum16(freq, nsymbols) == nstates;
'''),
    ('    fse_adjust_freqs(freq, -remaining, nsymbols);\n  }\n',
     r'''    fse_adjust_freqs(freq, -remaining, nsymbols);
  }
  //@ ghost proof_rsum16_bounds(freq, nsymbols);
'''),
    ('  for (int i = 0; i < nsymbols; i++) {\n\n    // Rescale',
     r'''  /*@ loop invariant 0 <= i <= nsymbols;
      loop invariant remaining == nstates - rsum16(freq, i);
      loop invariant 0 <= rsum16(freq, i) <= i * 1024;
      loop invariant 0 <= max_freq <= nstates;
      loop invariant 0 <= max_freq_sym < nsymbols;
      loop invariant i > 0 ==> max_freq_sym < i && freq[max_freq_sym] == max_freq;
      loop invariant i == 0 ==> max_freq == 0 && max_freq_sym == 0;
      loop invariant \forall integer j; 0 <= j < i ==> freq[j] <= max_freq;
      loop invariant \forall integer j; 0 <= j < i ==> t[j] != 0 ==> freq[j] >= 1;
      loop assigns i, remaining, max_freq, max_freq_sym, freq[0 .. nsymbols - 1];
      loop variant nsymbols - i;
  */
  for (int i = 0; i < nsymbols; i++) {

    // Rescale'''),
    ('    int f = (((t[i] * highprec_step) >> shift) + 1) >> 1;\n',
     r'''    //@ assert t[i] <= s_count;
    //@ ghost proof_step_bound(t[i], s_count);
    //@ assert (integer)t[i] * highprec_step <= 0x80000000;
    //@ assert (uint32_t)(t[i] * highprec_step) == (integer)t[i] * highprec_step;
    /*@ assert ((t[i] * highprec_step) >> shift) == (integer)t[i] * highprec_step /
          (shift == 24 ? 0x1000000 : shift == 22 ? 0x400000 : 0x100000); */
    //@ assert ((t[i] * highprec_step) >> shift) <= 2 * nstates;
    int f = (((t[i] * highprec_step) >> shift) + 1) >> 1;
    //@ assert 0 <= f <= nstates;
'''),
)


def extract(source, name, end_marker):
    start = source.index(name)
    end = source.index(end_marker, start)
    return source[start:end + len(end_marker)]


def annotate(body, edits):
    for old, new in edits:
        assert body.count(old) == 1, old
        body = body.replace(old, new, 1)
    return body


def generate(source, mutate=None):
    adjust = extract(source, 'static void fse_adjust_freqs(', '\n}\n')
    normalize = extract(source, 'void fse_normalize_freq(', '\n}\n')
    adjust = annotate(adjust, ADJUST_LOOPS)
    normalize = annotate(normalize, NORMALIZE_LOOPS)
    if mutate:
        adjust, normalize = mutate(adjust, normalize)
    return HEADER + NORMALIZE_LOGIC + ADJUST_CONTRACT + adjust + '\n' + NORMALIZE_CONTRACT + normalize


# Mutants that break the contract. Every one ends in prover timeouts, not a
# refutation (CVC4 and Z3 do not saturate on the rsum axioms), so none is
# evidence and replay does not run them: --trial-mutants runs them by hand.
MUTANTS = {
    # Leftover states are dropped instead of given to the most frequent symbol.
    'leftover_dropped': ('normalize', 'freq[max_freq_sym] += remaining;', 'freq[max_freq_sym] += 0;'),
    # Leftover states are given one too many.
    'leftover_plus_one': ('normalize', 'freq[max_freq_sym] += remaining;', 'freq[max_freq_sym] += remaining + 1;'),
    # A used symbol that rounds to zero keeps zero.
    'no_floor': ('normalize', 'if (f == 0 && t[i] != 0)\n      f = 1;', 'if (f == 0 && t[i] != 0)\n      f = 0;'),
    # The adjustment can take a symbol down to zero states.
    'adjust_to_zero': ('adjust', 'int n = (freq[sym] - 1) >> shift;', 'int n = freq[sym] >> shift;'),
    # The adjustment removes one state more than it accounts for.
    'adjust_overcount': ('adjust', 'freq[sym] -= n;', 'freq[sym] -= n + 1;'),
}


def mutation(which, old, new):
    def apply(adjust, normalize):
        if which == 'adjust':
            assert adjust.count(old) == 1
            return adjust.replace(old, new), normalize
        assert normalize.count(old) == 1
        return adjust, normalize.replace(old, new)
    return apply


LEMMAS = ('proof_rsum16_bounds', 'proof_rsum32_bounds', 'proof_step_bound')
FUNCTIONS = ['fse_adjust_freqs', 'fse_normalize_freq', *LEMMAS]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--trial-mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    source = (root / 'crates/crushlzfse/csrc/lzfse_fse.c').read_text()
    output = root / 'harness/build/proofs-frama-fse-normalize-freq'
    output.mkdir(parents=True, exist_ok=True)
    verify('fse_normalize_freq', generate(source), output,
           FUNCTIONS, 20, split=True, timeout=30, harness_functions=LEMMAS,
           extra_args=BITSHIFT)
    if args.trial_mutants:
        for name, (which, old, new) in MUTANTS.items():
            verify('fse_normalize_freq_' + name, generate(source, mutation(which, old, new)), output,
                   FUNCTIONS, 10, False, split=True, harness_functions=LEMMAS,
                   extra_args=BITSHIFT)


if __name__ == '__main__':
    main()
