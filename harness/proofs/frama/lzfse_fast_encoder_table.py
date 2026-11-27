#!/usr/bin/env python3
"""The FSE encoder table builders and one encoder step, at 64, 256 and 1024 states.

Proves the shipping fse_init_encoder_table, lzfse_fast_encoder_table and
lzfse_fast_encode (x86-64 entry layout) against the contracts
lzfse_encode_matches.py uses for them, which import TABLE_LOGIC,
BUILDER_CONTRACT and STEP_CONTRACT from here. For frequencies summing to at
most nstates, every entry of the built table takes each state in
[nstates, 2 nstates) to a state in that range and emits at most
log2(nstates) bits (entry_ok). The arm64 layout packs the same two words
into one uint64_t, which WP's bitwise model cannot unpack; the
lzfse_fast_encoder_entry CBMC target covers both layouts.

Trusted: rsum as a prefix sum (declared in axioms.json), C's modular
conversion to unsigned int at the one wrap the k = 0 entry uses, and
__builtin_clz on 1 .. 1024.
"""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify

STATES = ((64, 6), (256, 8), (1024, 10))

# entry_ok: the step from any state in [n, 2n), as lzfse_fast_encode
# computes it, emits at most log2(n) bits and stays in [n, 2n).
TABLE_LOGIC = r'''
/*@ predicate entry_ok_i(integer dnb, integer dstate, integer n) =
      \forall integer S; n <= S < 2 * n ==>
        (unsigned int)(S + dnb) / 65536 <= (n == 64 ? 6 : n == 256 ? 8 : 10) &&
        n <= (S >> ((unsigned int)(S + dnb) / 65536)) + dstate < 2 * n;
    predicate entry_ok(lzfse_fast_encoder_entry e, integer n) = entry_ok_i(e.dnb, e.dstate, n);
    predicate fast_table{L}(lzfse_fast_encoder_entry *t, integer nsymbols, integer n) =
      \forall integer j; 0 <= j < nsymbols ==> entry_ok(t[j], n);
    lemma shr16: \forall integer x; 0 <= x ==> (x >> 16) == x / 65536;
*/
'''

BUILDER_CONTRACT = r'''
/*@ requires nstates == 64 || nstates == 256 || nstates == 1024;
    requires 1 <= nsymbols <= 256;
    requires \valid_read(freq + (0 .. nsymbols - 1));
    requires \valid(t + (0 .. nsymbols - 1));
    requires \separated(freq + (0 .. nsymbols - 1), t + (0 .. nsymbols - 1));
    requires rsum16(freq, nsymbols) <= nstates;
    assigns t[0 .. nsymbols - 1];
    ensures fast_table(t, nsymbols, nstates);
*/
'''

STEP_CONTRACT = r'''
/*@ requires \valid(state) && \valid(accum) && \valid(accum_nbits) && \valid_read(t + symbol);
    requires \separated(state, accum, accum_nbits, t + symbol);
    requires (64 <= *state < 128 && entry_ok(t[symbol], 64) && *accum_nbits + 6 <= 64) ||
             (256 <= *state < 512 && entry_ok(t[symbol], 256) && *accum_nbits + 8 <= 64) ||
             (1024 <= *state < 2048 && entry_ok(t[symbol], 1024) && *accum_nbits + 10 <= 64);
    assigns *state, *accum, *accum_nbits;
    ensures \old(*state) < 128 ==> 64 <= *state < 128 && *accum_nbits <= \old(*accum_nbits) + 6;
    ensures 256 <= \old(*state) < 512 ==>
              256 <= *state < 512 && *accum_nbits <= \old(*accum_nbits) + 8;
    ensures 1024 <= \old(*state) ==> 1024 <= *state < 2048 && *accum_nbits <= \old(*accum_nbits) + 10;
    ensures \old(*accum_nbits) <= *accum_nbits;
*/
'''

LOGIC = r'''
/*@ axiomatic Sums {
      logic integer rsum16{L}(uint16_t *a, integer n) reads a[0 .. n - 1];
      axiom rsum16_zero{L}: \forall uint16_t *a; rsum16(a, 0) == 0;
      axiom rsum16_step{L}: \forall uint16_t *a, integer n; 0 <= n ==>
        rsum16(a, n + 1) == rsum16(a, n) + a[n];
    }
    axiomatic Wrap {
      axiom wrap32_neg: \forall integer x; -0x100000000 <= x < 0 ==>
        (unsigned int)x == x + 0x100000000;
      axiom wrap32: \forall integer x; 0x100000000 <= x < 0x200000000 ==>
        (unsigned int)x == x - 0x100000000;
    }
*/
''' + TABLE_LOGIC + '/*@ ' + '\n    '.join(
    f'lemma shr_{j}: \\forall integer x; 0 <= x ==> (x >> {j}) == x / {1 << j};' for j in range(1, 11)) + '\n*/\n'

CLZ = r'''
/* __builtin_clz on the values the builder passes it. */
/*@ requires 1 <= x <= 1024;
    assigns \nothing;
    ensures 1024 <= x < 2048 ==> \result == 21;
    ensures 512 <= x < 1024 ==> \result == 22;
    ensures 256 <= x < 512 ==> \result == 23;
    ensures 128 <= x < 256 ==> \result == 24;
    ensures 64 <= x < 128 ==> \result == 25;
    ensures 32 <= x < 64 ==> \result == 26;
    ensures 16 <= x < 32 ==> \result == 27;
    ensures 8 <= x < 16 ==> \result == 28;
    ensures 4 <= x < 8 ==> \result == 29;
    ensures 2 <= x < 4 ==> \result == 30;
    ensures 1 <= x < 2 ==> \result == 31;
*/
int proof_clz(unsigned int x);
#define __builtin_clz proof_clz
'''

RSUM_BOUNDS = r'''
/*@ ghost
  /@ requires 0 <= n <= 256;
     requires \valid_read(a + (0 .. n - 1));
     assigns \nothing;
     ensures \forall integer i; 0 <= i <= n ==> 0 <= rsum16(a, i) <= rsum16(a, n);
     ensures \forall integer k; 0 <= k < n ==> rsum16(a, k) + a[k] <= rsum16(a, n);
  @/
  void proof_rsum16_bounds(const uint16_t *a, int n) {
    /@ loop invariant 0 <= j <= n;
       loop invariant \forall integer i; 0 <= i <= j ==> 0 <= rsum16(a, i) <= rsum16(a, j);
       loop invariant \forall integer k; 0 <= k < j ==> rsum16(a, k) + a[k] <= rsum16(a, j);
       loop assigns j;
       loop variant n - j;
    @/
    for (int j = 0; j < n; j++) {
      /@ assert rsum16(a, j + 1) == rsum16(a, j) + a[j]; @/
    }
  }
*/
'''


def dnb_cases(f, n, L):
    """The table's dnb for each shift k, as constants Qed can fold."""
    return ' && '.join(f'(k == 0 ==> d == 0x100000000 - {n})' if k == 0 else
                       f'(k == {k} ==> d == ({k} << 16) - ({f} << {k}))' for k in range(L + 1))


def entry_lemmas():
    """Lemma functions: entry_ok for one state count and shift k, then a dispatcher."""
    out = []
    for n, L in STATES:
        for k in range(L + 1):
            p = 1 << k
            dnb = f'0x100000000 - {n}' if k == 0 else f'{k * 65536} - {p} * f'
            sdnb = f'0x100000000 - {n}' if k == 0 else f'({k} << 16) - (f << {k})'
            cast = f'S + ({dnb}) - 0x100000000' if k == 0 else f'S + ({dnb})'
            asserts = [f'  //@ assert (f << {k}) == {p} * f && ({k} << 16) == {k * 65536};']
            for rng, nb, side in ((f'{p} * f <= S < {2 * n}', k, 'hi'), (f'{n} <= S < {p} * f', k - 1, 'lo')):
                if side == 'lo' and k == 0:
                    continue
                for fact in (f'(unsigned int)(S + ({dnb})) == {cast}',
                             f'(unsigned int)(S + ({dnb})) / 65536 == {nb}',
                             f'{n} <= (S >> {nb}) + (off - f + {n}) < {2 * n}'):
                    asserts.append(f'  //@ assert \\forall integer S; {rng} ==> {fact};')
            out.append(f'''/*@ ghost
  /@ requires {n} <= (f << {k}) < {2 * n} && 0 <= off && off + f <= {n};
     assigns \\nothing;
     ensures entry_ok_i({sdnb}, off - f + {n}, {n});
  @/
  void proof_entry_{n}_{k}(int f, int off) {{
{chr(10).join(asserts)}
  }}
*/''')
        calls = '\n'.join(f'    {"else " if k else ""}if (k == {k}) proof_entry_{n}_{k}(f, off);'
                          for k in range(L + 1))
        out.append(f'''/*@ ghost
  /@ requires 0 <= k <= {L} && {n} <= (f << k) < {2 * n} && 0 <= off && off + f <= {n};
     requires {dnb_cases('f', str(n), L)} && s == off - f + {n};
     assigns \\nothing;
     ensures entry_ok_i(d, s, {n});
  @/
  void proof_entry_{n}(int k, int f, int off, unsigned int d, unsigned int s) {{
{calls}
  }}
*/''')
    out.append(r'''/*@ ghost
  /@ requires n == 64 || n == 256 || n == 1024;
     assigns \nothing;
     ensures entry_ok_i(0, 0, n);
  @/
  void proof_entry_zero(int n) {
  //@ assert \forall integer S; n <= S < 2 * n ==> (unsigned int)(S + 0) == S;
  //@ assert \forall integer S; n <= S < 2 * n ==> (unsigned int)(S + 0) / 65536 == 0;
  }
*/''')
    for n, L in STATES:
        cases = ' && '.join(f'({1 << (L - k)} <= f < {1 << (L - k + 1)} ==> k == {k})' for k in range(L + 1))
        body = '\n'.join(
            f'  {"else " if k else ""}if (k == {k}) {{ //@ assert (f << {k}) == {1 << k} * f && ({n} >> {k}) == {n >> k}; \n  }}'
            for k in range(L + 1))
        out.append(f'''/*@ ghost
  /@ requires 1 <= f <= {n};
     requires {cases};
     assigns \\nothing;
     ensures 0 <= k <= {L} && {n} <= (f << k) < {2 * n};
     ensures 1 <= ({n} >> k) <= {n} && 0 <= (f << k) - {n} < {n};
  @/
  void proof_shl_{n}(int f, int k) {{
{body}
  }}
*/''')
    return '\n'.join(out) + '\n'


ENTRY_FACTS = ('0 <= t[j].k <= (nstates == 64 ? 6 : nstates == 256 ? 8 : 10) && '
               'nstates <= (freq[j] << t[j].k) < 2 * nstates && '
               't[j].s0 == (freq[j] << t[j].k) - nstates && '
               '0 <= rsum16(freq, j) && rsum16(freq, j) + freq[j] <= nstates && '
               't[j].delta0 == rsum16(freq, j) - freq[j] + (nstates >> t[j].k)')

INIT_CONTRACT = r'''
/*@ requires nstates == 64 || nstates == 256 || nstates == 1024;
    requires 1 <= nsymbols <= 256;
    requires \valid_read(freq + (0 .. nsymbols - 1));
    requires \valid(t + (0 .. nsymbols - 1));
    requires \separated(freq + (0 .. nsymbols - 1), t + (0 .. nsymbols - 1));
    requires rsum16(freq, nsymbols) <= nstates;
    assigns t[0 .. nsymbols - 1];
    ensures \forall integer j; 0 <= j < nsymbols && freq[j] != 0 ==> ''' + ENTRY_FACTS + ''';
*/
'''

INIT_REWRITES = [
    ('  int n_clz = __builtin_clz(nstates);\n',
     '''  int n_clz = __builtin_clz(nstates);
  //@ assert (nstates == 64 && n_clz == 25) || (nstates == 256 && n_clz == 23) || (nstates == 1024 && n_clz == 21);
  //@ ghost proof_rsum16_bounds(freq, nsymbols);
  /*@ loop invariant 0 <= i <= nsymbols;
      loop invariant offset == rsum16(freq, i);
      loop invariant \\forall integer j; 0 <= j < i && freq[j] != 0 ==> ''' + ENTRY_FACTS + ''';
      loop assigns i, offset, t[0 .. nsymbols - 1];
      loop variant nsymbols - i;
  */
'''),
    ('    int k =\n        __builtin_clz(f) - n_clz; // shift needed to ensure N <= (F<<K) < 2*N\n',
     '''    //@ assert 1 <= f <= nstates && offset + f <= nstates;
    int k =
        __builtin_clz(f) - n_clz; // shift needed to ensure N <= (F<<K) < 2*N
    //@ ghost if (nstates == 64) proof_shl_64(f, k); else if (nstates == 256) proof_shl_256(f, k); else proof_shl_1024(f, k);
    //@ assert 0 <= k <= (nstates == 64 ? 6 : nstates == 256 ? 8 : 10);
    //@ assert nstates <= (f << k) < 2 * nstates;
    //@ assert 1 <= (nstates >> k) <= nstates && 0 <= (f << k) - nstates < nstates;
'''),
    ('    t[i].delta0 = (int16_t)(offset - f + (nstates >> k));\n',
     '''    t[i].delta0 = (int16_t)(offset - f + (nstates >> k));
    //@ assert t[i].s0 == (f << k) - nstates && t[i].k == k;
    //@ assert t[i].delta0 == rsum16(freq, i) - f + (nstates >> k);
    //@ assert \\forall integer j; 0 <= j < i && freq[j] != 0 ==> ''' + ENTRY_FACTS + ''';
'''),
]

TABLE_REWRITES = [
    ('  for (int i = 0; i < nsymbols; i++) {\n    if (freq[i] == 0) { t[i] = LZFSE_FAST_ENTRY(0, 0); continue; }\n',
     '''  //@ ghost proof_rsum16_bounds(freq, nsymbols);
  //@ ghost int off = 0;
  /*@ loop invariant 0 <= i <= nsymbols;
      loop invariant off == rsum16(freq, i);
      loop invariant \\forall integer j; 0 <= j < i ==> entry_ok(t[j], nstates);
      loop assigns i, off, t[0 .. nsymbols - 1];
      loop variant nsymbols - i;
  */
  for (int i = 0; i < nsymbols; i++) {
    if (freq[i] == 0) {
      //@ ghost proof_entry_zero(nstates);
      t[i] = LZFSE_FAST_ENTRY(0, 0); continue; }
'''),
    ('    t[i] = LZFSE_FAST_ENTRY(dnb, dstate);\n',
     '''    //@ assert k == 0 ==> freq[i] == nstates && e[i].s0 == 0;
    //@ assert 0 <= e[i].s0 < nstates && 0 <= k <= 10;
    //@ assert e[i].s0 == (freq[i] << k) - nstates;
    //@ assert ''' + dnb_cases('freq[i]', 'nstates', 10).replace('d ==', 'dnb ==') + ''';
    //@ assert dstate == off - freq[i] + nstates;
    /*@ ghost
      if (nstates == 64) proof_entry_64(k, freq[i], off, dnb, dstate);
      else if (nstates == 256) proof_entry_256(k, freq[i], off, dnb, dstate);
      else proof_entry_1024(k, freq[i], off, dnb, dstate);
    */
    t[i] = LZFSE_FAST_ENTRY(dnb, dstate);
    //@ assert t[i].dnb == dnb && t[i].dstate == dstate && entry_ok_i(dnb, dstate, nstates);
    //@ ghost off += freq[i];
'''),
]

STEP_REWRITES = [
    ('  uint32_t nbits = ((uint32_t)S + LZFSE_FAST_DNB(e)) >> 16;\n',
     '''  uint32_t nbits = ((uint32_t)S + LZFSE_FAST_DNB(e)) >> 16;
  //@ assert nbits == (unsigned int)(S + e.dnb) / 65536;
  //@ assert nbits <= 10 && *accum_nbits <= 58;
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


def generate(fse_c, fse_h, base_c, mutant=None):
    end = fse_h.index('} fse_encoder_entry;') + len('} fse_encoder_entry;')
    entry_type = fse_h[fse_h.rindex('typedef struct {', 0, end):end]
    layout = base_c[base_c.index('#else\ntypedef struct { uint32_t dnb, dstate; }') + 6:]
    layout = layout[:layout.index('#endif\n')]
    init = function_text(fse_c, 'void fse_init_encoder_table(int nstates, int nsymbols,')
    table = function_text(base_c, 'static void lzfse_fast_encoder_table(')
    step = function_text(base_c, 'LZFSE_INLINE void lzfse_fast_encode(')
    init, table = rewrite(init, INIT_REWRITES), rewrite(table, TABLE_REWRITES)
    if mutant == 'k_too_small':
        assert init.count('__builtin_clz(f) - n_clz;') == 1
        init = init.replace('__builtin_clz(f) - n_clz;', '__builtin_clz(f) - n_clz - 1;')
    if mutant == 'dstate_off_by_one':
        assert table.count('(nstates >> k) + nstates);') == 1
        table = table.replace('(nstates >> k) + nstates);', '(nstates >> k) + nstates + 1);')
    return ('#include <stdint.h>\n#include <stddef.h>\n#define LZFSE_INLINE static inline\n'
            '#define LZFSE_ENCODE_LITERAL_SYMBOLS 256\n' +
            entry_type + '\n' + layout + LOGIC + CLZ + RSUM_BOUNDS + entry_lemmas() +
            INIT_CONTRACT + init + '\n' +
            BUILDER_CONTRACT + table + '\n' +
            STEP_CONTRACT + rewrite(step, STEP_REWRITES))


TACTICS = ('-wp-auto', 'wp:split,wp:range,wp:bitshift')
LEMMAS = (['proof_rsum16_bounds', 'proof_entry_zero'] + [f'proof_shl_{n}' for n, _ in STATES] +
          [f'proof_entry_{n}' for n, _ in STATES] +
          [f'proof_entry_{n}_{k}' for n, L in STATES for k in range(L + 1)])
FUNCTIONS = ['fse_init_encoder_table', 'lzfse_fast_encoder_table', 'lzfse_fast_encode']
TRANSFORMED = {
    'lzfse_fast_encode': 'LZFSE_INLINE defined as static inline',
}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output')
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    csrc = root / 'crates/crushlzfse/csrc'
    fse_c = (csrc / 'lzfse_fse.c').read_text()
    fse_h = (csrc / 'lzfse_fse.h').read_text()
    base_c = (csrc / 'lzfse_encode_base.c').read_text()
    output = Path(args.output or root / 'harness/build/proofs-frama-lzfse-fast-encoder-table')
    output.mkdir(parents=True, exist_ok=True)
    verify('lzfse_fast_encoder_table', generate(fse_c, fse_h, base_c), output, FUNCTIONS + LEMMAS, 20,
           split=True, timeout=30, harness_functions=LEMMAS, transformed=TRANSFORMED,
           extra_args=TACTICS)
    if args.mutants:
        # offset += f + 1 ends in prover timeouts here (the rsum axioms in
        # context); CBMC's lzfse_encoder_offset_skips_state rejects it.
        for m, fn in [('k_too_small', 'fse_init_encoder_table'),
                      ('dstate_off_by_one', 'lzfse_fast_encoder_table')]:
            verify('lzfse_fast_encoder_table_' + m, generate(fse_c, fse_h, base_c, m), output,
                   [fn], 10, False, split=True, timeout=30, harness_functions=LEMMAS,
                   transformed=TRANSFORMED, extra_args=TACTICS)


if __name__ == '__main__':
    main()
