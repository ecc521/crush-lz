/*
 * One FSE encoder step through the shipping table builders
 * (fse_init_encoder_table, lzfse_fast_encoder_table) and lzfse_fast_encode,
 * at each shipping state count. For a symbol of frequency f whose
 * predecessors' frequencies sum to offset, with offset + f <= nstates, a
 * step from any state in [nstates, 2 * nstates) emits at most log2(nstates)
 * bits and lands in [nstates + offset, nstates + offset + f); a symbol of
 * frequency 0 emits nothing and keeps the state. So for any frequency table
 * summing to at most nstates, the state stays in range and a literal costs
 * at most 10 bits, an L or M 6 and a D 8: the budgets behind
 * lzfse_encode_matches's unchecked writes.
 */
#include "proof.h"
#include "lzfse_encode_base.c"
#include "lzfse_fse.c"

int nondet_int(void);
uint32_t nondet_u32(void);
uint64_t nondet_u64(void);

void harness(void)
{
    int sel = nondet_int();
    __CPROVER_assume(sel >= 0 && sel <= 2);
    int nstates = sel == 0 ? 64 : sel == 1 ? 256 : 1024;
    uint32_t log2n = sel == 0 ? 6 : sel == 1 ? 8 : 10;

    /* freq[0] is the offset of symbol 1, and symbol 0 has offset 0. */
    uint16_t freq[2];
    freq[0] = (uint16_t)nondet_u32();
    freq[1] = (uint16_t)nondet_u32();
    __CPROVER_assume((uint32_t)freq[0] + freq[1] <= (uint32_t)nstates);

    lzfse_fast_encoder_entry t[2];
    lzfse_fast_encoder_table(nstates, 2, freq, t);

    uint32_t symbol = nondet_u32();
    __CPROVER_assume(symbol <= 1);
    uint32_t offset = symbol ? freq[0] : 0;
    uint32_t f = freq[symbol];

    lzfse_fast_state S = (lzfse_fast_state)nondet_u64();
    __CPROVER_assume(S >= (lzfse_fast_state)nstates && S < (lzfse_fast_state)(2 * nstates));
    lzfse_fast_state S0 = S;
    uint64_t accum = nondet_u64();
    uint32_t accum_nbits = nondet_u32();
    __CPROVER_assume(accum_nbits <= 64 - 10);
    uint32_t nbits0 = accum_nbits;

    lzfse_fast_encode(&S, t, &accum, &accum_nbits, symbol);

    uint32_t emitted = accum_nbits - nbits0;
    __CPROVER_assert(emitted <= log2n, "at most log2(nstates) bits");
    __CPROVER_assert(f == 0 ? (emitted == 0 && S == S0)
                            : (S >= (lzfse_fast_state)(nstates + offset) &&
                               S < (lzfse_fast_state)(nstates + offset + f)),
                     "next state in the symbol's range");

    PROOF_REACHABLE(sel == 2 && f == 1 && emitted == 10, "rare literal costs 10 bits");
    PROOF_REACHABLE(f == (uint32_t)nstates && emitted == 0, "certain symbol costs nothing");
    PROOF_REACHABLE(symbol == 1 && f > 0 && offset > 0, "symbol after others");
    PROOF_REACHABLE(f == 0, "unused symbol");
}
