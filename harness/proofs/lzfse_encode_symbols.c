/*
 * The encoder's value-to-symbol maps, for every L, M and D the block
 * invariant (LZFSE_BLOCK_VALUES_OK) allows: the symbol indexes the
 * occurrence, info and encoder tables of lzfse_encode_matches, value - base
 * fits the symbol's extra bits, and one match's raw and FSE bits fit the 54
 * the LMD writer budgets (FSE bits are at most log2 of the state count,
 * lzfse_fast_encoder_entry).
 */
#include "proof.h"
#include "lzfse_encode_base.c"

uint32_t nondet_u32(void);
int nondet_int(void);

void harness(void)
{
    int mode = nondet_int();
    uint32_t v = nondet_u32();
    __CPROVER_assume(mode >= 0 && mode <= 2);
    uint32_t limit = mode == 0 ? LZFSE_ENCODE_MAX_L_VALUE :
                     mode == 1 ? LZFSE_ENCODE_MAX_M_VALUE : LZFSE_ENCODE_MAX_D_VALUE;
    __CPROVER_assume(v <= limit);

    uint32_t sym, nsym;
    const uint8_t *bits;
    const int32_t *base;
    if (mode == 0) {
        sym = l_base_from_value((int32_t)v);
        nsym = LZFSE_ENCODE_L_SYMBOLS; bits = l_extra_bits; base = l_base_value;
    } else if (mode == 1) {
        sym = m_base_from_value((int32_t)v);
        nsym = LZFSE_ENCODE_M_SYMBOLS; bits = m_extra_bits; base = m_base_value;
    } else {
        sym = lzfse_d_symbol(v);
        nsym = LZFSE_ENCODE_D_SYMBOLS; bits = d_extra_bits; base = d_base_value;
    }
    __CPROVER_assert(sym < nsym, "symbol indexes its tables");
    __CPROVER_assert(base[sym] >= 0 && (uint32_t)base[sym] <= v &&
                     v - (uint32_t)base[sym] < ((uint32_t)1 << bits[sym]),
                     "value minus base fits the extra bits");
    /* encode_matches packs extra bits and base as bits | base << 5. */
    __CPROVER_assert(bits[sym] < 32 && (uint32_t)base[sym] < ((uint32_t)1 << 27),
                     "info word holds bits and base");
    /* Per match: D (15 raw + 8 FSE), M (11 + 6), L (8 + 6). */
    uint32_t max_raw = mode == 0 ? 8 : mode == 1 ? 11 : 15;
    __CPROVER_assert(bits[sym] <= max_raw, "raw bits within the match budget");

    PROOF_REACHABLE(mode == 0 && v == LZFSE_ENCODE_MAX_L_VALUE && sym == LZFSE_ENCODE_L_SYMBOLS - 1, "largest L");
    PROOF_REACHABLE(mode == 1 && v == LZFSE_ENCODE_MAX_M_VALUE && sym == LZFSE_ENCODE_M_SYMBOLS - 1, "largest M");
    PROOF_REACHABLE(mode == 2 && v == LZFSE_ENCODE_MAX_D_VALUE && sym == LZFSE_ENCODE_D_SYMBOLS - 1, "largest D");
    PROOF_REACHABLE(mode == 2 && v == 0 && sym == 0, "repeat D");
}
