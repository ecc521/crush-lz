/*
 * Proof: encode_block in crates/crushlzfse/csrc/crushlzfse.c meets its
 * contract: scratch carving, strategy dispatch and the LZVN and raw
 * fallbacks, for every valid params value, against the strategies'
 * contracts.
 */
#include "proof.h"
#include <string.h>
#include "crushlzvn.h"

/* Both dispatch sources define these file-static names. */
#define cand_capacity_for lzvn_cand_capacity_for
#define encode_block lzvn_encode_block
#define fast_params_valid lzvn_fast_params_valid
#define optimal_params_valid lzvn_optimal_params_valid
#define LEVEL_TABLE lzvn_LEVEL_TABLE
#include "crushlzvn.c"
#undef cand_capacity_for
#undef encode_block
#undef fast_params_valid
#undef optimal_params_valid
#undef LEVEL_TABLE

/* The memset model (TRUSTED proof_memset). The small clear of the encoder
 * state's counts, which the block invariant reads, keeps C memset's values;
 * larger clears (match tables) keep only its requires and write frame. The
 * body stays memset after body_match renames proof_memset. */
void *proof_memset(void *s, int c, size_t n)
{
    if (n <= 1024)
        return memset(s, c, n);
    __CPROVER_assert(__CPROVER_w_ok(s, n), "memset destination writable");
    __CPROVER_havoc_slice(s, n);
    return s;
}
#define memset proof_memset

#include "crushlzfse.c"

size_t nondet_size(void);
uint32_t nondet_u32(void);
_Bool nondet_bool(void);
crushlzfse_encode_params nondet_params(void);

void harness(void)
{
    lzfse_proof_block_index = nondet_u32();
    crushlzfse_encode_params params = nondet_params();
    __CPROVER_assume(CRUSHLZFSE_PARAMS_VALID(&params));

    size_t sn = nondet_size();
    __CPROVER_assume(sn <= (size_t)LZFSE_ZOPT_BLOCK_SIZE);
    uint8_t *src = sn == 0 && nondet_bool() ? NULL : malloc(sn);
    __CPROVER_assume(src != NULL || sn == 0);
    size_t dn = nondet_size();
    __CPROVER_assume(dn > 0 && dn <= PROOF_MAX_OBJECT);
    uint8_t *dst = malloc(dn);
    __CPROVER_assume(dst != NULL);

    void *scratch = malloc(crushlzfse_scratch_size(&params));
    __CPROVER_assume(scratch != NULL);

    uint32_t *seed = nondet_bool() ? malloc(LZFSE_LMD_STATS_WORDS * sizeof *seed) : NULL;
    uint32_t *stats = nondet_bool() ? malloc(LZFSE_LMD_STATS_WORDS * sizeof *stats) : NULL;
    int stats_valid = 0;

    size_t out = encode_block(dst, dn, src, sn, scratch, &params, seed, stats, &stats_valid);

    PROOF_REACHABLE(params.strategy == CRUSHLZFSE_STRATEGY_FAST && out > 0 && stats_valid, "fast stream");
    PROOF_REACHABLE(params.strategy == CRUSHLZFSE_STRATEGY_LAZY && out > 0 && stats_valid, "lazy stream");
    PROOF_REACHABLE(params.strategy == CRUSHLZFSE_STRATEGY_OPTIMAL && out > 0 && stats_valid, "optimal stream");
    PROOF_REACHABLE(out > 0 && !stats_valid && sn < LZFSE_ENCODE_LZVN_THRESHOLD, "fallback stream");
    PROOF_REACHABLE(out == 0, "nothing fits");
}
