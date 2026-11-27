/*
 * Proof: crushlzfse_encode_buffer_chained in crates/crushlzfse/csrc/crushlzfse.c
 * meets its contract for any params, scratch, stats and buffers.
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



#include "crushlzfse.c"

size_t nondet_size(void);
int nondet_int(void);
int32_t nondet_i32(void);
_Bool nondet_bool(void);
uint32_t nondet_uint32(void);

/* Any params: a preset or every field nondeterministic. */
static void proof_params(crushlzfse_encode_params *params)
{
    if (nondet_bool()) {
        crushlzfse_params_for_level(nondet_int(), params);
        return;
    }
    params->strategy = nondet_int();
    if (params->strategy == CRUSHLZFSE_STRATEGY_FAST) {
        params->p.fast.hash_bits = nondet_int();
        params->p.fast.min_match = nondet_int();
        params->p.fast.skip_shift = nondet_int();
        params->p.fast.max_step = nondet_int();
        params->p.fast.long_table = nondet_int();
        params->p.fast.lazy = nondet_int();
    } else if (params->strategy == CRUSHLZFSE_STRATEGY_LAZY) {
        params->p.lazy.hash_bits = nondet_int();
        params->p.lazy.hash_width = nondet_int();
        params->p.lazy.lookahead = nondet_int();
    } else {
        params->p.optimal.search_depth = nondet_int();
        params->p.optimal.iterations = nondet_int();
        params->p.optimal.enable_reparse = nondet_int();
        params->p.optimal.split_max_blocks = nondet_i32();
        params->p.optimal.hash_bits = nondet_i32();
        params->p.optimal.store_limit = nondet_i32();
        params->p.optimal.tuple_tax = nondet_i32();
        params->p.optimal.max_live_buckets = nondet_i32();
        params->p.optimal.table_search = nondet_i32();
    }
}

void harness(void)
{
    /* Source up to one byte past the block limit; an empty one may be NULL. */
    size_t sn = nondet_size();
    __CPROVER_assume(sn <= (size_t)LZFSE_ZOPT_BLOCK_SIZE + 1);
    uint8_t *sbuf = sn == 0 && nondet_bool() ? NULL : malloc(sn);
    __CPROVER_assume(sbuf != NULL || sn == 0);

    size_t dn = nondet_size();
    __CPROVER_assume(dn <= PROOF_MAX_OBJECT);
    uint8_t *dbuf = dn == 0 && nondet_bool() ? NULL : malloc(dn);
    __CPROVER_assume(dbuf != NULL || dn == 0);
    __CPROVER_assume(sbuf == NULL || dbuf == NULL || !__CPROVER_same_object(sbuf, dbuf));

    crushlzfse_encode_params params;
    proof_params(&params);

    /* Caller scratch of any size, split at the size the params need, or none. */
    void *scratch = NULL;
    size_t scratch_size = 0;
    _Bool user_scratch = nondet_bool();
    if (user_scratch) {
        size_t req = crushlzfse_scratch_size(&params);
        size_t n = nondet_size();
        if (nondet_bool()) {
            __CPROVER_assume(n <= PROOF_MAX_OBJECT);
            scratch_size = req + n;
        } else {
            __CPROVER_assume(n < req);
            scratch_size = n;
        }
        scratch = malloc(scratch_size);
        __CPROVER_assume(scratch != NULL);
    }

    /* No stats, or stats holding a valid seed header or arbitrary words. */
    crushlzfse_stats stats;
    crushlzfse_stats *pstats = NULL;
    if (nondet_bool()) {
        pstats = &stats;
        if (nondet_bool())
            stats.opaque[0] = CRUSHLZFSE_STATS_MAGIC;
    }

    size_t out = crushlzfse_encode_buffer_chained(dbuf, dn, sbuf, sn, scratch, scratch_size, &params, pstats);
    __CPROVER_assert(out <= dn, "out <= dst_size");
    if (sn > (size_t)LZFSE_ZOPT_BLOCK_SIZE)
        __CPROVER_assert(out == 0, "oversized input rejected");
    if (out == 0 && pstats != NULL)
        __CPROVER_assert(pstats->opaque[0] == 0, "failed encode zeroes stats");
    if (pstats != NULL)
        __CPROVER_assert(pstats->opaque[0] == 0 || pstats->opaque[0] == CRUSHLZFSE_STATS_MAGIC,
                         "stats hold the magic or zeros");

    PROOF_REACHABLE(pstats == NULL && out > 0, "unchained");
    PROOF_REACHABLE(pstats != NULL && out > 0 && pstats->opaque[0] == CRUSHLZFSE_STATS_MAGIC, "stats passed on");
    PROOF_REACHABLE(pstats != NULL && out > 0 && pstats->opaque[0] == 0, "fallback stream clears stats");
    PROOF_REACHABLE(pstats != NULL && out == 0 && sn > (size_t)LZFSE_ZOPT_BLOCK_SIZE, "oversized input");
    PROOF_REACHABLE(pstats != NULL && out == 0 && user_scratch && sn <= (size_t)LZFSE_ZOPT_BLOCK_SIZE &&
                    dn >= sn + 16, "insufficient or invalid input rejected");
    PROOF_REACHABLE(user_scratch && out > 0, "user scratch");
    PROOF_REACHABLE(!user_scratch && out > 0, "internal scratch");

    if (scratch)
        free(scratch);
}
