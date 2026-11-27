/*
 * Proof: crushlzfse_encode_buffer_advanced and crushlzfse_encode_buffer
 * in crates/crushlzfse/csrc/crushlzfse.c, for every level, every strategy
 * and parameter value, caller or internal scratch of any size, and the
 * LZVN and raw fallbacks.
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

void *proof_memset(void *s, int c, size_t n)
__CPROVER_requires(__CPROVER_w_ok(s, n))
__CPROVER_assigns(__CPROVER_object_upto(s, n))
__CPROVER_ensures(__CPROVER_return_value == s);

#define memset(s, c, n) proof_memset(s, c, n)

#include "crushlzfse.c"

size_t nondet_size(void);
int nondet_int(void);
int32_t nondet_i32(void);
_Bool nondet_bool(void);

/* Caller scratch of any size, or none. The sizes split at the size the
 * params need, so the comparison against it stays linear. */
static void proof_scratch(const crushlzfse_encode_params *params, _Bool *user,
                          void **scratch, size_t *scratch_size)
{
    *user = nondet_bool();
    if (!*user)
        return;
    size_t req = crushlzfse_scratch_size(params);
    size_t n = nondet_size();
    if (nondet_bool()) {
        __CPROVER_assume(n <= PROOF_MAX_OBJECT);
        *scratch_size = req + n;
    } else {
        __CPROVER_assume(n < req);
        *scratch_size = n;
    }
    *scratch = malloc(*scratch_size);
    __CPROVER_assume(*scratch != NULL);
}

void harness(void)
{
    /* Source up to one byte past the block limit, so the size check runs. */
    size_t sn = nondet_size();
    __CPROVER_assume(sn <= (size_t)LZFSE_ZOPT_BLOCK_SIZE + 1);
    /* An empty source may be NULL, as may an empty destination. */
    uint8_t *sbuf = sn == 0 && nondet_bool() ? NULL : malloc(sn);
    __CPROVER_assume(sbuf != NULL || sn == 0);

    size_t dn = nondet_size();
    __CPROVER_assume(dn <= PROOF_MAX_OBJECT);
    uint8_t *dbuf = dn == 0 && nondet_bool() ? NULL : malloc(dn);
    __CPROVER_assume(dbuf != NULL || dn == 0);
    __CPROVER_assume(sbuf == NULL || dbuf == NULL || !__CPROVER_same_object(sbuf, dbuf));

    /* The level API, or the advanced API with any strategy value. */
    crushlzfse_encode_params params;
    int level = nondet_int();
    const _Bool level_api = nondet_bool();
    if (level_api) {
        crushlzfse_params_for_level(level, &params);
    } else {
        params.strategy = nondet_int();
        /* Every field nondeterministic. */
        if (params.strategy == CRUSHLZFSE_STRATEGY_FAST) {
            params.p.fast.hash_bits = nondet_int();
            params.p.fast.min_match = nondet_int();
            params.p.fast.skip_shift = nondet_int();
            params.p.fast.max_step = nondet_int();
            params.p.fast.long_table = nondet_int();
            params.p.fast.lazy = nondet_int();
        } else if (params.strategy == CRUSHLZFSE_STRATEGY_LAZY) {
            params.p.lazy.hash_bits = nondet_int();
            params.p.lazy.hash_width = nondet_int();
            params.p.lazy.lookahead = nondet_int();
        } else {
            params.p.optimal.search_depth = nondet_int();
            params.p.optimal.iterations = nondet_int();
            params.p.optimal.enable_reparse = nondet_int();
            params.p.optimal.split_max_blocks = nondet_i32();
            params.p.optimal.hash_bits = nondet_i32();
            params.p.optimal.store_limit = nondet_i32();
            params.p.optimal.tuple_tax = nondet_i32();
            params.p.optimal.max_live_buckets = nondet_i32();
            params.p.optimal.table_search = nondet_i32();
        }
    }
    _Bool user_scratch = 0;
    void *scratch = NULL;
    size_t scratch_size = 0;
    proof_scratch(&params, &user_scratch, &scratch, &scratch_size);
    size_t out = level_api
        ? crushlzfse_encode_buffer(dbuf, dn, sbuf, sn, scratch, scratch_size, level)
        : crushlzfse_encode_buffer_advanced(dbuf, dn, sbuf, sn, scratch, scratch_size, &params);
    __CPROVER_assert(out <= dn, "out <= dst_size");
    if (sn > (size_t)LZFSE_ZOPT_BLOCK_SIZE)
        __CPROVER_assert(out == 0, "oversized input rejected");

    PROOF_REACHABLE(level_api && level < CRUSHLZFSE_LEVEL_MIN && out > 0, "level clamped up");
    PROOF_REACHABLE(level_api && level > CRUSHLZFSE_LEVEL_MAX && out > 0, "level clamped down");
    PROOF_REACHABLE(params.strategy == CRUSHLZFSE_STRATEGY_FAST && out > 0, "fast encode");
    PROOF_REACHABLE(params.strategy == CRUSHLZFSE_STRATEGY_LAZY && out > 0, "lazy encode");
    PROOF_REACHABLE(params.strategy == CRUSHLZFSE_STRATEGY_OPTIMAL && out > 0, "optimal encode");
    PROOF_REACHABLE(!level_api && params.strategy != CRUSHLZFSE_STRATEGY_FAST &&
                    params.strategy != CRUSHLZFSE_STRATEGY_LAZY &&
                    params.strategy != CRUSHLZFSE_STRATEGY_OPTIMAL, "unknown strategy");
    PROOF_REACHABLE(!level_api && params.strategy == CRUSHLZFSE_STRATEGY_OPTIMAL && out == 0 && !user_scratch &&
                    dn >= sn + 16 && sn <= (size_t)LZFSE_ZOPT_BLOCK_SIZE, "invalid optimal params rejected");
    PROOF_REACHABLE(user_scratch && out > 0, "user scratch");
    PROOF_REACHABLE(user_scratch && sn <= (size_t)LZFSE_ZOPT_BLOCK_SIZE && out == 0 &&
                    dn >= sn + 16, "insufficient scratch rejected");
    PROOF_REACHABLE(!user_scratch && out > 0, "internal scratch");
    PROOF_REACHABLE(sn == 0 && dn == 0, "empty input and zero output capacity");
    PROOF_REACHABLE(sn == 0 && dn >= 12 && out > 0, "empty input with raw frame capacity");
    PROOF_REACHABLE(sn > 0 && dn == 0, "nonempty input and zero output capacity");
    PROOF_REACHABLE(sn == (size_t)LZFSE_ZOPT_BLOCK_SIZE && dn == sn + 16 && out > 0,
                    "maximum single-block input and bound-sized output");
    PROOF_REACHABLE(sn >= LZVN_ENCODE_MIN_SRC_SIZE && sn < LZFSE_ENCODE_LZVN_THRESHOLD &&
                    out > 0 && out < sn, "small input compressed");

    if (scratch)
        free(scratch);
}
