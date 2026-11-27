/*
 * Proof: crushlzvn_encode_buffer_advanced and crushlzvn_encode_buffer in
 * crates/crushlzfse/csrc/crushlzvn.c, for any level or params, any caller
 * scratch or internal scratch, and NULL empty buffers. encode_block is
 * replaced by its contract (target crushlzvn_encode_block).
 */
#include "proof.h"

void *proof_memset(void *s, int c, size_t n)
__CPROVER_requires(__CPROVER_w_ok(s, n))
__CPROVER_assigns(__CPROVER_object_upto(s, n))
__CPROVER_ensures(__CPROVER_return_value == s);

#define memset(s, c, n) proof_memset(s, c, n)

#include "crushlzvn.c"

size_t nondet_size(void);
int nondet_int(void);
_Bool nondet_bool(void);
crushlzvn_encode_params nondet_params(void);

/* Queries callers may make: NULL arguments, and the internal size helpers
 * on arbitrary arguments, which clamp rather than reject. */
static void queries(void)
{
    __CPROVER_assert(crushlzvn_params_for_level(nondet_int(), NULL) == CRUSHLZVN_LEVEL_INVALID,
                     "level query without output rejected");
    __CPROVER_assert(crushlzvn_scratch_size(NULL) == 0, "null params scratch size is 0");
    size_t z = lzvn_zopt_scratch_size(nondet_int(), nondet_int());
    __CPROVER_assert(z > 0 && z <= PROOF_MAX_OBJECT, "any zopt arguments: size in range");
    size_t k = lzvn_pareto_scratch_size(nondet_int());
    __CPROVER_assert(k > 0 && k <= PROOF_MAX_OBJECT, "any pareto_k: size in range");
}

void harness(void)
{
    queries();

    /* Source up to one byte past the block limit; an empty one may be NULL. */
    size_t sn = nondet_size();
    __CPROVER_assume(sn <= (size_t)LZVN_ZOPT_BLOCK_SIZE + 1);
    uint8_t *sbuf = sn == 0 && nondet_bool() ? NULL : malloc(sn);
    __CPROVER_assume(sbuf != NULL || sn == 0);

    size_t dn = nondet_size();
    __CPROVER_assume(dn <= PROOF_MAX_OBJECT);

    /* The level API, or the advanced API with every params field arbitrary. */
    const _Bool level_api = nondet_bool();
    int level = nondet_int();
    crushlzvn_encode_params params = nondet_params();
    if (level_api)
        crushlzvn_params_for_level(level, &params);

    /* Caller scratch of any size, sized by the query on the params given
     * (valid or not), or none. Caller scratch and output may be adjacent
     * ranges of one allocation, as in the LZFSE fallback. */
    size_t need = crushlzvn_scratch_size(&params);
    _Bool user_scratch = nondet_bool();
    _Bool adjacent = user_scratch && nondet_bool();
    size_t scratch_size = 0;
    void *scratch = NULL;
    uint8_t *dbuf;
    if (user_scratch) {
        scratch_size = nondet_bool() ? need : nondet_size();
        __CPROVER_assume(scratch_size <= PROOF_MAX_OBJECT);
        scratch = malloc(scratch_size + (adjacent ? dn : 0));
        __CPROVER_assume(scratch != NULL);
    }
    if (adjacent) {
        dbuf = (uint8_t *)scratch + scratch_size;
    } else {
        dbuf = dn == 0 && nondet_bool() ? NULL : malloc(dn);
        __CPROVER_assume(dbuf != NULL || dn == 0);
    }
    __CPROVER_assume(sbuf == NULL || dbuf == NULL || !__CPROVER_same_object(sbuf, dbuf));

    size_t out = level_api
        ? crushlzvn_encode_buffer(dbuf, dn, sbuf, sn, scratch, scratch_size, level)
        : crushlzvn_encode_buffer_advanced(dbuf, dn, sbuf, sn, scratch, scratch_size, &params);
    __CPROVER_assert(out <= dn, "out <= dst_size");
    if (sn > (size_t)LZVN_ZOPT_BLOCK_SIZE)
        __CPROVER_assert(out == 0, "oversized input rejected");
    if (user_scratch && scratch_size < need)
        __CPROVER_assert(out == 0, "insufficient scratch rejected");

    PROOF_REACHABLE(params.strategy == CRUSHLZVN_STRATEGY_FAST && out > 0, "fast encode");
    PROOF_REACHABLE(params.strategy == CRUSHLZVN_STRATEGY_GREEDY && out > 0, "greedy encode");
    PROOF_REACHABLE(params.strategy == CRUSHLZVN_STRATEGY_OPTIMAL && out > 0, "optimal encode");
    PROOF_REACHABLE(level_api && out > 0, "level encode");
    PROOF_REACHABLE(!level_api && out == 0 && sn > 0 && sn <= (size_t)LZVN_ZOPT_BLOCK_SIZE &&
                    !crushlzvn_params_valid(&params), "invalid params rejected");
    PROOF_REACHABLE(user_scratch && out > 0, "user scratch");
    PROOF_REACHABLE(adjacent && out > 0, "adjacent scratch and output");
    PROOF_REACHABLE(!user_scratch && out > 0, "internal scratch");
    PROOF_REACHABLE(!user_scratch && out == 0 && sn > 0 && sn <= (size_t)LZVN_ZOPT_BLOCK_SIZE &&
                    dbuf != NULL && crushlzvn_params_valid(&params), "allocation failure or empty output");
    PROOF_REACHABLE(sbuf == NULL && dbuf != NULL, "null empty source");
    PROOF_REACHABLE(dbuf == NULL && sbuf != NULL, "null empty destination");

    free(scratch);
}
