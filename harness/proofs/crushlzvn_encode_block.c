/*
 * Proof: the block encoders in crates/crushlzfse/csrc/crushlzvn.c meet
 * CRUSHLZVN_BLOCK_CONTRACT. PROOF_BLOCK selects the function: encode_block
 * (the dispatch, strategies replaced by their contracts) or one strategy's
 * encode_block_fast, _greedy or _optimal (its callees replaced).
 */
#include "proof.h"

void *proof_memset(void *s, int c, size_t n)
__CPROVER_requires(__CPROVER_w_ok(s, n))
__CPROVER_assigns(__CPROVER_object_upto(s, n))
__CPROVER_ensures(__CPROVER_return_value == s);

#define memset(s, c, n) proof_memset(s, c, n)

#include "crushlzvn.c"

#ifndef PROOF_BLOCK
#error "define PROOF_BLOCK"
#endif

size_t nondet_size(void);
_Bool nondet_bool(void);
int nondet_int(void);
crushlzvn_encode_params nondet_params(void);

void harness(void)
{
    /* Callers size scratch with the query on params that may be invalid. */
    crushlzvn_encode_params any = nondet_params();
    size_t any_size = crushlzvn_scratch_size(nondet_bool() ? &any : NULL);
    __CPROVER_assert(any_size <= PROOF_MAX_OBJECT, "scratch size query in range");
    /* The internal size helpers clamp arbitrary arguments rather than reject. */
    __CPROVER_assert(lzvn_zopt_scratch_size(nondet_int(), nondet_int()) <= PROOF_MAX_OBJECT,
                     "any zopt arguments: size in range");
    __CPROVER_assert(lzvn_pareto_scratch_size(nondet_int()) <= PROOF_MAX_OBJECT,
                     "any pareto_k: size in range");

    /* The contract's requires constrain the params and sizes. Calling the
     * validator here also keeps the per-strategy validators the contracts
     * name in the program. */
    crushlzvn_encode_params params = nondet_params();
    const int valid = crushlzvn_params_valid(&params);

    size_t sn = nondet_size();
    __CPROVER_assume(sn <= (size_t)LZVN_ZOPT_BLOCK_SIZE);
    uint8_t *src = malloc(sn);
    __CPROVER_assume(src != NULL);

    size_t dn = nondet_size();
    __CPROVER_assume(dn <= PROOF_MAX_OBJECT);
    size_t scratch_size = nondet_size();
    __CPROVER_assume(scratch_size <= PROOF_MAX_OBJECT);

    /* Scratch and output separate, or adjacent ranges of one allocation. */
    _Bool adjacent = nondet_bool();
    uint8_t *scratch = malloc(scratch_size + (adjacent ? dn : 0));
    __CPROVER_assume(scratch != NULL);
    uint8_t *dst = adjacent ? scratch + scratch_size : malloc(dn);
    __CPROVER_assume(dst != NULL);

    size_t out = PROOF_BLOCK(dst, dn, src, sn, scratch, scratch_size, &params);

    PROOF_REACHABLE(out > 0 && !adjacent, "encoded");
    PROOF_REACHABLE(out > 0 && adjacent, "encoded beside scratch");
    PROOF_REACHABLE(out == 0 && valid, "nothing fits");
}
