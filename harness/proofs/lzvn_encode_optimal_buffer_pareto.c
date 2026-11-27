/*
 * Proof: lzvn_encode_optimal_buffer_pareto in crates/crushlzfse/csrc/lzvn_encode_base.c
 * meets its contract. The arrays, the padded source and possibly the output
 * share one allocation at arbitrary offsets; the contract's layout requires
 * (assumed on entry) pick the admissible ones. The headers are separate
 * objects, as encode_block_optimal_dp keeps them on its stack;
 * crushlzvn_encode_block_optimal_dp proves it establishes the requires.
 */
#include "proof.h"
#include <stdint.h>
#include <string.h>

#include "lzvn_encode_base.c"

size_t nondet_size(void);
int32_t nondet_i32(void);
_Bool nondet_bool(void);

static size_t total;

/* Any address in the allocation, up to one past its end. */
static uint8_t *at(uint8_t *base)
{
    size_t off = nondet_size();
    __CPROVER_assume(off <= total);
    return base + off;
}

void harness(void)
{
    total = nondet_size();
    __CPROVER_assume(total <= PROOF_MAX_OBJECT);
    uint8_t *base = malloc(total);
    __CPROVER_assume(base != NULL);

    lzvn_zopt_scratch *z = malloc(sizeof *z);
    lzvn_pareto_scratch *p = malloc(sizeof *p);
    __CPROVER_assume(z != NULL && p != NULL);
    z->search_depth = nondet_i32();
    z->cand_capacity = nondet_i32();
    z->max_tuples = nondet_i32();
    z->hash_bits = nondet_i32();
    z->cand_len = (int32_t *)at(base);
    z->cand_dist = (int32_t *)at(base);
    z->bt_head = (int32_t *)at(base);
    z->bt_son = (int32_t *)at(base);
    z->cand_count = (uint16_t *)at(base);
    z->tup_L = (uint32_t *)at(base);
    z->tup_M = (uint32_t *)at(base);
    z->tup_D = (uint32_t *)at(base);
    z->rev_len = (int32_t *)at(base);
    z->rev_dist = (int32_t *)at(base);
    z->rev_lit_run = (int32_t *)at(base);
    p->k_cap = nondet_i32();
    p->count = (int32_t *)at(base);
    p->worst_cost = (int32_t *)at(base);
    p->slots = (lzvn_pareto_slot *)at(base);

    size_t src_size = nondet_size();
    __CPROVER_assume(src_size <= (size_t)LZVN_ZOPT_BLOCK_SIZE + 1);
    size_t dst_size = nondet_size();
    __CPROVER_assume(dst_size <= PROOF_MAX_OBJECT);
    const uint8_t *src = nondet_bool() ? at(base) : malloc(src_size + LZVN_ZOPT_SRC_PADDING);
    _Bool adjacent = nondet_bool();
    uint8_t *dst = adjacent ? at(base) : malloc(dst_size);
    __CPROVER_assume(src != NULL && dst != NULL);

    size_t res = lzvn_encode_optimal_buffer_pareto(dst, dst_size, src, src_size, z, p);

    PROOF_REACHABLE(src_size > (size_t)LZVN_ZOPT_BLOCK_SIZE, "oversized src branch");
    PROOF_REACHABLE(src_size <= (size_t)LZVN_ZOPT_BLOCK_SIZE && res == 0, "failure return");
    PROOF_REACHABLE(res > 0 && !adjacent, "successful commit");
    PROOF_REACHABLE(res > 0 && adjacent, "successful commit beside scratch");
}
