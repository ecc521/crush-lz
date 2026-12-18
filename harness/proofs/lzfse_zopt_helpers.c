/*
 * (match_extend's weaker contract is lzfse_match_extend_clamped.c.)
 * Proofs of the small helpers the optimal parse's DP proofs
 * (frama/lzfse_zopt_dp_forward.py, frama/lzfse_zopt_seed_greedy.py,
 * frama/lzfse_run_dp_range.py) declare with contracts instead of bodies:
 *
 *   PROOF_HELPER 0  copy_slot copies every field (lzfse_encode_base.c).
 *   PROOF_HELPER 2  load2 reads two bytes.
 *   PROOF_HELPER 3  l_base_from_value maps 0 to symbol 0 and every other
 *                   run to a symbol of at least 1, below 20.
 */
#include "proof.h"
#undef memcpy
#include "lzfse_encode_base.c"

size_t nondet_size(void);
uint32_t nondet_uint32(void);
int32_t nondet_int32(void);

#if PROOF_HELPER == 0
static void proof_copy_slot(lzfse_dp_slot *dst, const lzfse_dp_slot *src)
__CPROVER_requires(__CPROVER_w_ok(dst, sizeof *dst) && __CPROVER_r_ok(src, sizeof *src))
__CPROVER_requires(!__CPROVER_same_object(dst, src))
__CPROVER_assigns(__CPROVER_object_upto(dst, sizeof *dst))
__CPROVER_ensures(dst->cost == src->cost && dst->last_dist == src->last_dist &&
                  dst->run_len == src->run_len && dst->bucket == src->bucket &&
                  dst->prev_bucket == src->prev_bucket)
{
    copy_slot(dst, src);
}

void harness(void)
{
    lzfse_dp_slot a, b;
    a.cost = nondet_int32();
    a.last_dist = nondet_int32();
    a.run_len = (int16_t)nondet_int32();
    a.bucket = (int8_t)nondet_int32();
    a.prev_bucket = (int8_t)nondet_int32();
    memset(&b, 0, sizeof b);
    proof_copy_slot(&b, &a);
    PROOF_REACHABLE(a.cost < 0 && a.bucket != 0, "negative cost, nonzero bucket copied");
}
#elif PROOF_HELPER == 2
static uint16_t proof_load2(const void *ptr)
__CPROVER_requires(__CPROVER_r_ok(ptr, 2))
__CPROVER_assigns()
{
    return load2(ptr);
}

void harness(void)
{
    uint8_t *p = malloc(2);
    __CPROVER_assume(p != NULL);
    uint16_t v = proof_load2(p);
    PROOF_REACHABLE(v != 0, "nonzero load");
}
#else
static uint8_t proof_l_symbol_ladder(int32_t value)
__CPROVER_requires(0 <= value && value <= 315)
__CPROVER_assigns()
__CPROVER_ensures(__CPROVER_return_value < 20)
__CPROVER_ensures(value == 0 ? __CPROVER_return_value == 0 : __CPROVER_return_value >= 1)
{
    return l_base_from_value(value);
}

void harness(void)
{
    int32_t v = nondet_int32();
    uint8_t r = proof_l_symbol_ladder(v);
    PROOF_REACHABLE(v == 0, "zero");
    PROOF_REACHABLE(v == 315, "largest run");
    (void)r;
}
#endif
