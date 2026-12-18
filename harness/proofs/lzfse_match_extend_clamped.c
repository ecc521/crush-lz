/*
 * Proof: match_extend in crates/crushlzfse/csrc/lzfse_internal.h, called with
 * a length above max_length. zopt_dp_forward's repeat probe does that at the
 * last position it probes, where the source has one byte of headroom
 * (max_length is 1, length is 2): the call reads nothing and returns
 * max_length. lzvn_match_extend proves the contract for length <= max_length;
 * this proves the length == 2, max_length >= 1 case the WP model in
 * frama/lzfse_zopt_dp_forward.py states (result at most max_length, at least
 * length when max_length allows it).
 */
#include "proof.h"
#include "lzvn_encode_base.c"

#if defined(EXPECT_MATCH_EXTEND_DUAL64) && !defined(LZFSE_MATCH_EXTEND_DUAL64)
#error "match_extend did not take the DUAL64 branch"
#endif
#if defined(EXPECT_MATCH_EXTEND_SSE2) && \
    (!defined(LZFSE_MATCH_EXTEND_SSE2) || !defined(CRUSH_SIMD_SHADOW_X86))
#error "match_extend did not take the SSE2 branch through the shadow headers"
#endif

size_t nondet_size(void);
uint32_t nondet_uint32(void);

static uint32_t proof_match_extend_clamped(const uint8_t *a, const uint8_t *b, uint32_t length, uint32_t max_length)
__CPROVER_requires(length == 2 && 1 <= max_length && max_length <= UINT32_MAX - 16)
__CPROVER_requires(__CPROVER_r_ok(a, (size_t)max_length + 7))
__CPROVER_requires(__CPROVER_r_ok(b, (size_t)max_length + 7))
__CPROVER_assigns()
__CPROVER_ensures(__CPROVER_return_value <= max_length)
__CPROVER_ensures(max_length < 2 ? __CPROVER_return_value == max_length : __CPROVER_return_value >= 2)
{
    return match_extend(a, b, length, max_length);
}

void harness(void)
{
    uint32_t max_length = nondet_uint32();
    uint32_t length = 2;
    __CPROVER_assume(1 <= max_length && max_length <= UINT32_MAX - 16);
    size_t an = nondet_size(), bn = nondet_size();
    __CPROVER_assume(an >= (size_t)max_length + 7 && an <= PROOF_MAX_OBJECT);
    __CPROVER_assume(bn >= (size_t)max_length + 7 && bn <= PROOF_MAX_OBJECT);
    uint8_t *a = malloc(an);
    uint8_t *b = malloc(bn);
    __CPROVER_assume(a != NULL && b != NULL);
    uint32_t r = proof_match_extend_clamped(a, b, length, max_length);
    PROOF_REACHABLE(max_length == 1 && r == 1, "max_length below the length: clamped");
    PROOF_REACHABLE(max_length >= 2 && r > 2, "extension");
    (void)r;
}
