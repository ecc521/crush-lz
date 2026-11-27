/* The v1-to-v2 header writers against the WP models
 * proof_encode_v1_freq_table and proof_encode_v1_state in
 * frama/lzfse_encode_matches.py: same requires, frame and ensures. The
 * state writer's header may sit in its own object or beside the output in
 * one; the freq writer's 360-entry loop uses fixed separate objects, which
 * still check its frame, since a write to the header is outside it.
 * PROOF_V1_STATE selects the state writer. Built with NDEBUG, as the crate
 * is. */
#include "proof.h"
#include "lzfse_encode_base.c"
#define V2 sizeof(lzfse_compressed_block_header_v2)
#ifndef PROOF_V1_STATE
static size_t proof_encode_v1_freq_table(uint8_t *out, const lzfse_compressed_block_header_v1 *in)
__CPROVER_requires(__CPROVER_w_ok(out, V2) && __CPROVER_r_ok(in, sizeof *in))
__CPROVER_requires(LZFSE_DISJOINT_RANGES(out, V2, in, sizeof *in))
__CPROVER_assigns(__CPROVER_object_upto(out, V2))
__CPROVER_ensures(__CPROVER_return_value <= V2)
{
    return lzfse_encode_v1_freq_table((lzfse_compressed_block_header_v2 *)out, in);
}
#define OUT_BYTES V2
#else
static void proof_encode_v1_state(uint8_t *out, const lzfse_compressed_block_header_v1 *in)
__CPROVER_requires(__CPROVER_w_ok(out, 32) && __CPROVER_r_ok(in, sizeof *in))
__CPROVER_requires(LZFSE_DISJOINT_RANGES(out, 32, in, sizeof *in))
__CPROVER_requires(in->literal_bits >= -7 && in->literal_bits <= 0)
__CPROVER_requires(in->lmd_bits >= -7 && in->lmd_bits <= 0)
__CPROVER_assigns(__CPROVER_object_upto(out, 32))
{
    lzfse_encode_v1_state((lzfse_compressed_block_header_v2 *)out, in);
}
#define OUT_BYTES 32
#endif
size_t nondet_size(void);
_Bool nondet_bool(void);
void harness(void)
{
#ifndef PROOF_V1_STATE
    uint8_t out[V2];
    lzfse_compressed_block_header_v1 in;
    size_t n = proof_encode_v1_freq_table(out, &in);
    PROOF_REACHABLE(n > offsetof(lzfse_compressed_block_header_v2, freq) + 600, "wide codes");
#else
    size_t size = nondet_size(), at = nondet_size(), hdr = nondet_size();
    __CPROVER_assume(size <= PROOF_MAX_OBJECT && size >= OUT_BYTES && at <= size - OUT_BYTES);
    uint8_t *buf = malloc(size);
    __CPROVER_assume(buf != NULL);
    const lzfse_compressed_block_header_v1 *in;
    _Bool shared = nondet_bool();
    if (shared) {
        __CPROVER_assume(size >= sizeof *in && hdr <= size - sizeof *in);
        in = (const lzfse_compressed_block_header_v1 *)(buf + hdr);
    } else {
        in = malloc(sizeof *in);
        __CPROVER_assume(in != NULL);
    }
    proof_encode_v1_state(buf + at, in);
    PROOF_REACHABLE(shared, "header beside the output");
    PROOF_REACHABLE(!shared, "header in its own object");
#endif
}
