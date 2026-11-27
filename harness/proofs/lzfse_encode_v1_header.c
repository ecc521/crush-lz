/*
 * The v1-to-v2 header writers of lzfse_encode_matches, for any v1 header:
 * lzfse_encode_v1_freq_table and lzfse_encode_v1_state write only the
 * sizeof(lzfse_compressed_block_header_v2) bytes at the destination, which
 * lzfse_encode_matches casts to the v2 header, and the returned header size
 * is at least the fixed fields and at most the whole header. This is the
 * byte-level contract frama/lzfse_encode_matches.py assumes as
 * proof_encode_v1_freq_table and proof_encode_v1_state, including its one
 * precondition: literal_bits and lmd_bits are in [-7, 0], as
 * fse_out_finish leaves them (7 + bits is signed). Built with NDEBUG, as the
 * crate is.
 */
#include "proof.h"
#include "lzfse_encode_base.c"

void harness(void)
{
    lzfse_compressed_block_header_v1 in;
    uint8_t dst[sizeof(lzfse_compressed_block_header_v2)];
    lzfse_compressed_block_header_v2 *out = (lzfse_compressed_block_header_v2 *)dst;

    size_t n = lzfse_encode_v1_freq_table(out, &in);
    __CPROVER_assert(n >= offsetof(lzfse_compressed_block_header_v2, freq) &&
                     n <= sizeof(lzfse_compressed_block_header_v2),
                     "header size within the v2 header");
    __CPROVER_assume(in.literal_bits >= -7 && in.literal_bits <= 0);
    __CPROVER_assume(in.lmd_bits >= -7 && in.lmd_bits <= 0);
    lzfse_encode_v1_state(out, &in);

    PROOF_REACHABLE(n == offsetof(lzfse_compressed_block_header_v2, freq) + 90, "all-zero tables, 2 bits each");
    PROOF_REACHABLE(n > offsetof(lzfse_compressed_block_header_v2, freq) + 600, "wide codes");
}
