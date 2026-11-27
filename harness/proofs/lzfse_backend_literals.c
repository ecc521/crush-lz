/*
 * Proof: lzfse_backend_literals in crates/crushlzfse/csrc/lzfse_encode_base.c meets its contract.
 */
#include "proof.h"
#include "lzfse_encode_base.c"

size_t nondet_size(void);
int nondet_int(void);
uint32_t nondet_u32(void);

void harness(void)
{
    lzfse_encoder_state s;
    /* Block arrays and counts nondeterministic, under the block invariant
     * the contract requires at a nondeterministic index. */
    memset(&s, 0, offsetof(lzfse_encoder_state, l_values));
    s.zopt = NULL;
    s.n_matches = nondet_u32();
    s.n_literals = nondet_u32();
    lzfse_proof_block_index = nondet_u32();

    size_t sn = nondet_size();
    __CPROVER_assume(sn <= PROOF_MAX_OBJECT);
    uint8_t *src = malloc(sn);
    __CPROVER_assume(src != NULL || sn == 0);

    size_t dn = nondet_size();
    __CPROVER_assume(dn > 0 && dn <= PROOF_MAX_OBJECT);
    uint8_t *dst = malloc(dn);
    __CPROVER_assume(dst != NULL);
    __CPROVER_assume(!__CPROVER_same_object(src, dst));

    s.src = src;
    s.src_end = (lzfse_offset)sn;
    s.src_literal = (lzfse_offset)(nondet_size());
    __CPROVER_assume(s.src_literal >= 0 && s.src_literal <= s.src_end);

    s.dst_begin = dst;
    s.dst_end = dst + dn;
    size_t dst_offset = nondet_size();
    __CPROVER_assume(dst_offset <= dn);
    s.dst = dst + dst_offset;

    lzfse_offset rem = s.src_end - s.src_literal;
    lzfse_offset L = (lzfse_offset)nondet_size();
    __CPROVER_assume(L >= 0 && L <= rem);

    int res = lzfse_backend_literals(&s, L);
    __CPROVER_assert(LZFSE_ENCODE_STATUS(res), "status in range");
    __CPROVER_assert(s.dst_begin == dst && s.dst_end == dst + dn, "keeps buffers");
    __CPROVER_assert(s.dst >= dst && s.dst <= dst + dn, "dst in range");
    __CPROVER_assert(s.src_literal >= 0 && s.src_literal <= s.src_end, "literal in range");

    PROOF_REACHABLE(res == LZFSE_STATUS_OK, "literals pushed ok");
    PROOF_REACHABLE(res == LZFSE_STATUS_DST_FULL, "literals dst full");
    PROOF_REACHABLE(res == LZFSE_STATUS_OK && lzfse_proof_block_index < s.n_matches, "literals after a stored match");
}
