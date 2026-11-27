/*
 * Proof: crushlzfse_fast_skip in crates/crushlzfse/csrc/lzfse_encode_base.c
 * meets its contract, the stub frama/lzfse_fast_loop.py assumes.
 */
#include "proof.h"
#include "lzfse_encode_base.c"

size_t nondet_size(void);
int nondet_int(void);
uint32_t nondet_u32(void);

void harness(void)
{
    lzfse_encoder_state s;
    memset(&s, 0, offsetof(lzfse_encoder_state, l_values));
    s.zopt = NULL;
    s.n_matches = nondet_u32();
    s.n_literals = nondet_u32();
    lzfse_proof_block_index = nondet_u32();

    size_t sn = nondet_size();
    __CPROVER_assume(sn <= (size_t)LZFSE_ZOPT_BLOCK_SIZE);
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

    lzfse_offset ip = (lzfse_offset)nondet_size();
    int probed = nondet_int();
    int skip_shift = nondet_int();
    lzfse_offset max_step = (lzfse_offset)nondet_size();
    lzfse_offset ip0 = ip;
    lzfse_offset lit0 = s.src_literal;

    int res = crushlzfse_fast_skip(&s, s.src_literal, &ip, probed, skip_shift, max_step);

    PROOF_REACHABLE(res == LZFSE_STATUS_OK && s.src_literal == lit0, "probe skipped");
    PROOF_REACHABLE(res == LZFSE_STATUS_OK && s.src_literal > lit0, "literal run flushed");
    PROOF_REACHABLE(res == LZFSE_STATUS_DST_FULL, "flush dst full");
    PROOF_REACHABLE(ip == ip0 + max_step && max_step > probed, "stride capped");
}
