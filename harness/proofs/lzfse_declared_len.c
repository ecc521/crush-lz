/* Full-span native framing parser, including empty, short and malformed
 * input. lzfse_declared_len_alias covers out_len inside the source
 * allocation. */
#include "proof.h"
#include "lzfse_decode_base.c"
size_t nondet_size(void);
void harness(void)
{
    size_t n=nondet_size();
    __CPROVER_assume(n<=PROOF_MAX_OBJECT);
    uint8_t *src=malloc(n!=0?n:1);
    __CPROVER_assume(src!=NULL);
    const _Bool end_marker=n>=4 && load4(src)==LZFSE_ENDOFSTREAM_BLOCK_MAGIC;
    size_t output;
    int status=lzfse_declared_len(src,src+n,&output);
    __CPROVER_assert(n>=4 || status==-1,"source shorter than a magic rejected");
    __CPROVER_assert(!end_marker || (status==0 && output==0),
                     "leading end marker reports zero length");
    PROOF_REACHABLE(n==0 && status==-1,"empty source rejected");
    PROOF_REACHABLE(n==1 && status==-1,"one-byte source rejected");
    PROOF_REACHABLE(status==0 && output==0,"empty stream accepted");
    PROOF_REACHABLE(status==0 && output>0,"nonempty stream accepted");
    PROOF_REACHABLE(status==-1 && n>32,"malformed stream rejected");
}
