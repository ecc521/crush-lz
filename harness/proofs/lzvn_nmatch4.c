/* nmatch4 contract used by the Frama-C Pareto DP body proofs. */
#include "proof.h"
#include "lzvn_encode_base.c"

static lzvn_offset proof_nmatch4(const unsigned char *src, lzvn_offset i, lzvn_offset j)
__CPROVER_requires(__CPROVER_r_ok(src + i, 4) && __CPROVER_r_ok(src + j, 4))
__CPROVER_assigns()
__CPROVER_ensures(0 <= __CPROVER_return_value && __CPROVER_return_value <= 4)
{
    return nmatch4(src, i, j);
}
size_t nondet_size(void);
lzvn_offset nondet_offset(void);
void harness(void)
{
    size_t size=nondet_size();
    lzvn_offset i=nondet_offset(),j=nondet_offset();
    __CPROVER_assume(size>=4 && size<=PROOF_MAX_OBJECT);
    __CPROVER_assume(0<=i && i<=(lzvn_offset)size-4 && 0<=j && j<=(lzvn_offset)size-4);
    uint8_t *buffer=malloc(size);
    __CPROVER_assume(buffer!=NULL);
    lzvn_offset n=proof_nmatch4(buffer,i,j);
    PROOF_REACHABLE(n==4,"four matching bytes");
    PROOF_REACHABLE(n==0,"first byte differs");
    PROOF_REACHABLE(n==2,"partial match");
    PROOF_REACHABLE(i==(lzvn_offset)size-4,"read at exact upper bound");
}
