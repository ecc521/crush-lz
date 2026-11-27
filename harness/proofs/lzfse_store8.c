/* Shipping memcpy-based store8 against the WP model store8 in
 * frama/lzfse_encode_matches.py. */
#include "proof.h"
#include "lzfse_internal.h"
static void proof_store8(void *destination, uint64_t value)
__CPROVER_requires(__CPROVER_w_ok(destination, 8))
__CPROVER_assigns(__CPROVER_object_upto(destination, 8))
{
    store8(destination, value);
}
size_t nondet_size(void);
uint64_t nondet_u64(void);
void harness(void)
{
    size_t size=nondet_size(),offset=nondet_size();
    __CPROVER_assume(size>=8 && size<=PROOF_MAX_OBJECT && offset<=size-8);
    uint8_t *buffer=malloc(size);
    __CPROVER_assume(buffer!=NULL);
    proof_store8(buffer+offset,nondet_u64());
    PROOF_REACHABLE(offset==size-8,"word at exact upper bound");
}
