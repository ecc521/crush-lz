/* Shipping memcpy-based load8 against the WP model proof_load8 in
 * frama/lzfse_literals_native.py and frama/lzfse_lmd_native.py. */
#include "proof.h"
#include "lzfse_internal.h"
static uint64_t proof_load8(const void *source)
__CPROVER_requires(__CPROVER_r_ok(source, 8))
__CPROVER_assigns()
{
    return load8(source);
}
size_t nondet_size(void);
void harness(void)
{
    size_t size=nondet_size(),offset=nondet_size();
    __CPROVER_assume(size>=8 && size<=PROOF_MAX_OBJECT && offset<=size-8);
    uint8_t *buffer=malloc(size);
    __CPROVER_assume(buffer!=NULL);
    (void)proof_load8(buffer+offset);
    PROOF_REACHABLE(offset==size-8,"word at exact upper bound");
}
