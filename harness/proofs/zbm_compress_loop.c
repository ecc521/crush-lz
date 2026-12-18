#include "proof.h"
#include "libzbitmap.c"
#include "zbm_state.h"

size_t nondet_size(void);
_Bool nondet_bool(void);

/*
 * zbm_compress_generic's chunk loop (its loop contract and the call-site
 * requires of zbm_compress_single_chunk, which is replaced by its contract),
 * for any params the strategy accepts, caller or internal scratch, and any
 * source and destination. crushlzbitmap_encode_buffer reaches the same
 * function through the public API for every strategy at once; that target
 * does not finish in memory, so run.sh builds this file once per strategy
 * (PROOF_STRATEGY) with the strategy's own builder. PROOF_SUPPLY keeps the
 * caller-scratch path only: with the calloc path as well, CBMC is killed
 * at 40 GiB within seconds. The calloc arm of zbm_state_begin and
 * zbm_state_end's free are checked by crushlzbitmap_encode_chunk, and the
 * loop does not read where the state came from.
 */
void harness(void)
{
    crushlzbitmap_params params = nondet_params();
    __CPROVER_assume(zbm_validate_params(&params) == 0);
    __CPROVER_assume(params.strategy == PROOF_STRATEGY);

    size_t sn, dn;
    uint8_t *src = zbm_any_buffer(&sn);
    uint8_t *dst = zbm_any_buffer(&dn);
    __CPROVER_assume(!__CPROVER_same_object(src, dst));
    size_t src_size = nondet_size();
    __CPROVER_assume(src_size <= sn);

    #ifdef PROOF_SUPPLY
    _Bool supply_scratch = 1;
#else
    _Bool supply_scratch = nondet_bool();
#endif
    void *scratch = NULL;
    size_t scratch_size = 0;
    if (supply_scratch) {
        size_t need = crushlzbitmap_scratch_size(&params);
        scratch = malloc(need);
        __CPROVER_assume(scratch != NULL);
        __CPROVER_assume(!__CPROVER_same_object(scratch, src) && !__CPROVER_same_object(scratch, dst));
        scratch_size = need;
    }

    size_t out = 0;
    int rc = zbm_compress_generic(scratch, scratch_size, dst, dn, src, src_size, &out, PROOF_BUILDER, &params);

    if (rc == 0) {
        __CPROVER_assert(out <= dn, "out never exceeds the destination");
        __CPROVER_assert(out >= 4 + sizeof(struct zbm_chunk_hdr), "out includes magic and terminator chunk");
    }
    PROOF_REACHABLE(rc == 0 && src_size == 0, "empty input");
    PROOF_REACHABLE(rc == 0 && src_size > CRUSHLZBITMAP_CHUNK_SIZE, "more than one chunk");
    PROOF_REACHABLE(rc == 0 && supply_scratch, "caller scratch");
#ifndef PROOF_SUPPLY
    PROOF_REACHABLE(rc == 0 && !supply_scratch, "internal scratch");
    PROOF_REACHABLE(rc == ZBM_NOMEM, "internal scratch allocation failure");
#endif
    PROOF_REACHABLE(rc == ZBM_RANGE, "destination too small");
    if (scratch)
        free(scratch);
}
