/*
 * Proof: lzfse_zopt_scratch_init carves the optimal parse's scratch into the
 * layout the step contracts require (LZFSE_ZOPT_LAYOUT_OK in lzfse_zopt.h),
 * in an allocation of lzfse_zopt_scratch_size bytes, for every argument
 * value. crushlzfse.c passes nslots in [1, LZFSE_ENCODE_L_SYMBOLS]
 * (nslots_for) and the struct sits after the encoder state, which the
 * harness models as an arbitrary 8-byte-aligned prefix.
 */
#include "proof.h"
#include "lzfse_internal.h"

size_t nondet_size(void);
int32_t nondet_int(void);

void harness(void)
{
    int32_t cap = nondet_int(), smb = nondet_int(), hb = nondet_int();
    int32_t ts = nondet_int(), nslots = nondet_int();
    __CPROVER_assume(1 <= nslots && nslots <= LZFSE_ENCODE_L_SYMBOLS);
    size_t pre = nondet_size();
    __CPROVER_assume(pre <= 4096 && pre % 8 == 0);

    size_t size = lzfse_zopt_scratch_size(cap, smb, hb, nslots, ts);
    __CPROVER_assert(size >= sizeof(lzfse_zopt_scratch) && size <= PROOF_MAX_OBJECT, "scratch size in range");
    uint8_t *buf = malloc(pre + size);
    __CPROVER_assume(buf != NULL);
    lzfse_zopt_scratch *z = (lzfse_zopt_scratch *)(buf + pre);

    lzfse_zopt_scratch_init(z, cap, smb, hb, nslots, ts);

    __CPROVER_assert(LZFSE_ZOPT_LAYOUT_OK(z), "the carving establishes the layout");
    __CPROVER_assert(z->dp_nslots == nslots, "slot rows are nslots wide");
    __CPROVER_assert(z->table_search == 0 || z->ts_sym != NULL, "ts_sym carved when the table search is on");
    PROOF_REACHABLE(ts > 0, "table search carved");
    PROOF_REACHABLE(ts <= 0, "no table search");
    PROOF_REACHABLE(smb > 1, "several blocks");
    PROOF_REACHABLE(cap > ZOPT_MAX_STORE_LIMIT, "capacity clamped down");
    PROOF_REACHABLE(hb < ZOPT_MIN_HASH_BITS, "hash bits clamped up");
}
