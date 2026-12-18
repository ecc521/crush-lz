/*
 * Proof: lzfse_encode_base in crates/crushlzfse/csrc/lzfse_encode_base.c meets its contract.
 */
#include "proof.h"
#include "lzfse_encode_base.c"

size_t nondet_size(void);
int nondet_int(void);
uint32_t nondet_u32(void);
_Bool nondet_bool(void);
int32_t *nondet_ptr_i32(void);
uint32_t *nondet_ptr_u32(void);
uint16_t *nondet_ptr_u16(void);
uint8_t *nondet_ptr_u8(void);
lzfse_dp_slot *nondet_ptr_slot(void);
lzfse_offset *nondet_ptr_off(void);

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
    s.src_literal = 0;
    s.src_encode_i = 0;
    s.dst = dst;
    s.dst_begin = dst;
    s.dst_end = dst + dn;

    _Bool null_zopt = nondet_bool();
    if (!null_zopt) {
        /* The scratch the strategy entry's lzfse_zopt_scratch_init carves:
         * lzfse_zopt_carve proves that carving establishes
         * LZFSE_ZOPT_LAYOUT_OK for every argument, and this takes the layout
         * as given (arrays and counts otherwise arbitrary), so the step
         * contracts' requires are checked against it at each call. */
        size_t zn = nondet_size();
        __CPROVER_assume(zn >= sizeof(lzfse_zopt_scratch) && zn <= PROOF_MAX_OBJECT);
        lzfse_zopt_scratch *zp = malloc(zn);
        __CPROVER_assume(zp != NULL);
        zp->cand_len = nondet_ptr_i32();
        zp->cand_dist = nondet_ptr_i32();
        zp->bt_son = nondet_ptr_i32();
        zp->bt_head = nondet_ptr_i32();
        zp->cand_count = nondet_ptr_u16();
        zp->dp_slot = nondet_ptr_slot();
        zp->dp_nslot = nondet_ptr_u8();
        zp->dp_via_len = nondet_ptr_i32();
        zp->dp_via_dist = nondet_ptr_i32();
        zp->dp_cost0 = nondet_ptr_i32();
        zp->dp_dist0 = nondet_ptr_i32();
        zp->tup_L = nondet_ptr_u32();
        zp->tup_M = nondet_ptr_u32();
        zp->tup_D = nondet_ptr_u32();
        zp->best_tup_L = nondet_ptr_u32();
        zp->best_tup_M = nondet_ptr_u32();
        zp->best_tup_D = nondet_ptr_u32();
        zp->tuple_start_pos = nondet_ptr_off();
        zp->split_at = nondet_ptr_i32();
        zp->rev_len = nondet_ptr_i32();
        zp->rev_dist = nondet_ptr_i32();
        zp->rev_lit_run = nondet_ptr_i32();
        zp->ts_sym = nondet_ptr_u8();
        zp->cand_capacity = nondet_int();
        zp->hash_bits = nondet_int();
        zp->split_max_blocks = nondet_int();
        zp->table_search = nondet_int();
        zp->dp_nslots = nondet_int();
        zp->max_tuples = nondet_int();
        __CPROVER_assume(LZFSE_ZOPT_LAYOUT_OK(zp));
        /* Per-call configuration, which the encoder entry sets and
         * lzfse_encode_base clamps. */
        zp->search_depth = nondet_int();
        zp->iterations = nondet_int();
        zp->max_live_buckets = nondet_int();
        zp->tuple_tax = nondet_int();
        zp->enable_reparse = nondet_int();
        s.zopt = zp;
    } else {
        s.zopt = NULL;
    }

    int res = lzfse_encode_base(&s);
    __CPROVER_assert(LZFSE_ENCODE_STATUS(res), "status in range");
    __CPROVER_assert(s.dst_begin == dst && s.dst_end == dst + dn, "keeps buffers");
    __CPROVER_assert(s.dst >= dst && s.dst <= dst + dn, "dst in range");

    PROOF_REACHABLE(null_zopt, "null zopt rejected with error");
    PROOF_REACHABLE(!null_zopt && sn > (size_t)LZFSE_ZOPT_BLOCK_SIZE, "oversized block fallback to literals");
    PROOF_REACHABLE(!null_zopt && sn <= (size_t)LZFSE_ZOPT_BLOCK_SIZE && res == LZFSE_STATUS_OK, "encode ok");
    PROOF_REACHABLE(!null_zopt && sn <= (size_t)LZFSE_ZOPT_BLOCK_SIZE && res == LZFSE_STATUS_DST_FULL, "encode dst full");
}
