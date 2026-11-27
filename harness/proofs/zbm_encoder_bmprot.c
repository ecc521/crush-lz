/* Exact shipping pair-to-key arithmetic used by append/count producers. */
#include "proof.h"
#include "libzbitmap.c"
uint8_t nondet_u8(void);
unsigned nondet_unsigned(void);
void harness(void)
{
    struct zbm_bmap bmap;
    bmap.bitmap = nondet_u8();
    bmap.period_bytecnt = nondet_u8();
    int key = zbm_bmprot(&bmap);
    __CPROVER_assert(0 <= key && key < ZBM_POSSIBLE_BMPROTS, "arbitrary byte pair key in table");
    PROOF_REACHABLE(bmap.bitmap == 255 && bmap.period_bytecnt == 255 && key == 1023,
                    "arbitrary maximum byte pair");
    __CPROVER_assume(bmap.period_bytecnt <= ZBM_MAX_PERIOD_BYTECNT);
    __CPROVER_assert(0 <= key && key < ZBM_POSSIBLE_BMPROTS, "pair key in table");
    __CPROVER_assert(key == 4 * (int)bmap.bitmap + bmap.period_bytecnt, "pair key arithmetic");
    __CPROVER_assert(key % 4 == bmap.period_bytecnt, "pair key has valid period count");
    int period_bytecnt = bmap.period_bytecnt;
    int direct = (int)bmap.bitmap << 2 | period_bytecnt;
    __CPROVER_assert(direct == key, "direct commit expression equals pair function");
    __CPROVER_assert(((int)bmap.bitmap << 2) == 4 * (int)bmap.bitmap, "bitmap shift equals multiplication");
    __CPROVER_assert(0 <= ((int)bmap.bitmap << 2) && ((int)bmap.bitmap << 2) <= 1020, "bitmap shift fits signed int");
    /* zbm_build_metadata_fast's fold of the (bitmap, period_bytecnt) key. */
    unsigned fk = nondet_unsigned();
    __CPROVER_assume(fk < (3u << 8));
    unsigned fold = (fk & 0xffu) << 2 | fk >> 8;
    __CPROVER_assert(fold == 4 * (fk % 256) + fk / 256, "fast fold index arithmetic");
    PROOF_REACHABLE(fk == 767 && fold == 1022, "last fast fold index");
    /* zbm_fast_loop_w's (bitmap, period_bytecnt) key. */
    unsigned fbm = nondet_unsigned(), fpbc = nondet_unsigned();
    __CPROVER_assume(fbm <= 255 && fpbc <= 2);
    unsigned fkey = fbm | fpbc << 8;
    __CPROVER_assert(fkey == fbm + 256 * fpbc, "fast pair key arithmetic");
    __CPROVER_assert((uint16_t)fkey == fkey, "fast pair key fits the pair");
    /* zbm_fast_loop_w's candidate clamp: out of [8, band + 8] becomes 8. */
    unsigned fd = nondet_unsigned(), fband = nondet_unsigned();
    __CPROVER_assume(fband <= 65535u - 8u);
    unsigned fc = fd - 8u <= fband ? fd : 8u;
    __CPROVER_assert(fc == (fd >= 8 && fd <= fband + 8 ? fd : 8u), "fast candidate clamp arithmetic");
    /* zbm_fast_loop_w's score seed and the distance field it reads back. */
    unsigned fsc = nondet_unsigned(), fbest = nondet_unsigned();
    __CPROVER_assume(fsc <= 8);
    __CPROVER_assert(((fsc << 20) & 0xffffu) == 0, "fast score seed has no distance");
    __CPROVER_assert((fbest & 0xffffu) == fbest % 65536, "fast distance field arithmetic");
    /* zbm_decide_block_row_generic's ring lane and reach test. */
    {
        uint64_t ring = ((uint64_t)nondet_unsigned() << 32) | nondet_unsigned();
        int i = (int)(nondet_unsigned() % 8u);
        uint32_t cp = (uint32_t)(ring >> (16 * (i & 3))) & 0xffffu;
        __CPROVER_assert(cp <= 0xffffu, "row ring lane is 16 bits");
        uint32_t rd = nondet_unsigned(), rband = nondet_unsigned();
        __CPROVER_assume(rband <= 65535u - 8u);
        __CPROVER_assert((rd - 8u > rband) == (rd < 8u || rd > rband + 8u), "row reach test arithmetic");
    }
    /* zbm_row_loop_w's stand-ins (harness/proofs/frama/row_loop.py). */
    {
        uint32_t lane = nondet_unsigned(), lband = nondet_unsigned();
        __CPROVER_assume(lband <= 65535u - 8u);
        uint32_t c = lane >> 24;
        int admit = c < 64u && (lane & 0xffffu) - 8u <= lband;
        __CPROVER_assert(admit == (lane / 16777216u < 64u && lane % 65536u >= 8u && lane % 65536u <= lband + 8u),
                         "row record test arithmetic");
        __CPROVER_assert(c == lane / 16777216u, "row lane cost field");
        int run = nondet_int();
        __CPROVER_assume(run >= -1 && run < ZBM_POSSIBLE_BMPROTS);
        __CPROVER_assert((run & (ZBM_POSSIBLE_BMPROTS - 1)) == (run == -1 ? 1023 : run), "row run slot arithmetic");
        uint32_t hx = nondet_unsigned();
        __CPROVER_assert((hx & 63) < 64u, "row hash mask");
        int keep = (int)(nondet_unsigned() & 1u), in = nondet_int();
        int kept = keep;
        kept &= in != 0;
        __CPROVER_assert(kept == (in ? keep : 0), "row guard conjunction");
    }
    /* The beam's stand-ins (harness/proofs/frama/beam.py). */
    {
        int lo = nondet_int(), hi = nondet_int();
        __CPROVER_assume(0 <= lo && lo < hi && hi < 1024);
        __CPROVER_assert(((lo + hi) >> 1) == (lo + hi) / 2, "partition midpoint arithmetic");
        long cost = (long)nondet_unsigned();
        uint16_t brun = (uint16_t)nondet_unsigned(), bper = (uint16_t)nondet_unsigned();
        int k = nondet_int();
        __CPROVER_assume(cost < (1L << 24) && brun < 8192 && 0 <= k && k < 1024);
        uint64_t bkey = (uint64_t)cost << 39 | (uint64_t)(8191u - brun) << 26 |
                        (uint64_t)bper << 10 | (unsigned)k;
        __CPROVER_assert(bkey % 1024 == (uint64_t)k, "beam key index field");
        uint64_t anykey = ((uint64_t)nondet_unsigned() << 32) | nondet_unsigned();
        __CPROVER_assert((anykey & 1023) == anykey % 1024, "beam key index extraction");
        unsigned ax = nondet_unsigned(), am = nondet_unsigned();
        __CPROVER_assert((ax & am) <= am, "mask bound");
        uint16_t sp = (uint16_t)nondet_unsigned();
        __CPROVER_assert(((uint32_t)(sp * 2654435761u) >> (32 - ZBM_BEAM_SEEN_BITS)) < (1u << ZBM_BEAM_SEEN_BITS),
                         "seen slot in the table");
        uint8_t kbm = (uint8_t)nondet_unsigned();
        int kpbc = nondet_int();
        __CPROVER_assume(kpbc >= 1 && kpbc <= 2);
        __CPROVER_assert((unsigned)(kbm | kpbc << 8) == kbm + 256u * (unsigned)kpbc, "beam pair key arithmetic");
        PROOF_REACHABLE(cost == (1L << 24) - 1 && brun == 0 && bper == 65535 && k == 1023, "widest beam key");
    }
    PROOF_REACHABLE(bmap.bitmap == 0 && bmap.period_bytecnt == 0 && key == 0, "first pair key");
    PROOF_REACHABLE(bmap.bitmap == 255 && bmap.period_bytecnt == 1 && key == 1021, "one byte maximum bitmap");
    PROOF_REACHABLE(bmap.bitmap == 255 && bmap.period_bytecnt == 2 && key == 1022, "last valid pair key");
}
