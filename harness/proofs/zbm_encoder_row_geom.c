/* The row table geometry the Frama-C row proofs state as row_geom, and the
 * bucket bound they take as proof_bucket_base. */
#include "proof.h"
#include "libzbitmap.c"
unsigned nondet_unsigned(void);
int nondet_int(void);
void harness(void)
{
    int sh = nondet_int();
    unsigned ways = nondet_unsigned();
    uint32_t key = nondet_unsigned();

    __CPROVER_assume(sh >= 16 && sh <= 31);
    __CPROVER_assume(ways == 1 || ways == 2 || ways == 4 || ways == 8 || ways == 16);
    int tables_ok = ((size_t)ways << (32 - sh)) <= ZBM_ROW_WAYS << CRUSHLZBITMAP_MAX_ROW_HASH_BITS;
    int row_geom = ways <= 4 || (ways == 8 && sh >= 17) || (ways == 16 && sh >= 18);
    __CPROVER_assert(tables_ok == row_geom, "row_geom is the table geometry");
    __CPROVER_assert(sizeof(((struct zbm_compress_state *)0)->row_tab) == 262144 * sizeof(uint32_t),
                     "main table entries");
    __CPROVER_assert(ZBM_ROW2_BYTES == 65536 * sizeof(uint32_t), "second table entries");
    {
        uint32_t pos = nondet_unsigned();

        __CPROVER_assert(zbm_row_slot(pos, ways) < ways, "slot inside its bucket");
    }
    if(row_geom) {
        size_t base = (size_t)zbm_row_bucket(key, sh) * ways;
        __CPROVER_assert(base + ways <= 262144, "bucket inside the main table");
    }
    /* The second index: ZBM_ROW2_WAYS a bucket, sh2 >= 32 - ZBM_ROW2_BITS. */
    {
        int sh2 = nondet_int();
        __CPROVER_assume(sh2 >= 32 - ZBM_ROW2_BITS && sh2 <= 31);
        size_t base2 = (size_t)zbm_row_bucket(key, sh2) * ZBM_ROW2_WAYS;
        __CPROVER_assert(base2 + ZBM_ROW2_WAYS <= 65536, "bucket inside the second table");
    }
    PROOF_REACHABLE(ways == 16 && sh == 18, "widest table");
}
