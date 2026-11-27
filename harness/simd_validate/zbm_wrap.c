/*
 * The decoder's SIMD wrappers and zbm_copy_fwd from libzbitmap.c, exported
 * under the prefix PFX. run.sh compiles this three times: native branch on
 * the real intrinsics (R_), native branch on the models through the shadow
 * headers (D_), and the portable branch (P_). libzbitmap.c's own public
 * symbols are renamed by run.sh so the three copies link together.
 */
#include "libzbitmap.c"

#define CAT_(a, b) a##b
#define CAT(a, b) CAT_(a, b)

const char *CAT(PFX, branch)(void)
{
#if defined(CRUSH_SIMD_PORTABLE)
    return "portable";
#elif defined(CRUSH_SIMD_SHADOW_NEON) || defined(CRUSH_SIMD_SHADOW_X86)
    return "native-model";
#elif defined(__ARM_NEON)
    return "native-neon";
#else
    return "native-sse";
#endif
}

void CAT(PFX, blend8_row)(uint8_t *dst, const uint8_t *base,
                          const uint8_t *lits, const uint8_t *row)
{
    zbm_blend8_row(dst, base, lits, row);
}

void CAT(PFX, blend8_tab)(uint8_t *dst, const uint8_t *base,
                          const uint8_t *lits, uint8_t bmp)
{
    zbm_blend8(dst, base, lits, bmp);
}

void CAT(PFX, blend8_sel_inplace)(uint8_t *d, const uint8_t *lits,
                                  const uint8_t *row)
{
    zbm_sel_t sel = zbm_sel_load(row);
    zbm_blend8_sel(d, d, lits, sel);
}

void CAT(PFX, cpy8)(uint8_t *d, const uint8_t *s) { zbm_cpy8(d, s); }
void CAT(PFX, cpy16)(uint8_t *d, const uint8_t *s) { zbm_cpy16(d, s); }
void CAT(PFX, cpy32)(uint8_t *d, const uint8_t *s) { zbm_cpy32(d, s); }

void CAT(PFX, copy_fwd)(uint8_t *d, const uint8_t *s, uint32_t n)
{
    zbm_copy_fwd(d, s, n);
}

const uint8_t *CAT(PFX, blend_table)(void) { return &zbm_blend_row[0][0]; }

/* The DP's stay lookup over nvec vectors of candidates: the largest of the
 * lanes' (match and index < npp ? index + 1 : 0), or-ed across vectors. */
unsigned CAT(PFX, dp_match)(const uint16_t *cands, uint16_t npp, uint16_t p, int nvec)
{
    const uint16x8_t npp_vec = vdupq_n_u16(npp), pv = vdupq_n_u16(p);
    uint16x8_t acc = vdupq_n_u16(0);
    int j;

    for(j = 0; j < nvec; ++j) {
        const int b = 8 * j;
        uint16x8_t act = vandq_u16(ZBM_V8U16(b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8),
                                   vcltq_u16(ZBM_V8U16(b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7), npp_vec));
        acc = vorrq_u16(acc, vandq_u16(vceqq_u16(vld1q_u16(cands + b), pv), act));
    }
    return vmaxvq_u16(acc);
}
