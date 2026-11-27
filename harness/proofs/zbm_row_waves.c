#include "proof.h"
#include "libzbitmap.c"
#include "zbm_state.h"

uint64_t nondet_u64(void);

/* memcpy with its bytes: the lane checks below follow values through the
 * vector loads and constants, which the byte-havocking proof_memcpy
 * contract would lose. The group target checks no lane values, so it
 * checks both ranges and havocs the copy, as the contract does. */
void *proof_memcpy(void *d, const void *s, size_t n)
{
    unsigned char *p = d;
    const unsigned char *q = s;
    size_t i;

#if defined(PROOF_ROW_GROUP)
    __CPROVER_assert(__CPROVER_r_ok(q, n), "memcpy source readable");
    __CPROVER_assert(__CPROVER_w_ok(p, n), "memcpy destination writable");
    for(i = 0; i < n; ++i)
        p[i] = (unsigned char)nondet_u64();
#else
    for(i = 0; i < n; ++i)
        p[i] = q[i];
#endif
    return d;
}

/*
 * The row loop's vector helpers, as the Frama-C row loop proof states
 * them (harness/proofs/frama/row_loop.py), for any source position inside
 * an allocation of any size. PROOF_ROW_HASH and PROOF_ROW_HASH2 bound the
 * bucket indices, PROOF_ROW_RING the ring's admissibility mask,
 * PROOF_ROW_SCAN32 the AVX2 scan's footprint, PROOF_ROW_SCAN_LANE the scan
 * lane's encoding; otherwise the probe waves, whose loads must stay in
 * [src - (band + 8), src + 16) and, for probe and wave, whose lanes keep
 * lane_ok.
 */
static uint32x4_t any_u32x4(uint32_t a[4])
{
    int i;

    for(i = 0; i < 4; ++i)
        a[i] = nondet_u32();
    return vld1q_u32(a);
}

/* Lane values are checked on the portable build only: the native models
 * havoc encoder intrinsics such as vpaddq_u8 and vmovl_u16. The native
 * builds check the footprint. */
#if defined(CRUSH_SIMD_PORTABLE)
#  define LANE_ASSERT(c, msg) __CPROVER_assert((c), msg)
#else
#  define LANE_ASSERT(c, msg) ((void)0)
#endif

/* row_loop.py's lane_ok: a lane costing under 64 is admissible. */
static int lane_ok(uint32_t x, uint32_t band)
{
    return (x >> 24) >= 64 || ((x & 0xffffu) >= 8 && (x & 0xffffu) <= band + 8);
}

static int lanes_ok(uint32x4_t v, uint32_t band)
{
    return lane_ok(vgetq_lane_u32(v, 0), band) && lane_ok(vgetq_lane_u32(v, 1), band) &&
           lane_ok(vgetq_lane_u32(v, 2), band) && lane_ok(vgetq_lane_u32(v, 3), band);
}

void harness(void)
{
    size_t n;
    uint8_t *buf = zbm_any_buffer(&n);
    struct zbm_row_k k;
#if defined(PROOF_ROW_HASH) || defined(PROOF_ROW_HASH2)
    const uint8_t *src = zbm_any_ptr(buf, n);
    uint32x4_t hA, hB;
    uint32_t m[4];
    int sh = nondet_int(), i;

    __CPROVER_assume(src + 16 <= buf + n);
    k.mulv = any_u32x4(m);
#  if defined(PROOF_ROW_HASH)
    unsigned ways = nondet_u32();

    __CPROVER_assume(sh >= 16 && sh <= 31);
    __CPROVER_assume(ways <= 4 ? (ways == 1 || ways == 2 || ways == 4) : (ways == 8 && sh >= 17) || (ways == 16 && sh >= 18));
    k.nsh = vdupq_n_s32(-sh);
    zbm_row_hash8(src, &k, &hA, &hB);
    for(i = 0; i < 4; ++i) {
        __CPROVER_assert((size_t)vgetq_lane_u32(hA, i) * ways + ways <= 262144, "windows 0-3 in the main table");
        __CPROVER_assert((size_t)vgetq_lane_u32(hB, i) * ways + ways <= 262144, "windows 4-7 in the main table");
    }
    PROOF_REACHABLE(ways == 16 && sh == 18 && vgetq_lane_u32(hB, 3) == 16383, "last bucket of the widest table");
#  else
    __CPROVER_assume(sh >= 18 && sh <= 31);
    zbm_row_hash8_2(src, &k, vdupq_n_s32(-sh), &hA, &hB);
    for(i = 0; i < 4; ++i) {
        __CPROVER_assert((size_t)vgetq_lane_u32(hA, i) * 4 + 4 <= 65536, "windows 0-3 in the second table");
        __CPROVER_assert((size_t)vgetq_lane_u32(hB, i) * 4 + 4 <= 65536, "windows 4-7 in the second table");
    }
    PROOF_REACHABLE(sh == 18 && vgetq_lane_u32(hA, 0) == 16383, "last bucket of the second table");
#  endif
#elif defined(PROOF_ROW_RING)
    uint32_t ma[4], da[4];
    uint32_t band = nondet_u32();
    int i;

    (void)buf; (void)k;
    __CPROVER_assume(band <= 65527);
    for(i = 0; i < 4; ++i) {
        ma[i] = nondet_bool() ? 0xffffffffu : 0;
        da[i] = nondet_u32();
    }
    {
        uint32x4_t mru_ok = vld1q_u32(ma), d = vld1q_u32(da), bandv = vdupq_n_u32(band);
        /* The loop's expression, verbatim. */
        uint32x4_t r = vandq_u32(mru_ok, vcleq_u32(vsubq_u32(d, vdupq_n_u32(8)), bandv));

        for(i = 0; i < 4; ++i) {
            uint32_t x = vgetq_lane_u32(r, i);
            __CPROVER_assert(x == 0 || (x == 0xffffffffu && da[i] >= 8 && da[i] <= band + 8), "admissible lanes in reach");
        }
        PROOF_REACHABLE(vgetq_lane_u32(r, 2) == 0xffffffffu && da[2] == band + 8, "farthest admissible lane");
    }
#elif defined(PROOF_ROW_SCAN_LANE)
    /* proof_scan_lane in row_loop.py, against the loop's expressions verbatim. */
    uint32_t best = nondet_u32(), slit, soff, sok, sval, snx = nondet_u32();
    uint8_t sbm = (uint8_t)nondet_u32();
    const int la = nondet_bool();

    (void)buf; (void)k;
    __CPROVER_assume(snx <= 8);
    if(la) {
        __CPROVER_assume(best <= 0xffffu);
        slit = best >> 8;
        soff = (best & 0xffu) + 8u;
        sok = slit < 8u;
    } else {
        __CPROVER_assume(best <= 0xffu);
        slit = best >> 5;
        soff = (best & 31u) + 8u;
        sok = best != 0xffu;
    }
    sok &= nondet_bool();
    __CPROVER_assert(soff >= 8 && soff <= 263, "soff in [8, 263]");
    if(la) {
        __CPROVER_assert(!sok || 4u * slit + snx < 64, "an admissible scan lane costs under 64");
        sval = ((4u * slit + snx) << 24) | ((uint32_t)sbm << 16) | soff | (sok ? 0u : 1u << 30);
    } else {
        __CPROVER_assert(!sok || slit < 64, "an admissible scan lane costs under 64");
        sval = (slit << 24) | ((uint32_t)sbm << 16) | soff | (sok ? 0u : 128u << 24);
    }
    __CPROVER_assert((sval >> 24) >= 64 || (sok && (sval & 0xffffu) == soff), "a lane under 64 is the kept scan offset");
    PROOF_REACHABLE(la && sok && slit == 7 && snx == 8, "costliest kept scan lane");
#elif defined(PROOF_ROW_SCAN32)
    const uint8_t *g = zbm_any_ptr(buf, n);

    (void)k;
    __CPROVER_assume(g + 39 <= buf + n);
    (void)zbm_scan32(g, nondet_u64());
    PROOF_REACHABLE(g + 39 == buf + n, "scan ends at the allocation's end");
#else
    /* The probe waves: src - (band + 8) .. src + 16 readable, nothing more. */
    size_t o = nondet_size();
    uint32_t band = nondet_u32();
    const uint8_t *src;
    const int la = nondet_bool();
    uint32_t a[4], b[4], c[4];
    uint32_t lanebuf[16];
    uint32_t *lanes = nondet_bool() ? lanebuf : NULL;
    int nlanes = 0;
    int i;

    __CPROVER_assume(band <= 65527 && o >= band + 8 && o <= n && n - o >= 16);
    src = buf + o;
    k.bandv = vdupq_n_u32(band);
    k.nv2 = vreinterpretq_u8_u64(vdupq_n_u64(nondet_u64()));
    k.nx16 = vld1q_u8(src);
    /* The bit values as zbm_row_loop_w sets them: the lane costs count
     * differing bytes through them. */
    k.bits = ZBM_V8U8(1, 2, 4, 8, 16, 32, 64, (char)128);
    k.bits2 = vcombine_u8(k.bits, k.bits);
    k.bitsn = vcombine_u8(k.bits, ZBM_V8U8(1, 1, 1, 1, 1, 1, 1, 1));
#  if defined(PROOF_ROW_PROBE)
    for(i = 0; i < 4; ++i) {
        a[i] = nondet_bool() ? 0xffffffffu : 0;
        b[i] = nondet_u32();
        __CPROVER_assume(a[i] == 0 || (b[i] >= 8 && b[i] <= band + 8));
    }
    {
        uint32x4_t r = zbm_row_probe4(src, vld1q_u32(b), vld1q_u32(a), &k, la);

        LANE_ASSERT(lanes_ok(r, band), "probe lanes under 64 admissible");
    }
    (void)c; (void)lanes; (void)nlanes;
    PROOF_REACHABLE(la && a[3] && b[3] == band + 8 && band == 65527, "farthest probe, sixteen bytes");
#  elif defined(PROOF_ROW_WAVE)
    {
        uint32x4_t acc = any_u32x4(c);
        uint32x4_t E = any_u32x4(a), here = any_u32x4(b), r;

        __CPROVER_assume(lanes_ok(acc, band));
        r = zbm_row_slot_wave(src, E, here, &k, acc, la, lanes, &nlanes);
        __CPROVER_assert(nlanes == (lanes ? 4 : 0), "four lanes recorded");
        LANE_ASSERT(lanes_ok(r, band), "wave lanes under 64 admissible");
        for(i = 0; lanes && i < 4; ++i)
            LANE_ASSERT(lane_ok(lanebuf[i], band), "recorded wave lanes under 64 admissible");
        PROOF_REACHABLE(lanes && b[0] - a[0] == band + 8, "farthest slot recorded");
    }
#  else
    {
        uint32_t t0[16], t1[16], t2[16], t3[16];
        unsigned off = nondet_u32();
        uint32x4_t acc = any_u32x4(c), here = any_u32x4(b), r;

        for(i = 0; i < 16; ++i) {
            t0[i] = nondet_u32(); t1[i] = nondet_u32(); t2[i] = nondet_u32(); t3[i] = nondet_u32();
        }
        __CPROVER_assume(off <= 12);
        (void)a;
        /* No lane checks: group4 is four slot waves on arbitrary E, so
         * PROOF_ROW_WAVE's lane_ok result carries over. */
        r = zbm_row_group4(src, t0, t1, t2, t3, off, here, &k, acc, la, lanes, &nlanes);
        __CPROVER_assert(nlanes == (lanes ? 16 : 0), "sixteen lanes recorded");
        (void)r;
        PROOF_REACHABLE(lanes && off == 12, "last group of a 16-way bucket");
    }
#  endif
#endif
}
