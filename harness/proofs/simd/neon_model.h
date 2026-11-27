/*
 * C semantic models of the ARM NEON intrinsics the decoders use. See
 * README.md. Each model touches memory one byte at a time, so CBMC checks
 * the exact footprint, and is straight-line so loop contracts never see it.
 * harness/simd_validate checks every model against the hardware.
 *
 * Usable on its own (prefixed names, no clash with <arm_neon.h>) or through
 * the shadow include/arm_neon.h, which maps the real names onto these.
 */
#ifndef CRUSH_NEON_MODEL_H
#define CRUSH_NEON_MODEL_H

#include <stdint.h>

typedef struct { uint8_t b[8]; } M_uint8x8_t;
typedef struct { uint8_t b[16]; } M_uint8x16_t;

#define M_REP8(X) X(0) X(1) X(2) X(3) X(4) X(5) X(6) X(7)
#define M_REP16(X) M_REP8(X) X(8) X(9) X(10) X(11) X(12) X(13) X(14) X(15)

/* LD1 {Vt.8B}: reads p[0, 8), no alignment requirement. */
#define M_NEON_LD(i) r.b[i] = p[i];
static inline M_uint8x8_t M_vld1_u8(const uint8_t *p)
{
    M_uint8x8_t r;
    M_REP8(M_NEON_LD)
    return r;
}

/* LD1 {Vt.16B}: reads p[0, 16). */
static inline M_uint8x16_t M_vld1q_u8(const uint8_t *p)
{
    M_uint8x16_t r;
    M_REP16(M_NEON_LD)
    return r;
}

/* ST1 {Vt.8B}: writes p[0, 8). */
#define M_NEON_ST(i) p[i] = v.b[i];
static inline void M_vst1_u8(uint8_t *p, M_uint8x8_t v)
{
    M_REP8(M_NEON_ST)
}

/* ST1 {Vt.16B}: writes p[0, 16). */
static inline void M_vst1q_u8(uint8_t *p, M_uint8x16_t v)
{
    M_REP16(M_NEON_ST)
}

/* Lanes 0..7 from lo, 8..15 from hi. */
#define M_NEON_COMBINE(i) r.b[i] = lo.b[i]; r.b[8 + i] = hi.b[i];
static inline M_uint8x16_t M_vcombine_u8(M_uint8x8_t lo, M_uint8x8_t hi)
{
    M_uint8x16_t r;
    M_REP8(M_NEON_COMBINE)
    return r;
}

/* TBL Vd.8B, {Vn.16B}, Vm.8B: an index of 16 or more selects 0. */
#define M_NEON_TBL1(i) r.b[i] = idx.b[i] < 16 ? t.b[idx.b[i]] : 0;
static inline M_uint8x8_t M_vqtbl1_u8(M_uint8x16_t t, M_uint8x8_t idx)
{
    M_uint8x8_t r;
    M_REP8(M_NEON_TBL1)
    return r;
}

/* Lane-typed vectors for the encoder's fast search helpers. */
typedef struct { int8_t v[8]; } M_int8x8_t;
typedef struct { int8_t v[16]; } M_int8x16_t;
typedef struct { int16_t v[4]; } M_int16x4_t;
typedef struct { int16_t v[8]; } M_int16x8_t;
typedef struct { int32_t v[4]; } M_int32x4_t;
typedef struct { uint32_t v[4]; } M_uint32x4_t;
typedef struct { uint64_t v[1]; } M_uint64x1_t;
typedef struct { uint64_t v[2]; } M_uint64x2_t;

#define M_REP4(X) X(0) X(1) X(2) X(3)

/* LD1 {Vt.4S}: reads p[0, 4). */
#define M_NEON_LD32(i) r.v[i] = p[i];
static inline M_uint32x4_t M_vld1q_u32(const uint32_t *p)
{
    M_uint32x4_t r;
    M_REP4(M_NEON_LD32)
    return r;
}

/* ST1 {Vt.4S}: writes p[0, 4). */
#define M_NEON_ST32(i) p[i] = v.v[i];
static inline void M_vst1q_u32(uint32_t *p, M_uint32x4_t v)
{
    M_REP4(M_NEON_ST32)
}

#define M_NEON_DUP(i) r.v[i] = x;
static inline M_uint32x4_t M_vdupq_n_u32(uint32_t x)
{
    M_uint32x4_t r;
    M_REP4(M_NEON_DUP)
    return r;
}

static inline M_int32x4_t M_vdupq_n_s32(int32_t x)
{
    M_int32x4_t r;
    M_REP4(M_NEON_DUP)
    return r;
}

/* UMIN Vd.4S. */
#define M_NEON_MIN32(i) r.v[i] = a.v[i] < b.v[i] ? a.v[i] : b.v[i];
static inline M_uint32x4_t M_vminq_u32(M_uint32x4_t a, M_uint32x4_t b)
{
    M_uint32x4_t r;
    M_REP4(M_NEON_MIN32)
    return r;
}

/* UMINV Sd, Vn.4S. */
static inline uint32_t M_vminvq_u32(M_uint32x4_t a)
{
    uint32_t lo = a.v[0] < a.v[1] ? a.v[0] : a.v[1];
    uint32_t hi = a.v[2] < a.v[3] ? a.v[2] : a.v[3];
    return lo < hi ? lo : hi;
}

/* ORR Vd.16B. */
#define M_NEON_ORR32(i) r.v[i] = a.v[i] | b.v[i];
static inline M_uint32x4_t M_vorrq_u32(M_uint32x4_t a, M_uint32x4_t b)
{
    M_uint32x4_t r;
    M_REP4(M_NEON_ORR32)
    return r;
}

/* SHL Vd.4S, #n: n is an immediate in [0, 31]. */
#define M_NEON_SHL32(i) r.v[i] = a.v[i] << n;
static inline M_uint32x4_t M_vshlq_n_u32(M_uint32x4_t a, int n)
{
    M_uint32x4_t r;
    M_REP4(M_NEON_SHL32)
    return r;
}

/* USHL Vd.4S: each lane shifts by the signed low byte of b's lane, left
 * when positive, right when negative; 32 or more either way gives 0. */
#define M_NEON_USHL32(i)                                                      \
    { int s = (int8_t)(uint8_t)b.v[i];                                        \
      r.v[i] = s >= 32 || s <= -32 ? 0 : s >= 0 ? a.v[i] << s : a.v[i] >> -s; }
static inline M_uint32x4_t M_vshlq_u32(M_uint32x4_t a, M_int32x4_t b)
{
    M_uint32x4_t r;
    M_REP4(M_NEON_USHL32)
    return r;
}

/* Row tier probe addresses: exact models. */
#define M_NEON_SUB32(i) r.v[i] = a.v[i] - b.v[i];
static inline M_uint32x4_t M_vsubq_u32(M_uint32x4_t a, M_uint32x4_t b)
{
    M_uint32x4_t r;
    M_REP4(M_NEON_SUB32)
    return r;
}

#define M_NEON_AND32(i) r.v[i] = a.v[i] & b.v[i];
static inline M_uint32x4_t M_vandq_u32(M_uint32x4_t a, M_uint32x4_t b)
{
    M_uint32x4_t r;
    M_REP4(M_NEON_AND32)
    return r;
}

/* CMHS Vd.4S, Vm.4S, Vn.4S: all ones where a <= b. */
#define M_NEON_CLE32(i) r.v[i] = a.v[i] <= b.v[i] ? 0xffffffffu : 0;
static inline M_uint32x4_t M_vcleq_u32(M_uint32x4_t a, M_uint32x4_t b)
{
    M_uint32x4_t r;
    M_REP4(M_NEON_CLE32)
    return r;
}

/* BSL: bits of a where m is set, of b elsewhere. */
#define M_NEON_BSL32(i) r.v[i] = (m.v[i] & a.v[i]) | (~m.v[i] & b.v[i]);
static inline M_uint32x4_t M_vbslq_u32(M_uint32x4_t m, M_uint32x4_t a, M_uint32x4_t b)
{
    M_uint32x4_t r;
    M_REP4(M_NEON_BSL32)
    return r;
}

/* UMOV Wd, Vn.S[l]: l is an immediate in [0, 3]. */
static inline uint32_t M_vgetq_lane_u32(M_uint32x4_t v, int l)
{
    return v.v[l];
}

/*
 * Value havoc: these return an arbitrary vector. The fast scorer's cost
 * lanes, the bucket hash's products and the row probes' cost lanes go
 * through them; the proofs that reach them hold for any value, so they
 * need no hardware check.
 */
M_uint8x16_t nondet_M_uint8x16_t(void);
M_int8x8_t nondet_M_int8x8_t(void);
M_int8x16_t nondet_M_int8x16_t(void);
M_int16x4_t nondet_M_int16x4_t(void);
M_int16x8_t nondet_M_int16x8_t(void);
M_int32x4_t nondet_M_int32x4_t(void);
M_uint32x4_t nondet_M_uint32x4_t(void);
M_uint64x1_t nondet_M_uint64x1_t(void);
M_uint64x2_t nondet_M_uint64x2_t(void);
M_uint8x8_t nondet_M_uint8x8_t(void);
#define M_HAVOC1(name, R, A) \
    static inline R name(A a) { (void)a; return nondet_##R(); }
#define M_HAVOC2(name, R, A, B) \
    static inline R name(A a, B b) { (void)a; (void)b; return nondet_##R(); }
M_HAVOC1(M_vdupq_n_u64, M_uint64x2_t, uint64_t)
M_HAVOC1(M_vcreate_u64, M_uint64x1_t, uint64_t)
M_HAVOC2(M_vcombine_u64, M_uint64x2_t, M_uint64x1_t, M_uint64x1_t)
M_HAVOC1(M_vreinterpretq_u8_u64, M_uint8x16_t, M_uint64x2_t)
M_HAVOC1(M_vreinterpretq_s8_u8, M_int8x16_t, M_uint8x16_t)
M_HAVOC1(M_vreinterpretq_u32_s32, M_uint32x4_t, M_int32x4_t)
M_HAVOC1(M_vreinterpretq_u32_u8, M_uint32x4_t, M_uint8x16_t)
M_HAVOC2(M_vceqq_u8, M_uint8x16_t, M_uint8x16_t, M_uint8x16_t)
M_HAVOC2(M_vpaddq_u8, M_uint8x16_t, M_uint8x16_t, M_uint8x16_t)
M_HAVOC2(M_vqtbl1q_u8, M_uint8x16_t, M_uint8x16_t, M_uint8x16_t)
M_HAVOC1(M_vget_low_s8, M_int8x8_t, M_int8x16_t)
M_HAVOC1(M_vget_high_s8, M_int8x8_t, M_int8x16_t)
M_HAVOC1(M_vmovl_s8, M_int16x8_t, M_int8x8_t)
M_HAVOC1(M_vget_low_s16, M_int16x4_t, M_int16x8_t)
M_HAVOC1(M_vget_high_s16, M_int16x4_t, M_int16x8_t)
M_HAVOC1(M_vmovl_s16, M_int32x4_t, M_int16x4_t)
M_HAVOC2(M_vaddq_s32, M_int32x4_t, M_int32x4_t, M_int32x4_t)
M_HAVOC2(M_vcgtq_u32, M_uint32x4_t, M_uint32x4_t, M_uint32x4_t)
M_HAVOC2(M_vmulq_u32, M_uint32x4_t, M_uint32x4_t, M_uint32x4_t)
M_HAVOC2(M_vaddq_u32, M_uint32x4_t, M_uint32x4_t, M_uint32x4_t)
M_HAVOC2(M_vbicq_u32, M_uint32x4_t, M_uint32x4_t, M_uint32x4_t)
M_HAVOC2(M_vbicq_u8, M_uint8x16_t, M_uint8x16_t, M_uint8x16_t)
M_HAVOC2(M_vzip1q_u32, M_uint32x4_t, M_uint32x4_t, M_uint32x4_t)
M_HAVOC2(M_vzip2q_u32, M_uint32x4_t, M_uint32x4_t, M_uint32x4_t)
M_HAVOC2(M_vzip1q_u64, M_uint64x2_t, M_uint64x2_t, M_uint64x2_t)
M_HAVOC2(M_vzip2q_u64, M_uint64x2_t, M_uint64x2_t, M_uint64x2_t)
M_HAVOC1(M_vreinterpretq_u64_u32, M_uint64x2_t, M_uint32x4_t)
M_HAVOC1(M_vreinterpretq_u32_u64, M_uint32x4_t, M_uint64x2_t)
M_HAVOC1(M_vget_low_u8, M_uint8x8_t, M_uint8x16_t)
M_HAVOC1(M_vcnt_u8, M_uint8x8_t, M_uint8x8_t)
M_HAVOC2(M_vzip1_u8, M_uint8x8_t, M_uint8x8_t, M_uint8x8_t)
static inline M_uint32x4_t M_vshrq_n_u32(M_uint32x4_t a, int n) { (void)a; (void)n; return nondet_M_uint32x4_t(); }

#endif
