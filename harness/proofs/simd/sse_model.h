/*
 * C semantic models of the x86 SSE2/SSSE3 intrinsics the decoders use. See
 * README.md. Each model touches memory one byte at a time, so CBMC checks
 * the exact footprint, and is straight-line so loop contracts never see it.
 * Lane i of the 128-bit value is byte i in memory (little-endian).
 * harness/simd_validate checks every model against the hardware.
 */
#ifndef CRUSH_SSE_MODEL_H
#define CRUSH_SSE_MODEL_H

#include <stdint.h>

typedef struct { uint8_t b[16]; } M_m128i;

#define M_REP8(X) X(0) X(1) X(2) X(3) X(4) X(5) X(6) X(7)
#define M_REP16(X) M_REP8(X) X(8) X(9) X(10) X(11) X(12) X(13) X(14) X(15)
#define M_SSE_ZERO16(i) r.b[i] = 0;

/* MOVQ xmm, m64: reads p[0, 8); lanes 8..15 are zero. No alignment. */
#define M_SSE_LD(i) r.b[i] = p[i];
#define M_SSE_ZERO_HI(i) r.b[8 + i] = 0;
static inline M_m128i M_mm_loadl_epi64(const uint8_t *p)
{
    M_m128i r;
    M_REP8(M_SSE_LD)
    M_REP8(M_SSE_ZERO_HI)
    return r;
}

/* MOVDQU xmm, m128: reads p[0, 16). */
static inline M_m128i M_mm_loadu_si128(const uint8_t *p)
{
    M_m128i r;
    M_REP16(M_SSE_LD)
    return r;
}

/* MOVQ m64, xmm: writes p[0, 8). */
#define M_SSE_ST(i) p[i] = v.b[i];
static inline void M_mm_storel_epi64(uint8_t *p, M_m128i v)
{
    M_REP8(M_SSE_ST)
}

/* MOVDQU m128, xmm: writes p[0, 16). */
static inline void M_mm_storeu_si128(uint8_t *p, M_m128i v)
{
    M_REP16(M_SSE_ST)
}

/* PUNPCKLQDQ: low quadword of a, then low quadword of b. */
#define M_SSE_UNPACKLO64(i) r.b[i] = a.b[i]; r.b[8 + i] = b.b[i];
static inline M_m128i M_mm_unpacklo_epi64(M_m128i a, M_m128i b)
{
    M_m128i r;
    M_REP8(M_SSE_UNPACKLO64)
    return r;
}

/* PSHUFB: a control byte with bit 7 set selects 0, otherwise a[c & 15]. */
#define M_SSE_PSHUFB(i) r.b[i] = (b.b[i] & 0x80) ? 0 : a.b[b.b[i] & 15];
static inline M_m128i M_mm_shuffle_epi8(M_m128i a, M_m128i b)
{
    M_m128i r;
    M_REP16(M_SSE_PSHUFB)
    return r;
}

/* 32-bit lane i of a, little-endian, and its inverse. */
#define M_SSE_U32(a, i) ((uint32_t)(a).b[4 * (i)] | (uint32_t)(a).b[4 * (i) + 1] << 8 | \
                         (uint32_t)(a).b[4 * (i) + 2] << 16 | (uint32_t)(a).b[4 * (i) + 3] << 24)
#define M_SSE_PUT32(r, i, x)                                         \
    { uint32_t x_ = (x); (r).b[4 * (i)] = (uint8_t)x_;                  \
      (r).b[4 * (i) + 1] = (uint8_t)(x_ >> 8);                       \
      (r).b[4 * (i) + 2] = (uint8_t)(x_ >> 16);                      \
      (r).b[4 * (i) + 3] = (uint8_t)(x_ >> 24); }
#define M_REP4(X) X(0) X(1) X(2) X(3)

/* MOVD xmm, r32 broadcast (PSHUFD of it). */
#define M_SSE_SET1_32(i) M_SSE_PUT32(r, i, (uint32_t)x)
static inline M_m128i M_mm_set1_epi32(int x)
{
    M_m128i r;
    M_REP4(M_SSE_SET1_32)
    return r;
}

/* PMINUD. */
#define M_SSE_MINU32(i) M_SSE_PUT32(r, i, M_SSE_U32(a, i) < M_SSE_U32(b, i) ? M_SSE_U32(a, i) : M_SSE_U32(b, i))
static inline M_m128i M_mm_min_epu32(M_m128i a, M_m128i b)
{
    M_m128i r;
    M_REP4(M_SSE_MINU32)
    return r;
}

/* POR. */
#define M_SSE_OR(i) r.b[i] = a.b[i] | b.b[i];
static inline M_m128i M_mm_or_si128(M_m128i a, M_m128i b)
{
    M_m128i r;
    M_REP16(M_SSE_OR)
    return r;
}

/* PSLLD xmm, imm8: a count above 31 gives 0. */
#define M_SSE_SLLI32(i) M_SSE_PUT32(r, i, n > 31 ? 0 : M_SSE_U32(a, i) << n)
static inline M_m128i M_mm_slli_epi32(M_m128i a, int n)
{
    M_m128i r;
    M_REP4(M_SSE_SLLI32)
    return r;
}

/* PSHUFD xmm, imm8: lane i takes lane (imm >> 2i) & 3. */
#define M_SSE_PSHUFD(i) M_SSE_PUT32(r, i, M_SSE_U32(a, (imm >> (2 * (i))) & 3))
static inline M_m128i M_mm_shuffle_epi32(M_m128i a, int imm)
{
    M_m128i r;
    M_REP4(M_SSE_PSHUFD)
    return r;
}

/* MOVD r32, xmm: lane 0. */
static inline int M_mm_cvtsi128_si32(M_m128i a)
{
    return (int)M_SSE_U32(a, 0);
}

/* Row tier probe addresses and bucket shifts: exact models. */
/* PSUBD. */
#define M_SSE_SUB32(i) M_SSE_PUT32(r, i, M_SSE_U32(a, i) - M_SSE_U32(b, i))
static inline M_m128i M_mm_sub_epi32(M_m128i a, M_m128i b)
{
    M_m128i r;
    M_REP4(M_SSE_SUB32)
    return r;
}

/* PAND. */
#define M_SSE_AND(i) r.b[i] = a.b[i] & b.b[i];
static inline M_m128i M_mm_and_si128(M_m128i a, M_m128i b)
{
    M_m128i r;
    M_REP16(M_SSE_AND)
    return r;
}

/* PCMPEQD. */
#define M_SSE_CMPEQ32(i) M_SSE_PUT32(r, i, M_SSE_U32(a, i) == M_SSE_U32(b, i) ? 0xffffffffu : 0)
static inline M_m128i M_mm_cmpeq_epi32(M_m128i a, M_m128i b)
{
    M_m128i r;
    M_REP4(M_SSE_CMPEQ32)
    return r;
}

/* PBLENDVB: byte i of b where bit 7 of m's byte i is set, of a elsewhere. */
#define M_SSE_BLENDV(i) r.b[i] = (m.b[i] & 0x80) ? b.b[i] : a.b[i];
static inline M_m128i M_mm_blendv_epi8(M_m128i a, M_m128i b, M_m128i m)
{
    M_m128i r;
    M_REP16(M_SSE_BLENDV)
    return r;
}

/* PEXTRD r32, xmm, imm8: lane imm & 3. */
static inline int M_mm_extract_epi32(M_m128i a, int imm)
{
    return (int)M_SSE_U32(a, imm & 3);
}

/* MOVD xmm, r32: lane 0, the rest zero. */
static inline M_m128i M_mm_cvtsi32_si128(int x)
{
    M_m128i r;
    M_REP16(M_SSE_ZERO16)
    M_SSE_PUT32(r, 0, (uint32_t)x)
    return r;
}

/* PSRLD xmm, xmm: the count is the low quadword; above 31 gives 0. */
#define M_SSE_SRL32(i) M_SSE_PUT32(r, i, n > 31 ? 0 : M_SSE_U32(a, i) >> n)
static inline M_m128i M_mm_srl_epi32(M_m128i a, M_m128i c)
{
    M_m128i r;
    uint64_t n = (uint64_t)M_SSE_U32(c, 0) | (uint64_t)M_SSE_U32(c, 1) << 32;
    M_REP4(M_SSE_SRL32)
    return r;
}

/* VMOVDQU ymm, m256: reads p[0, 32). */
typedef struct { uint8_t b[32]; } M_m256i;
#define M_SSE_LD32B(i) r.b[i] = p[i]; r.b[16 + i] = p[16 + i];
static inline M_m256i M_mm256_loadu_si256(const uint8_t *p)
{
    M_m256i r;
    M_REP16(M_SSE_LD32B)
    return r;
}

/* PMOVMSKB r32, xmm: bit i is the top bit of byte i; bits 16..31 are zero. */
#define M_SSE_MOVMSK(i) r |= (int)(a.b[i] >> 7) << (i);
static inline int M_mm_movemask_epi8(M_m128i a)
{
    int r = 0;
    M_REP16(M_SSE_MOVMSK)
    return r;
}

/*
 * Value havoc: these return an arbitrary vector or mask. The fast scorer's
 * and the row probes' cost lanes go through them; the proofs that reach them hold for any
 * value, so they need no hardware check.
 */
M_m128i nondet_M_m128i(void);
static inline M_m128i M_mm_set1_epi64x(long long x) { (void)x; return nondet_M_m128i(); }
static inline M_m128i M_mm_set1_epi8(char x) { (void)x; return nondet_M_m128i(); }
static inline M_m128i M_mm_setzero_si128(void) { return nondet_M_m128i(); }
static inline M_m128i M_mm_cmpeq_epi8(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_sad_epu8(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_cmpgt_epi32(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_slli_epi64(M_m128i a, int n) { (void)a; (void)n; return nondet_M_m128i(); }

static inline M_m128i M_mm_cvtepu16_epi32(M_m128i a) { (void)a; return nondet_M_m128i(); }
static inline M_m128i M_mm_cvtsi64_si128(long long a) { (void)a; return nondet_M_m128i(); }
static inline M_m128i M_mm_mullo_epi32(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_add_epi32(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_xor_si128(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_andnot_si128(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_unpacklo_epi8(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_unpacklo_epi32(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_unpackhi_epi32(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_unpackhi_epi64(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_add_epi8(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_packus_epi16(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_maddubs_epi16(M_m128i a, M_m128i b) { (void)a; (void)b; return nondet_M_m128i(); }
static inline M_m128i M_mm_srli_epi32(M_m128i a, int n) { (void)a; (void)n; return nondet_M_m128i(); }
static inline M_m128i M_mm_srli_epi16(M_m128i a, int n) { (void)a; (void)n; return nondet_M_m128i(); }
static inline M_m128i M_mm_setr_epi8(char a0, char a1, char a2, char a3, char a4, char a5, char a6, char a7,
    char a8, char a9, char a10, char a11, char a12, char a13, char a14, char a15)
{ (void)a0; (void)a1; (void)a2; (void)a3; (void)a4; (void)a5; (void)a6; (void)a7;
  (void)a8; (void)a9; (void)a10; (void)a11; (void)a12; (void)a13; (void)a14; (void)a15; return nondet_M_m128i(); }
M_m256i nondet_M_m256i(void);
static inline M_m256i M_mm256_broadcastsi128_si256(M_m128i a) { (void)a; return nondet_M_m256i(); }
static inline M_m256i M_mm256_castsi128_si256(M_m128i a) { (void)a; return nondet_M_m256i(); }
static inline M_m256i M_mm256_inserti128_si256(M_m256i a, M_m128i b, int i) { (void)a; (void)b; (void)i; return nondet_M_m256i(); }
static inline M_m256i M_mm256_cmpeq_epi8(M_m256i a, M_m256i b) { (void)a; (void)b; return nondet_M_m256i(); }
static inline M_m256i M_mm256_add_epi8(M_m256i a, M_m256i b) { (void)a; (void)b; return nondet_M_m256i(); }
static inline M_m256i M_mm256_set1_epi8(char a) { (void)a; return nondet_M_m256i(); }
int nondet_M_int(void);
static inline int M_mm256_movemask_epi8(M_m256i a) { (void)a; return nondet_M_int(); }

#endif
