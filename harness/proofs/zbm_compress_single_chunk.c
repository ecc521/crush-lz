#include "proof.h"
#include "libzbitmap.c"
#include "zbm_state.h"

/*
 * One chunk with the real builders, each replaced by its contract (the
 * bodies are proved by the Frama-C/WP targets). The state is set up the way
 * zbm_compress_generic and zbm_compress_chunk_generic set it up: any params
 * zbm_validate_params accepts, zbm_state_begin over a scratch of
 * crushlzbitmap_scratch_size bytes, and a source position at a chunk
 * boundary or at the end. Every other scratch byte is left unconstrained,
 * which covers whatever earlier chunks left behind.
 *
 * With all four builders called the formula needs more than 14 GiB, so
 * run.sh builds this file once per strategy: PROOF_STRATEGY fixes
 * params.strategy and PROOF_BUILDER names the builder it selects (all four
 * are replaced by their contracts, only that one is called). The four
 * targets together cover every strategy zbm_validate_params accepts. The
 * strategy to builder mapping of zbm_builder_for is checked against
 * ZBM_BUILDER_OK at the call in zbm_compress_generic (the encode_chunk and
 * encode_buffer targets), so it is not repeated here.
 */
#ifdef PROOF_STRATEGY
#define BUILDER_FOR(params) (PROOF_BUILDER)
#else
#define BUILDER_FOR(params) zbm_builder_for(params)
#endif

void harness(void)
{
    crushlzbitmap_params params = nondet_params();
    __CPROVER_assume(zbm_validate_params(&params) == 0);
#ifdef PROOF_STRATEGY
    __CPROVER_assume(params.strategy == PROOF_STRATEGY);
#endif

    size_t need = crushlzbitmap_scratch_size(&params);
    void *scratch = malloc(need);
    __CPROVER_assume(scratch != NULL);
    struct zbm_compress_state *state = zbm_state_begin(scratch, &params);

    size_t sn, dn;
    uint8_t *src = zbm_any_buffer(&sn);
    uint8_t *dst = zbm_any_buffer(&dn);
    __CPROVER_assume(!__CPROVER_same_object(src, dst));
    __CPROVER_assume(!__CPROVER_same_object(state, src) && !__CPROVER_same_object(state, dst));

    size_t src_size = nondet_size();
    __CPROVER_assume(src_size <= sn && src_size <= CRUSHLZBITMAP_MAX_SRC_SIZE);
    size_t preread = nondet_size();
    __CPROVER_assume(preread <= src_size &&
                     (preread % CRUSHLZBITMAP_CHUNK_SIZE == 0 || preread == src_size));
    size_t prewritten = nondet_size();
    __CPROVER_assume(prewritten <= dn);

    state->params = params;
    state->src = src + preread;
    state->src_left = src_size - preread;
    state->dest = dst + prewritten;
    state->dest_left = dn - prewritten;
    state->preread = preread;
    state->prewritten = prewritten;
    state->buf_base = src;
    state->buf_len = src_size;

    uint8_t *entry_dest = state->dest;
    const uint8_t *entry_src = state->src;
    size_t entry_dest_left = state->dest_left;
    uint32_t expected_decmp_len = MIN(state->src_left, (size_t)CRUSHLZBITMAP_CHUNK_SIZE);
    uint32_t max_chunk_sz = expected_decmp_len + sizeof(struct zbm_chunk_hdr);

    int rc = zbm_compress_single_chunk(state, BUILDER_FOR(&params));

    if (rc == 0) {
        __CPROVER_assert(state->decmp_len == expected_decmp_len, "decmp_len matches expectation");
        __CPROVER_assert(state->read == expected_decmp_len, "read matches decmp_len");
        __CPROVER_assert(state->written >= sizeof(struct zbm_chunk_hdr), "written at least header size");
        __CPROVER_assert(state->written <= max_chunk_sz, "written does not exceed max_chunk_sz");
        __CPROVER_assert(state->dest == entry_dest + state->written, "dest pointer advanced by written");
        __CPROVER_assert(state->src == entry_src + state->read, "src pointer advanced by read");

        struct zbm_chunk_hdr *hdr = (struct zbm_chunk_hdr *)entry_dest;
        __CPROVER_assert(zbm_u24_to_u32(hdr->len) == state->written, "header len matches written");
        __CPROVER_assert(zbm_u24_to_u32(hdr->decmp_len) == state->decmp_len, "header decmp_len matches decmp_len");
    } else if (rc == ZBM_RANGE) {
        __CPROVER_assert(max_chunk_sz > entry_dest_left, "RANGE returned only when destination is too small");
    } else {
        __CPROVER_assert(rc == ZBM_INVAL && params.strategy == CRUSHLZBITMAP_STRATEGY_BEAM,
                         "only the beam builder's consistency check fails");
    }
    __CPROVER_assert(state->dp_recording == 0, "no chunk leaves the seeding pass on");

    _Bool raw = rc == 0 && state->written == max_chunk_sz;
#if !defined(PROOF_STRATEGY) || PROOF_STRATEGY == 3
    PROOF_REACHABLE(rc == 0 && !raw && params.strategy == CRUSHLZBITMAP_STRATEGY_ROW, "row chunk compressed");
#endif
#if !defined(PROOF_STRATEGY) || PROOF_STRATEGY == 5
    PROOF_REACHABLE(rc == 0 && !raw && params.strategy == CRUSHLZBITMAP_STRATEGY_FAST, "fast chunk compressed");
#endif
#if !defined(PROOF_STRATEGY) || PROOF_STRATEGY == 2
    PROOF_REACHABLE(rc == 0 && !raw && params.strategy == CRUSHLZBITMAP_STRATEGY_DP, "dp chunk compressed");
#endif
#if !defined(PROOF_STRATEGY) || PROOF_STRATEGY == 4
    PROOF_REACHABLE(rc == 0 && !raw && params.strategy == CRUSHLZBITMAP_STRATEGY_BEAM, "beam chunk compressed");
#endif
    PROOF_REACHABLE(raw && expected_decmp_len > 0, "chunk stored raw");
    PROOF_REACHABLE(rc == 0 && expected_decmp_len == 0 && preread > 0, "terminator after earlier chunks");
    PROOF_REACHABLE(rc == 0 && expected_decmp_len == CRUSHLZBITMAP_CHUNK_SIZE && preread > 0, "full chunk past the first");
    PROOF_REACHABLE(rc == ZBM_RANGE, "destination too small returns RANGE");
}
