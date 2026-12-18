#include "proof.h"
#include "libzbitmap.c"
#include "zbm_state.h"

/*
 * What the four chunk builders' contracts say about the carve behind the
 * state (ZBM_NO_CARVE, ZBM_DP_CARVE_OK, ZBM_BEAM_CARVE_OK), checked on the
 * shipping zbm_state_begin for every params value zbm_validate_params
 * accepts, and the typed ranges the Frama-C builder proofs name
 * (frama/zbm_builder_bridge.py states them as ACSL requires and frames)
 * against the byte layout. Each typed range lies inside the carve, past the
 * state, aligned for its element type and disjoint from the others.
 */
#define OFF(p) ((size_t)__CPROVER_POINTER_OFFSET(p))

static void range_ok(const void *first, size_t bytes, size_t align, size_t carve_lo, size_t carve_hi)
{
    __CPROVER_assert(OFF(first) >= carve_lo && OFF(first) <= carve_hi && bytes <= carve_hi - OFF(first),
                     "typed range inside the carve");
    __CPROVER_assert(OFF(first) % align == 0, "typed range aligned for its element");
}

void harness(void)
{
    crushlzbitmap_params params = nondet_params();
    __CPROVER_assume(zbm_validate_params(&params) == 0);

    size_t need = crushlzbitmap_scratch_size(&params);
    void *scratch = malloc(need);
    __CPROVER_assume(scratch != NULL);
    struct zbm_compress_state *state = zbm_state_begin(scratch, &params);
    state->params = params;
    if(params.strategy == CRUSHLZBITMAP_STRATEGY_DP || params.strategy == CRUSHLZBITMAP_STRATEGY_BEAM) {
        /* The row search reads p.row; DP and beam hold their row parameters in
         * p.dp.row and p.beam.row, which the union overlays. */
        const crushlzbitmap_row_params *own = params.strategy == CRUSHLZBITMAP_STRATEGY_DP ?
                                              &params.p.dp.row : &params.p.beam.row;
        __CPROVER_assert(params.p.row.hash_bits == own->hash_bits && params.p.row.depth == own->depth &&
                         params.p.row.dist_cache_size == own->dist_cache_size &&
                         params.p.row.accept_diff == own->accept_diff &&
                         params.p.row.scan_window == own->scan_window && params.p.row.lookahead == own->lookahead,
                         "p.row overlays the dp and beam row parameters");
        __CPROVER_assert(ZBM_ROW_PARAMS_OK(state->params.p.row), "the row search sees valid row parameters");
    }

    __CPROVER_assert(state == scratch, "the state is the scratch");
    size_t lo = OFF(state) + sizeof(*state);

    if(params.strategy == CRUSHLZBITMAP_STRATEGY_ROW || params.strategy == CRUSHLZBITMAP_STRATEGY_FAST) {
        __CPROVER_assert(ZBM_NO_CARVE(state), "row and fast carve nothing");
        __CPROVER_assert(need == sizeof(*state), "row and fast scratch is the state alone");
    } else if(params.strategy == CRUSHLZBITMAP_STRATEGY_DP) {
        __CPROVER_assert(ZBM_DP_CARVE_OK(state), "dp carve geometry and parameters");
        size_t hi = lo + ZBM_DP_CARVE_BYTES(state);
        size_t n = (size_t)state->dp_cand_stride;
        __CPROVER_assert(hi <= OFF(state) + need, "dp carve inside the scratch");
        __CPROVER_assert(65536 * sizeof(state->row_tab2[0]) == ZBM_ROW2_BYTES, "row index 2 element count");
        size_t cand_bytes = sizeof(uint16_t) * (ZBM_MAX_BITMAP_COUNT * n + ZBM_DP_CAND_PAD);
        size_t par_bytes = ZBM_MAX_BITMAP_COUNT * n;
        range_ok(state->row_tab2, ZBM_ROW2_BYTES, 4, lo, hi);
        range_ok(state->dp_cand, cand_bytes, 2, lo, hi);
        range_ok(state->dp_parent, par_bytes, 1, lo, hi);
        __CPROVER_assert(__CPROVER_same_object(state->row_tab2, state) &&
                         __CPROVER_same_object(state->dp_cand, state) &&
                         __CPROVER_same_object(state->dp_parent, state), "one allocation");
        __CPROVER_assert(OFF(state->row_tab2) + ZBM_ROW2_BYTES <= OFF(state->dp_cand) &&
                         OFF(state->dp_cand) + cand_bytes <= OFF(state->dp_parent),
                         "typed ranges pairwise disjoint");
        PROOF_REACHABLE(n == CRUSHLZBITMAP_MAX_DP_CANDS, "dp, widest candidate lists");
        PROOF_REACHABLE(n == 1, "dp, one candidate");
    } else {
        __CPROVER_assert(params.strategy == CRUSHLZBITMAP_STRATEGY_BEAM, "four strategies");
        __CPROVER_assert(ZBM_BEAM_CARVE_OK(state), "beam carve geometry and parameters");
        size_t hi = lo + ZBM_BEAM_CARVE_BYTES(state);
        size_t n = (size_t)state->dp_cand_stride;
        size_t w = (size_t)params.p.beam.beam_width;
        __CPROVER_assert(hi <= OFF(state) + need, "beam carve inside the scratch");
        __CPROVER_assert(65536 * sizeof(state->row_tab2[0]) == ZBM_ROW2_BYTES, "row index 2 element count");
        size_t cand_bytes = sizeof(uint16_t) * ZBM_MAX_BITMAP_COUNT * n;
        size_t trace_bytes = sizeof(struct zbm_beam_trace) * ZBM_MAX_BITMAP_COUNT * w;
        size_t seen_bytes = sizeof(struct zbm_beam_seen) << ZBM_BEAM_SEEN_BITS;
        range_ok(state->row_tab2, ZBM_ROW2_BYTES, 4, lo, hi);
        range_ok(state->dp_cand, cand_bytes, 2, lo, hi);
        range_ok(state->beam_trace, trace_bytes, _Alignof(struct zbm_beam_trace), lo, hi);
        range_ok(state->beam_seen, seen_bytes, _Alignof(struct zbm_beam_seen), lo, hi);
        __CPROVER_assert(__CPROVER_same_object(state->row_tab2, state) &&
                         __CPROVER_same_object(state->dp_cand, state) &&
                         __CPROVER_same_object(state->beam_trace, state) &&
                         __CPROVER_same_object(state->beam_seen, state), "one allocation");
        __CPROVER_assert(OFF(state->row_tab2) + ZBM_ROW2_BYTES <= OFF(state->dp_cand) &&
                         OFF(state->dp_cand) + cand_bytes <= OFF(state->beam_trace) &&
                         OFF(state->beam_trace) + trace_bytes <= OFF(state->beam_seen),
                         "typed ranges pairwise disjoint");
        PROOF_REACHABLE(n == CRUSHLZBITMAP_MAX_DP_CANDS && w == CRUSHLZBITMAP_MAX_BEAM_WIDTH, "beam, widest");
        PROOF_REACHABLE(n == 1 && w == 1, "beam, narrowest");
    }
    PROOF_REACHABLE(params.strategy == CRUSHLZBITMAP_STRATEGY_ROW, "row carve");
    PROOF_REACHABLE(params.strategy == CRUSHLZBITMAP_STRATEGY_FAST, "fast carve");
    PROOF_REACHABLE(params.strategy == CRUSHLZBITMAP_STRATEGY_DP, "dp carve");
    PROOF_REACHABLE(params.strategy == CRUSHLZBITMAP_STRATEGY_BEAM, "beam carve");
}
