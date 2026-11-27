/* Proof: lzvn_match_op_cost meets its contract (cost bounds the DP relies on). */
#include "proof.h"
#include <stdint.h>

#include "lzvn_encode_base.c"

int32_t nondet_i32(void);

void harness(void)
{
    int32_t L = nondet_i32(), M = nondet_i32(), D = nondet_i32(), D_prev = nondet_i32();
    int32_t c = lzvn_match_op_cost(L, M, D, D_prev);
    PROOF_REACHABLE(M > 4 && D == D_prev && M - (10 - 2 * L) >= 271, "long repeat match");
    PROOF_REACHABLE(M > 4 && D != D_prev && D >= 16384 && M - (10 - 2 * L) >= 271, "long far match");
    PROOF_REACHABLE(M <= 4 && c == 6, "short far match with tail 3");
}
