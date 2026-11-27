/*
 * The literal table builder meets the contract the frame proof replaces it
 * by (lzfse_frame_interface.h), on the shipping body: the queried row at the
 * ghost index stays valid on success.
 */
#include "proof.h"
#include "lzfse_internal.h"
#include "lzfse_frame_interface.h"
#include "lzfse_fse.c"

void harness(void)
{
    LZFSE_PROOF_PICK_TABLE_QUERIES();
    uint16_t freq[LZFSE_ENCODE_LITERAL_SYMBOLS];
    int32_t t[LZFSE_ENCODE_LITERAL_STATES + FSE_DECODER_TABLE_SLACK];
    int res = fse_init_decoder_table(LZFSE_ENCODE_LITERAL_STATES, LZFSE_ENCODE_LITERAL_SYMBOLS,
                                     freq, t);
    PROOF_REACHABLE(res == 0 && lzfse_proof_q_lit == LZFSE_ENCODE_LITERAL_STATES - 1,
                    "last literal row after success");
    PROOF_REACHABLE(res == -1, "oversized frequency sum rejected");
}
