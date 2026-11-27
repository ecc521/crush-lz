/*
 * Relate the row predicates in the frame contracts to table storage and to
 * the row predicates the step contracts use.
 *
 * 1. Zeroed tables satisfy LZFSE_PROOF_TABLES_OK for every query.
 * 2. Each frame row predicate implies the step contract's row predicate.
 * 3. LZFSE_PROOF_TABLES_OK reads the queried row of the real storage: on
 *    arbitrary table contents it equals the row predicates at the queried
 *    indices, and one invalid row falsifies it when queried.
 */
#include "proof.h"
#include "lzfse_internal.h"

size_t nondet_size(void);

void harness(void)
{
  LZFSE_PROOF_PICK_TABLE_QUERIES();

  // 1. Zeroed storage.
  lzfse_compressed_block_decoder_state *zero = malloc(sizeof(*zero));
  __CPROVER_assume(zero != NULL);
  memset(zero, 0, sizeof(*zero));
  __CPROVER_assert(LZFSE_PROOF_TABLES_OK(zero), "zeroed tables are valid at every query");

  // 2. Frame row predicates imply the step predicates.
  int32_t lit_entry;
  fse_value_decoder_entry l_entry, m_entry, d_entry;
  if (LZFSE_PROOF_LITERAL_ROW_OK(lit_entry))
    __CPROVER_assert(LZFSE_LITERAL_ROW_OK(lit_entry), "literal row satisfies step contract");
  if (LZFSE_PROOF_VALUE_ROW_OK(l_entry, 64, 6, 315))
    __CPROVER_assert(LZFSE_VALUE_ROW_OK(l_entry, 64, 315), "L row satisfies step contract");
  if (LZFSE_PROOF_VALUE_ROW_OK(m_entry, 64, 6, 2359))
    __CPROVER_assert(LZFSE_VALUE_ROW_OK(m_entry, 64, 2359), "M row satisfies step contract");
  if (LZFSE_PROOF_VALUE_ROW_OK(d_entry, 256, 8, 262139))
    __CPROVER_assert(LZFSE_VALUE_ROW_OK(d_entry, 256, 262139), "D row satisfies step contract");

  // 3. Arbitrary storage.
  lzfse_compressed_block_decoder_state *bs = malloc(sizeof(*bs));
  __CPROVER_assume(bs != NULL);
  const _Bool in_range = lzfse_proof_q_lit < LZFSE_ENCODE_LITERAL_STATES &&
                         lzfse_proof_q_l < LZFSE_ENCODE_L_STATES &&
                         lzfse_proof_q_m < LZFSE_ENCODE_M_STATES &&
                         lzfse_proof_q_d < LZFSE_ENCODE_D_STATES;
  const _Bool ok = LZFSE_PROOF_TABLES_OK(bs);
  if (in_range)
    __CPROVER_assert(ok ==
                         (LZFSE_PROOF_LITERAL_ROW_OK(bs->literal_decoder[lzfse_proof_q_lit]) &&
                          LZFSE_PROOF_VALUE_ROW_OK(
                              bs->lmd_decoder[LZFSE_L_DECODER_OFFSET + lzfse_proof_q_l], 64, 6, 315) &&
                          LZFSE_PROOF_VALUE_ROW_OK(
                              bs->lmd_decoder[LZFSE_M_DECODER_OFFSET + lzfse_proof_q_m], 64, 6, 2359) &&
                          LZFSE_PROOF_VALUE_ROW_OK(
                              bs->lmd_decoder[LZFSE_D_DECODER_OFFSET + lzfse_proof_q_d], 256, 8, 262139)),
                     "table predicate is the queried rows of storage");

  PROOF_REACHABLE(in_range && ok && bs->literal_decoder[lzfse_proof_q_lit] != 0,
                  "nonzero valid literal row");
  PROOF_REACHABLE(in_range && !ok &&
                      !LZFSE_PROOF_LITERAL_ROW_OK(bs->literal_decoder[lzfse_proof_q_lit]),
                  "invalid literal row rejected");
  PROOF_REACHABLE(in_range && !ok &&
                      !LZFSE_PROOF_VALUE_ROW_OK(
                          bs->lmd_decoder[LZFSE_D_DECODER_OFFSET + lzfse_proof_q_d], 256, 8, 262139),
                  "invalid D row rejected");
  PROOF_REACHABLE(in_range && lzfse_proof_q_lit == LZFSE_ENCODE_LITERAL_STATES - 1 &&
                      lzfse_proof_q_d == LZFSE_ENCODE_D_STATES - 1 && ok,
                  "last rows queried");
}
