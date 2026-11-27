/* The encoder's value-to-symbol maps against the WP models
 * l_base_from_value, m_base_from_value and lzfse_d_symbol in
 * frama/lzfse_encode_matches.py and frama/lzfse_table_search.py: same
 * requires, ensures and an empty frame. PROOF_MAP selects L (0), M (1) or
 * D (2). */
#include "proof.h"
#include "lzfse_internal.h"
#include "lzfse_encode_tables.h"
#if PROOF_MAP == 0
static uint8_t proof_l_symbol(int32_t value)
__CPROVER_requires(0 <= value && value <= 315)
__CPROVER_assigns()
__CPROVER_ensures(__CPROVER_return_value < 20)
{
    return l_base_from_value(value);
}
#define MAP proof_l_symbol
#define LIMIT 315
#elif PROOF_MAP == 1
static uint8_t proof_m_symbol(int32_t value)
__CPROVER_requires(0 <= value && value <= 2359)
__CPROVER_assigns()
__CPROVER_ensures(__CPROVER_return_value < 20)
{
    return m_base_from_value(value);
}
#define MAP proof_m_symbol
#define LIMIT 2359
#else
static uint32_t proof_d_symbol(uint32_t d)
__CPROVER_requires(d <= 262139)
__CPROVER_assigns()
__CPROVER_ensures(__CPROVER_return_value < 64)
{
    return lzfse_d_symbol(d);
}
#define MAP proof_d_symbol
#define LIMIT 262139
#endif
_Static_assert(LZFSE_ENCODE_MAX_L_VALUE == 315 && LZFSE_ENCODE_MAX_M_VALUE == 2359 &&
               LZFSE_ENCODE_MAX_D_VALUE == 262139, "model limits are the encoder's");
uint32_t nondet_u32(void);
void harness(void)
{
    uint32_t v = nondet_u32();
    uint32_t r = MAP(v);
    PROOF_REACHABLE(v == LIMIT, "largest value");
    PROOF_REACHABLE(v == 0, "zero");
    (void)r;
}
