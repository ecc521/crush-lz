"""ACSL shared by the LZVN Pareto proofs: slot predicates, the front invariant
and lzvn_pareto_insert's contract (proved by lzvn_pareto_insert.py)."""

TYPES = r'''
typedef struct {
  int32_t cost,run_len,last_dist,via_len,via_dist,src_slot,run_start_pos,run_start_slot;
} lzvn_pareto_slot;
typedef struct {
  int32_t k_cap;
  int32_t *count;
  int32_t *worst_cost;
  lzvn_pareto_slot *slots;
} lzvn_pareto_scratch;
'''

# The front invariant's ghost position and slot, as logic constants: no code
# writes them, and WP's typed model would otherwise assume them apart from
# every array. CBMC harnesses give the matching globals (proof.h) any value.
GHOSTS = r'''
/*@ axiomatic LzvnFrontGhost { logic integer lzvn_proof_front_pos;
    logic integer lzvn_proof_front_slot; } */
'''

PREDICATES = r'''
/*@ predicate slot_is(lzvn_pareto_slot *s, integer cost, integer run_len, integer last_dist,
                      integer via_len, integer via_dist, integer src_slot,
                      integer run_start_pos, integer run_start_slot) =
      s->cost == cost && s->run_len == run_len && s->last_dist == last_dist &&
      s->via_len == via_len && s->via_dist == via_dist && s->src_slot == src_slot &&
      s->run_start_pos == run_start_pos && s->run_start_slot == run_start_slot;
    predicate slot_same{A,B}(lzvn_pareto_slot *s) =
      \at(s->cost,A) == \at(s->cost,B) && \at(s->run_len,A) == \at(s->run_len,B) &&
      \at(s->last_dist,A) == \at(s->last_dist,B) && \at(s->via_len,A) == \at(s->via_len,B) &&
      \at(s->via_dist,A) == \at(s->via_dist,B) && \at(s->src_slot,A) == \at(s->src_slot,B) &&
      \at(s->run_start_pos,A) == \at(s->run_start_pos,B) &&
      \at(s->run_start_slot,A) == \at(s->run_start_slot,B);
*/
'''

INSERT_CONTRACT = r'''
/*@ requires \valid(p);
    requires 1 <= p->k_cap <= 32;
    requires 0 <= pos <= 65536;
    requires \valid(p->count + (0 .. 65536));
    requires \valid(p->worst_cost + (0 .. 65536));
    requires \valid(p->slots + (0 .. (65537 * p->k_cap - 1)));
    requires 0 <= p->count[pos] <= p->k_cap;
    requires \separated(p, p->count + (0 .. 65536), p->worst_cost + (0 .. 65536),
                        p->slots + (0 .. (65537 * p->k_cap - 1)));
    assigns p->count[pos],p->worst_cost[pos],
            p->slots[pos*p->k_cap .. (pos+1)*p->k_cap-1];
    ensures \old(p->count[pos]) <= p->count[pos] <= p->k_cap;
    ensures p->count[pos] == \old(p->count[pos]) ||
            (p->count[pos] == \old(p->count[pos]) + 1 && \result == \old(p->count[pos]));
    ensures lzvn_proof_front_slot < 0 || lzvn_proof_front_slot >= p->count[pos] ||
      lzvn_proof_front_slot == \result ||
      (lzvn_proof_front_slot < \old(p->count[pos]) &&
       p->slots[pos*p->k_cap + lzvn_proof_front_slot].cost == \old(p->slots[pos*p->k_cap + lzvn_proof_front_slot].cost) &&
       p->slots[pos*p->k_cap + lzvn_proof_front_slot].run_len == \old(p->slots[pos*p->k_cap + lzvn_proof_front_slot].run_len) &&
       p->slots[pos*p->k_cap + lzvn_proof_front_slot].last_dist == \old(p->slots[pos*p->k_cap + lzvn_proof_front_slot].last_dist) &&
       p->slots[pos*p->k_cap + lzvn_proof_front_slot].via_len == \old(p->slots[pos*p->k_cap + lzvn_proof_front_slot].via_len) &&
       p->slots[pos*p->k_cap + lzvn_proof_front_slot].via_dist == \old(p->slots[pos*p->k_cap + lzvn_proof_front_slot].via_dist) &&
       p->slots[pos*p->k_cap + lzvn_proof_front_slot].src_slot == \old(p->slots[pos*p->k_cap + lzvn_proof_front_slot].src_slot) &&
       p->slots[pos*p->k_cap + lzvn_proof_front_slot].run_start_pos == \old(p->slots[pos*p->k_cap + lzvn_proof_front_slot].run_start_pos) &&
       p->slots[pos*p->k_cap + lzvn_proof_front_slot].run_start_slot == \old(p->slots[pos*p->k_cap + lzvn_proof_front_slot].run_start_slot));
    ensures -1 <= \result < p->count[pos];
    ensures \result >= 0 ==>
      slot_is(p->slots + pos*p->k_cap + \result, cost, run_len, last_dist, via_len, via_dist,
              src_slot, run_start_pos, run_start_slot);
    ensures \forall integer t; 0 <= t < p->count[pos] && t != \result ==>
      t < \old(p->count[pos]) && slot_same{Pre,Post}(p->slots + pos*p->k_cap + t);
    ensures \forall integer t; 0 <= t < p->count[pos] && t != \result ==>
      \let q = p->slots + pos*p->k_cap + t; q->cost == \old(q->cost);
    ensures \forall integer t; 0 <= t < p->count[pos] && t != \result ==>
      \let q = p->slots + pos*p->k_cap + t; q->run_len == \old(q->run_len);
    ensures \forall integer t; 0 <= t < p->count[pos] && t != \result ==>
      \let q = p->slots + pos*p->k_cap + t; q->last_dist == \old(q->last_dist);
    ensures \forall integer t; 0 <= t < p->count[pos] && t != \result ==>
      \let q = p->slots + pos*p->k_cap + t; q->via_len == \old(q->via_len);
    ensures \forall integer t; 0 <= t < p->count[pos] && t != \result ==>
      \let q = p->slots + pos*p->k_cap + t; q->via_dist == \old(q->via_dist);
    ensures \forall integer t; 0 <= t < p->count[pos] && t != \result ==>
      \let q = p->slots + pos*p->k_cap + t; q->src_slot == \old(q->src_slot);
    ensures \forall integer t; 0 <= t < p->count[pos] && t != \result ==>
      \let q = p->slots + pos*p->k_cap + t; q->run_start_pos == \old(q->run_start_pos);
    ensures \forall integer t; 0 <= t < p->count[pos] && t != \result ==>
      \let q = p->slots + pos*p->k_cap + t; q->run_start_slot == \old(q->run_start_slot);
    ensures \forall integer x; 0 <= x <= 65536 && x != pos ==> p->count[x] == \old(p->count[x]);
    ensures \forall integer x; 0 <= x <= 65536 ==> \old(p->count[x]) <= p->count[x];
    ensures lzvn_proof_front_pos == pos || lzvn_proof_front_pos < 0 ||
      lzvn_proof_front_pos > 65536 || lzvn_proof_front_slot < 0 ||
      lzvn_proof_front_slot >= p->k_cap ||
      slot_same{Pre,Post}(p->slots + lzvn_proof_front_pos*p->k_cap + lzvn_proof_front_slot);
    ensures \forall integer x; 0 <= x <= 65536 && x != pos ==> p->worst_cost[x] == \old(p->worst_cost[x]);
    ensures \forall integer a; 0 <= a < 65537 * p->k_cap &&
      (a < pos*p->k_cap || pos*p->k_cap + p->k_cap <= a) ==>
      \let q = p->slots + a; q->cost == \old(q->cost);
    ensures \forall integer a; 0 <= a < 65537 * p->k_cap &&
      (a < pos*p->k_cap || pos*p->k_cap + p->k_cap <= a) ==>
      \let q = p->slots + a; q->run_len == \old(q->run_len);
    ensures \forall integer a; 0 <= a < 65537 * p->k_cap &&
      (a < pos*p->k_cap || pos*p->k_cap + p->k_cap <= a) ==>
      \let q = p->slots + a; q->last_dist == \old(q->last_dist);
    ensures \forall integer a; 0 <= a < 65537 * p->k_cap &&
      (a < pos*p->k_cap || pos*p->k_cap + p->k_cap <= a) ==>
      \let q = p->slots + a; q->via_len == \old(q->via_len);
    ensures \forall integer a; 0 <= a < 65537 * p->k_cap &&
      (a < pos*p->k_cap || pos*p->k_cap + p->k_cap <= a) ==>
      \let q = p->slots + a; q->via_dist == \old(q->via_dist);
    ensures \forall integer a; 0 <= a < 65537 * p->k_cap &&
      (a < pos*p->k_cap || pos*p->k_cap + p->k_cap <= a) ==>
      \let q = p->slots + a; q->src_slot == \old(q->src_slot);
    ensures \forall integer a; 0 <= a < 65537 * p->k_cap &&
      (a < pos*p->k_cap || pos*p->k_cap + p->k_cap <= a) ==>
      \let q = p->slots + a; q->run_start_pos == \old(q->run_start_pos);
    ensures \forall integer a; 0 <= a < 65537 * p->k_cap &&
      (a < pos*p->k_cap || pos*p->k_cap + p->k_cap <= a) ==>
      \let q = p->slots + a; q->run_start_slot == \old(q->run_start_slot);
*/'''

# The front invariant over positions [st, en]. g_start carries the DP's
# start_pos into callees that do not take it as a parameter.
FRONT = r'''
/*@ ghost int32_t g_start; */
/*@ predicate slot_ok{L}(lzvn_pareto_scratch *p, integer st, integer pos, lzvn_pareto_slot *s) =
      0 <= s->run_len && s->run_start_pos == pos - s->run_len && st <= s->run_start_pos &&
      0 <= s->run_start_slot < p->count[s->run_start_pos] &&
      0 <= s->cost <= 8 * (pos - st) &&
      (s->via_len > 0 ==> (s->run_len == 0 && st <= pos - s->via_len &&
                           0 <= s->src_slot < p->count[pos - s->via_len]));
    predicate front_ok{L}(lzvn_pareto_scratch *p, integer st, integer en) =
      (\forall integer x; st <= x <= en ==> 0 <= p->count[x] <= p->k_cap) &&
      (\forall integer x, integer t; st <= x <= en && 0 <= t < p->count[x] ==>
         slot_ok(p, st, x, p->slots + x*p->k_cap + t));
*/
'''

# Row arithmetic for a symbolic k_cap: provers handle these products only in
# isolation, so the proofs cite them as lemmas.
ROW_LEMMAS = r'''
/*@ lemma row_below:
      \forall integer x, integer j, integer k, integer t;
        0 <= x && x + 1 <= j && 1 <= k && 0 <= t < k ==> x*k + t < j*k;
    lemma row_above:
      \forall integer x, integer j, integer k, integer t;
        0 <= j && j + 1 <= x && 1 <= k && 0 <= t ==> (j+1)*k <= x*k + t;
    lemma row_in_table:
      \forall integer x, integer k, integer t; 0 <= x <= 65536 && 1 <= k && 0 <= t < k ==>
        0 <= x*k + t < 65537*k;
*/
'''

# Row arithmetic at the ghost slot as a lemma function: a ghost call adds its
# ensures at one program point, where a global lemma would reach every goal.
ROW_APART = r'''
/*@ ghost
  /@ requires 0 <= pos <= 65536 && 1 <= k <= 32;
     assigns \nothing;
     ensures lzvn_proof_front_pos == pos || lzvn_proof_front_pos < 0 ||
       lzvn_proof_front_pos > 65536 || lzvn_proof_front_slot < 0 || lzvn_proof_front_slot >= k ||
       lzvn_proof_front_pos*k + lzvn_proof_front_slot < pos*k ||
       pos*k + k <= lzvn_proof_front_pos*k + lzvn_proof_front_slot;
     ensures lzvn_proof_front_pos < 0 || lzvn_proof_front_pos > 65536 ||
       lzvn_proof_front_slot < 0 || lzvn_proof_front_slot >= k ||
       0 <= lzvn_proof_front_pos*k + lzvn_proof_front_slot < 65537*k;
  @/
  void lzvn_proof_row_apart(int pos, int k) {
    /@ assert lzvn_proof_front_pos < pos ==> lzvn_proof_front_pos*k <= (pos-1)*k; @/
    /@ assert lzvn_proof_front_pos > pos ==> (pos+1)*k <= lzvn_proof_front_pos*k; @/
  }
*/
'''

# A slot that keeps its fields stays valid while counts only grow.
FRONT_STEP = r'''
/*@ lemma slot_ok_step{A,B}:
      \forall lzvn_pareto_scratch *p, integer st, integer x, lzvn_pareto_slot *s;
        slot_ok{A}(p, st, x, s) && slot_same{A,B}(s) &&
        \at(p->count, A) == \at(p->count, B) &&
        (\forall integer y; st <= y <= x ==> \at(p->count[y], A) <= \at(p->count[y], B)) ==>
        slot_ok{B}(p, st, x, s);
*/
'''

# Contracts of the DP's helpers. frama/lzvn_dp_helpers.py proves
# lzvn_literal_prefix_cost, lzvn_rep_extend and the literal step lemma; the
# CBMC target lzvn_dp_helpers checks nmatch4 and load2.
LIT_COST = r'''
/*@ logic integer lit_cost(integer L) =
      L < 271 ? (L <= 3 ? 0 : (L <= 15 ? 1 + L : 2 + L))
              : 273*(L/271) + (L%271 > 15 ? 2 + L%271 : (L%271 > 3 ? 1 + L%271 : 0));
    logic integer lit_tail(integer L) = L < 271 ? (L <= 3 ? L : 0) : (L%271 > 3 ? 0 : L%271);
*/
'''
LIT_COST_CONTRACT = r'''
/*@ requires 0 <= L <= 65537;
    requires \valid(tail_out);
    assigns *tail_out;
    ensures \result == lit_cost(L) && *tail_out == lit_tail(L);
    ensures 0 <= *tail_out <= 3 && 0 <= \result <= 2*L + 2;
*/'''
LIT_STEP = r'''
/*@ ghost
  /@ requires 0 <= L <= 65536;
     assigns \nothing;
     ensures 0 <= lit_cost(L+1) - lit_cost(L) <= 5;
  @/
  void lzvn_proof_lit_step(int L) { }
*/
'''
REP_CACHE_OK = r'''
/*@ predicate rep_cache_ok(lzvn_rep_cache *c, integer e) =
      \forall integer s; 0 <= s < 16 ==> c->dist[s] == 0 || c->end[s] <= e;
*/
'''
REP_EXTEND_CONTRACT = r'''
/*@ requires \valid(c);
    requires 0 <= i <= 65536 && 1 <= dist <= i;
    requires 4 < max_len && i + max_len <= 65536;
    requires \valid_read(src + (i - dist .. i + max_len + 6));
    requires rep_cache_ok(c, i + max_len);
    assigns c->dist[0 .. 15], c->capped[0 .. 15], c->end[0 .. 15];
    ensures \result <= max_len;
    ensures rep_cache_ok(c, i + max_len);
*/'''


def callee_declarations():
    """nmatch4 and load2 under the contracts their CBMC wrapper targets
    (lzvn_nmatch4, lzvn_load2) prove; callers #define the names over."""
    import cbmc_acsl
    nmatch4 = cbmc_acsl.wrapper_contract('lzvn_nmatch4.c', 'proof_nmatch4', 'nmatch4')
    load2 = cbmc_acsl.wrapper_contract('lzvn_words.c', 'proof_load2', 'load2',
                                       {'proof_load_word': 'proof_load2', 'load_word': 'load2',
                                        'word_type': 'uint16_t', 'WORD_BYTES': '2'})
    return ('#define nmatch4 proof_nmatch4\n#define load2 proof_load2\n' +
            cbmc_acsl.declaration('lzvn_offset proof_nmatch4(const unsigned char *src, '
                                  'lzvn_offset i, lzvn_offset j)', nmatch4) +
            cbmc_acsl.declaration('uint16_t proof_load2(const unsigned char *source)', load2))
