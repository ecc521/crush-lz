#!/usr/bin/env python3
"""Shipping zopt_backtrack split into zopt_bt_walk (backtrack over the DP rows,
recording edges in rev_*), zopt_bt_emit (replay into tup_*) and the zopt_backtrack
shell, each proved against its own contract so each context holds only the
arrays it touches. The walk's row scans are the helpers zopt_bt_row, zopt_bt_best
and zopt_bt_prev (proved here, called through their contracts); ghost lemma
functions zopt_proof_row / zopt_proof_prev instantiate the row facts for the
walk. zopt_bt_walk is NOT closed (see COVERAGE.md)."""
from pathlib import Path
import argparse
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import lzfse_zopt_dp_common as C

UNR = C.UNR
WALK_ARRAYS = ['dp_cost0', 'dp_via_len', 'dp_via_dist', 'dp_nslot', 'dp_slot', 'rev_len', 'rev_dist', 'rev_lit_run']
EMIT_ARRAYS = ['rev_len', 'rev_dist', 'rev_lit_run', 'tup_L', 'tup_M', 'tup_D']
BT_ARRAYS = WALK_ARRAYS + ['tup_L', 'tup_M', 'tup_D']
# rev_* is written, the dp_* arrays are read: each read array is stated
# separated from the three written ones (a six-way \separated of all of them
# makes the provers give up on the row asserts).
REV = ('rev_len', 'rev_dist', 'rev_lit_run')
WALK_GROUPS = (('dp_cost0',) + REV, ('dp_via_len',) + REV, ('dp_via_dist',) + REV,
               ('dp_nslot',) + REV, ('dp_slot',) + REV)
EMIT_GROUPS = (REV, ('tup_L', 'tup_M', 'tup_D'))


def walk_layout():
    return C.layout_clauses('z', WALK_ARRAYS, WALK_GROUPS, REV)


def shell_layout():
    # The shell writes z->n_tuples before the walk call, so every array the walk
    # reads is stated separated from z.
    walk = C.layout_clauses('z', WALK_ARRAYS, WALK_GROUPS,
                            REV + ('dp_cost0', 'dp_via_len', 'dp_via_dist', 'dp_slot', 'dp_nslot'))
    return walk + [c for c in emit_layout() if c not in walk]


def emit_layout():
    return C.layout_clauses('z', EMIT_ARRAYS, EMIT_GROUPS, REV + ('tup_L', 'tup_M', 'tup_D'))

WALK_TYPE = '''
typedef struct {
  int32_t nrev;
  int32_t pending_lit;
} zopt_walk;
'''


def rows_body(nslot='dp_nslot', slot='dp_slot', cost0='dp_cost0', nslots='nslots', s='start_pos', e='end_pos'):
    row = (f'\\forall integer p; {s} <= p <= {e} ==> \\forall integer t; 0 <= t < {nslot}[p] ==> ('
           f'1 <= {slot}[p * {nslots} + t].bucket < 20 && '
           f'0 <= {slot}[p * {nslots} + t].run_len <= 315 && '
           f'((p == {s} || {cost0}[p - 1] < {UNR}) || {slot}[p * {nslots} + t].prev_bucket != 0))')
    cost = (f'\\forall integer p; {s} <= p <= {e} ==> \\forall integer t; 0 <= t < {nslot}[p] ==> '
            f'{slot}[p * {nslots} + t].cost < {UNR}')
    return row, cost


# The two nested-quantifier row clauses as one named predicate: a hypothesis
# and a goal that are the same predicate application close by matching, where
# the unfolded goal is skolemized and its quantified twin has to be
# instantiated (which the provers do not do against the other hypotheses).
# Parameterizing by the array pointers + nslots + a proved frame lemma lets
# the predicate survive writes to z->n_tuples (shell) and rev_* (walk).
ROW_PREDS = f"""
/*@ predicate zopt_row_ok(lzfse_dp_slot *row, integer ns) =
      \\forall integer t; 0 <= t < ns ==> 1 <= row[t].bucket < 20 && row[t].cost < {UNR};

    predicate zopt_row_prev_ok(lzfse_dp_slot *row, integer ns, integer live) =
      \\forall integer t; 0 <= t < ns ==> (live != 0 || row[t].prev_bucket != 0);
*/
"""

ROWS_PRED = ROW_PREDS + f"""
/*@ lemma row_end_65537: \\forall integer n, p, t;
      0 < n ==> 0 <= p <= 65536 ==> 0 <= t < n ==>
      0 <= p * n + t < 65537 * n;

    predicate zopt_rows_ok(uint8_t *dp_nslot, lzfse_dp_slot *dp_slot,
                           int32_t *dp_cost0, integer nslots,
                           integer start_pos, integer end_pos) =
      ({rows_body()[0]}) &&
      ({rows_body()[1]});

    lemma zopt_rows_get{{L}}: \\forall uint8_t *dp_nslot, lzfse_dp_slot *dp_slot, int32_t *dp_cost0,
      integer nslots, integer s, integer e, integer p, integer t;
      zopt_rows_ok(dp_nslot, dp_slot, dp_cost0, nslots, s, e) ==>
      s <= p <= e ==> 0 <= t < dp_nslot[p] ==>
      (1 <= dp_slot[p * nslots + t].bucket < 20 &&
       0 <= dp_slot[p * nslots + t].run_len <= 315 &&
       dp_slot[p * nslots + t].cost < {UNR} &&
       ((p == s || dp_cost0[p - 1] < {UNR}) || dp_slot[p * nslots + t].prev_bucket != 0));
*/
/*@ ghost
  /@ requires 0 <= s <= e <= 65536 && 0 < n;
     assigns \\nothing;
     ensures \\forall integer p; s <= p <= e ==> 0 <= p * n && p * n + n <= 65537 * n;
     ensures \\forall integer p, t; s <= p <= e ==> 0 <= t < n ==> 0 <= p * n + t < 65537 * n;
  @/
  void zopt_proof_bounds(lzfse_offset s, lzfse_offset e, int32_t n) {{
    /@ loop invariant s <= p <= e + 1;
       loop invariant \\forall integer q; s <= q < p ==> 0 <= q * n && q * n + n <= 65537 * n;
       loop assigns p;
       loop variant e + 1 - p;
    @/
    for (lzfse_offset p = s; p <= e; ++p) {{ }}
  }}
*/
/*@ ghost
  /@ requires \\valid_read(dp_nslot + (0 .. 65536));
     requires 0 <= s <= e <= 65536 && 1 <= n <= 20;
     requires \\forall integer p; s <= p <= e ==> 0 <= dp_nslot[p] <= n;
     assigns \\nothing;
     ensures \\forall integer p; s <= p <= e ==> 0 <= p * n && p * n + dp_nslot[p] <= 65537 * n;
  @/
  void zopt_proof_slot_bounds(const uint8_t *dp_nslot, lzfse_offset s, lzfse_offset e, int32_t n) {{
    /@ loop invariant s <= p <= e + 1;
       loop invariant \\forall integer q; s <= q < p ==> 0 <= q * n && q * n + dp_nslot[q] <= 65537 * n;
       loop assigns p;
       loop variant e + 1 - p;
    @/
    for (lzfse_offset p = s; p <= e; ++p) {{ }}
  }}
*/
"""


def walk_core():
    """What the walk needs of the rows: the forward pass's row facts without
    the cost bounds, plus that every slot is a reachable state (cost below
    the unreachable marker)."""
    c = C.core_clauses('z', 'start_pos', 'end_pos', costs=False)
    return c[:-1] + ['zopt_rows_ok(z->dp_nslot, z->dp_slot, z->dp_cost0, z->dp_nslots, start_pos, end_pos)']


LEMMAS = f"""
/*@ ghost
  /@ requires \\valid(z);
{C.req(walk_layout(), indent='     ')}
     requires 0 <= start_pos <= end_pos <= 65536;
{C.req(walk_core(), indent='     ')}
     requires {C.reach_clause('z', 'start_pos', 'end_pos')};
     requires start_pos <= p <= end_pos;
     requires row == z->dp_slot + p * z->dp_nslots;
     assigns \\nothing;
     ensures 0 <= z->dp_nslot[p] <= z->dp_nslots;
     ensures zopt_row_ok(row, z->dp_nslot[p]);
     ensures p > start_pos ==> zopt_row_prev_ok(row, z->dp_nslot[p], z->dp_cost0[p - 1] < {UNR} ? 1 : 0);
     ensures z->dp_cost0[p] < {UNR} || z->dp_nslot[p] > 0;
  @/
  void zopt_proof_row(lzfse_zopt_scratch *z, lzfse_offset start_pos, lzfse_offset end_pos, lzfse_offset p,
                      const lzfse_dp_slot *row) {{
    zopt_proof_bounds(start_pos, end_pos, z->dp_nslots);
    int t = 0;
    /@ loop invariant 0 <= t <= z->dp_nslot[p];
       loop invariant zopt_row_ok(row, t);
       loop invariant p > start_pos ==> zopt_row_prev_ok(row, t, z->dp_cost0[p - 1] < {UNR} ? 1 : 0);
       loop assigns t;
       loop variant z->dp_nslot[p] - t;
    @/
    for (; t < z->dp_nslot[p]; ++t) {{
      /@ assert 0 <= p * z->dp_nslots + t < 65537 * z->dp_nslots; @/
      /@ assert row[t].bucket == z->dp_slot[p * z->dp_nslots + t].bucket &&
                row[t].prev_bucket == z->dp_slot[p * z->dp_nslots + t].prev_bucket &&
                row[t].cost == z->dp_slot[p * z->dp_nslots + t].cost; @/
      /@ assert 1 <= row[t].bucket < 20 && row[t].cost < {UNR}; @/
      /@ assert p > start_pos ==> z->dp_cost0[p - 1] >= {UNR} ==> row[t].prev_bucket != 0; @/
    }}
    /@ assert t == z->dp_nslot[p]; @/
  }}
*/
/*@ ghost
  /@ requires zopt_row_prev_ok(row, ns, live);
     requires \\exists integer t; 0 <= t < ns && row[t].prev_bucket == 0;
     assigns \\nothing;
     ensures live != 0;
  @/
  void zopt_proof_prev(const lzfse_dp_slot *row, int ns, int live) {{ }}
*/
"""
LEMMA_NAMES = ['zopt_proof_row', 'zopt_proof_prev']

ROW_CONTRACT = """
/*@ requires 1 <= nslots <= 20;
    requires 0 <= pos <= 65536;
    requires \\valid_read(slot + (0 .. 65537 * nslots - 1));
    assigns \\result \\from slot, nslots, pos;
    ensures \\result == slot + pos * nslots;
    ensures \\valid_read(\\result + (0 .. nslots - 1));
*/
"""
ROW_SIG = 'const lzfse_dp_slot *zopt_bt_row(const lzfse_dp_slot *slot, int32_t nslots, lzfse_offset pos)'

BEST_CONTRACT = f"""
/*@ requires 0 <= ns;
    requires \\valid_read(row + (0 .. ns - 1));
    requires bucket0 == 0;
    requires zopt_row_ok(row, ns);
    requires cost0 < {UNR} || ns > 0;
    assigns \\nothing;
    ensures \\result == 0 ==> cost0 < {UNR};
*/
"""
BEST_SIG = 'int zopt_bt_best(const lzfse_dp_slot *row, int ns, int32_t cost0, int bucket0)'

PREV_CONTRACT = """
/*@ requires 0 <= ns;
    requires \\valid_read(row + (0 .. ns - 1));
    requires cur_b != 0;
    assigns \\nothing;
    ensures \\result == cur_b || (\\exists integer t; 0 <= t < ns && \\result == row[t].prev_bucket);
    ensures \\result == 0 ==> \\exists integer t; 0 <= t < ns && row[t].prev_bucket == 0;
*/
"""
PREV_SIG = 'int zopt_bt_prev(const lzfse_dp_slot *row, int ns, int cur_b)'


def helper_source(source, name, ret='int'):
    a = source.index(f'LZFSE_INLINE {ret}{"" if ret.endswith("*") else " "}{name}(')
    a = source.index('{\n', a)
    return source[a:source.index('\n}\n', a) + 3]


def generate_row(source, mutant=None):
    fn = helper_source(source, 'zopt_bt_row', 'const lzfse_dp_slot *')
    ret = '  return slot + (size_t)pos * (size_t)nslots;'
    assert fn.count(ret) == 1
    hint = ('  /*@ assert 0 <= pos <= 65536 && 1 <= nslots <= 20; */ '
            '/*@ assert 0 <= pos * nslots <= 1310720; */ '
            '/*@ assert pos * nslots + nslots <= (pos + 1) * nslots; */ '
            '/*@ assert (size_t)pos == pos && (size_t)nslots == nslots; */ '
            '/*@ assert (size_t)pos * (size_t)nslots == pos * nslots; */\n')
    fn = fn.replace(ret, hint + ret)
    if mutant == 'row_off_by_one':
        fn = fn.replace('(size_t)pos *', '((size_t)pos + 1) *', 1)
    return C.DEFINES + C.TYPES + ROW_CONTRACT + ROW_SIG + ' ' + fn


def generate_best(source, mutant=None):
    fn = helper_source(source, 'zopt_bt_best')
    unfold = f'  /*@ assert \\forall integer t; 0 <= t < ns ==> 1 <= row[t].bucket < 20 && row[t].bucket != bucket0 && row[t].cost < {UNR}; */\n'
    anchor = '  int32_t best_c = cost0;'
    assert fn.count(anchor) == 1
    fn = fn.replace(anchor, unfold + anchor)
    loop = '  for (int t = 0; t < ns; t++)\n'
    assert fn.count(loop) == 1
    fn = fn.replace(loop, f"""  /*@ loop invariant 0 <= t <= ns;
      loop invariant best_c <= cost0;
      loop invariant best_bb == bucket0 ==> best_c == cost0;
      loop invariant best_bb == bucket0 || 1 <= best_bb < 20;
      loop invariant \\forall integer q; 0 <= q < t ==> best_c <= row[q].cost;
      loop assigns t, best_c, best_bb;
      loop variant ns - t;
  */
""" + loop)
    fn = fn.replace('  return best_bb;', f'  /*@ assert best_bb == bucket0 ==> cost0 < {UNR}; */\n  return best_bb;')
    if mutant == 'row_overrun':
        fn = fn.replace('t < ns; t++', 't <= ns; t++', 1)
    return C.DEFINES + C.TYPES + ROW_PREDS + BEST_CONTRACT + BEST_SIG + ' ' + fn


def generate_prev(source, mutant=None):
    fn = helper_source(source, 'zopt_bt_prev')
    loop = '  for (int t = 0; t < ns; t++)\n'
    assert fn.count(loop) == 1
    fn = fn.replace(loop, """  /*@ loop invariant 0 <= t <= ns;
      loop invariant prev_b == cur_b || (\\exists integer q; 0 <= q < ns && prev_b == row[q].prev_bucket);
      loop assigns t, prev_b;
      loop variant ns - t;
  */
""" + loop)
    if mutant == 'row_overrun':
        fn = fn.replace('t < ns; t++', 't <= ns; t++', 1)
    return C.DEFINES + C.TYPES + PREV_CONTRACT + PREV_SIG + ' ' + fn


def generate_walk(source, mutant=None):
    start = source.index('{\n  int tuple_overflow = 0;\n  zopt_walk w = {0, 0};')
    tail = '\n  return w;\n}\n'
    end = source.index(tail, start) + len(tail)
    fn = source[start:end]

    def sub(old, new):
        nonlocal fn
        assert fn.count(old) == 1, old
        fn = fn.replace(old, new)

    sub('  int tuple_overflow = 0;\n',
        '  int tuple_overflow = 0;\n  /*@ ghost int32_t proof_ns = z->dp_nslots; */\n')
    r0, r1 = rows_body('z->dp_nslot', 'z->dp_slot', 'z->dp_cost0', 'proof_ns', 'start_pos', 'end_pos')
    sub('        int32_t len = z->dp_via_len[pos];\n',
        f'        /*@ assert \\forall integer p, t; start_pos <= p <= end_pos ==> 0 <= t < z->dp_nslot[p] ==> '
        f'1 <= z->dp_slot[p * proof_ns + t].bucket < 20 && '
        f'0 <= z->dp_slot[p * proof_ns + t].run_len <= 315 && '
        f'z->dp_slot[p * proof_ns + t].cost < {UNR} && '
        f'((p == start_pos || z->dp_cost0[p - 1] < {UNR}) || z->dp_slot[p * proof_ns + t].prev_bucket != 0); */\n'
        '        int32_t len = z->dp_via_len[pos];\n')
    sub('        pos -= len;\n',
        '        /*@ assert z->dp_nslots == \\at(z->dp_nslots, LoopCurrent) && '
        'z->dp_nslot == \\at(z->dp_nslot, LoopCurrent) && '
        'z->dp_slot == \\at(z->dp_slot, LoopCurrent) && '
        'z->dp_cost0 == \\at(z->dp_cost0, LoopCurrent); */\n'
        '        /*@ ghost zopt_proof_bounds(start_pos, end_pos, z->dp_nslots); */\n'
        '        /*@ assert \\forall integer p; start_pos <= p <= end_pos ==> '
        'z->dp_nslot[p] == \\at(z->dp_nslot[p], LoopCurrent) && '
        'z->dp_cost0[p] == \\at(z->dp_cost0[p], LoopCurrent) && '
        '0 <= z->dp_nslot[p] <= z->dp_nslots; */\n'
        '        /*@ assert \\forall integer p; start_pos < p <= end_pos ==> '
        'z->dp_cost0[p - 1] == \\at(z->dp_cost0[p - 1], LoopCurrent); */\n'
        '        /*@ ghost zopt_proof_slot_bounds(z->dp_nslot, start_pos, end_pos, proof_ns); */\n'
        '        /*@ assert \\forall integer k; 0 <= k < 65537 * proof_ns ==> '
        'z->dp_slot[k].cost == \\at(z->dp_slot[k].cost, LoopCurrent) && '
        'z->dp_slot[k].bucket == \\at(z->dp_slot[k].bucket, LoopCurrent) && '
        'z->dp_slot[k].run_len == \\at(z->dp_slot[k].run_len, LoopCurrent) && '
        'z->dp_slot[k].prev_bucket == \\at(z->dp_slot[k].prev_bucket, LoopCurrent); */\n'
        '        /*@ assert \\forall integer p, t; start_pos <= p <= end_pos ==> 0 <= t < z->dp_nslot[p] ==> '
        '0 <= p * proof_ns + t < 65537 * proof_ns; */\n'
        '        /*@ assert \\forall integer p, t; start_pos <= p <= end_pos ==> 0 <= t < z->dp_nslot[p] ==> '
        'z->dp_slot[p * proof_ns + t].cost == \\at(z->dp_slot[p * proof_ns + t].cost, LoopCurrent) && '
        'z->dp_slot[p * proof_ns + t].bucket == \\at(z->dp_slot[p * proof_ns + t].bucket, LoopCurrent) && '
        'z->dp_slot[p * proof_ns + t].run_len == \\at(z->dp_slot[p * proof_ns + t].run_len, LoopCurrent) && '
        'z->dp_slot[p * proof_ns + t].prev_bucket == \\at(z->dp_slot[p * proof_ns + t].prev_bucket, LoopCurrent); */\n'
        f'        /*@ assert \\forall integer p, t; start_pos <= p <= end_pos ==> 0 <= t < z->dp_nslot[p] ==> 1 <= z->dp_slot[p * proof_ns + t].bucket < 20 && 0 <= z->dp_slot[p * proof_ns + t].run_len <= 315; */\n'
        f'        /*@ assert \\forall integer p, t; start_pos <= p <= end_pos ==> 0 <= t < z->dp_nslot[p] ==> ((p == start_pos || z->dp_cost0[p - 1] < {UNR}) || z->dp_slot[p * proof_ns + t].prev_bucket != 0); */\n'
        f'        /*@ assert {r0}; */\n'
        f'        /*@ assert {r1}; */\n'
        '        /*@ assert zopt_rows_ok(z->dp_nslot, z->dp_slot, z->dp_cost0, proof_ns, start_pos, end_pos); */\n'
        '        /*@ assert zopt_rows_ok(z->dp_nslot, z->dp_slot, z->dp_cost0, z->dp_nslots, start_pos, end_pos); */\n'
        '        pos -= len;\n')
    ghost_row = lambda r, p: f'/*@ ghost zopt_proof_row(z, start_pos, end_pos, {p}, {r}); */\n'
    sub('    int final_b = zopt_bt_best(', '    ' + ghost_row('end_row', 'end_pos') + '    int final_b = zopt_bt_best(')
    sub('        cur_b = zopt_bt_best(row,', '        ' + ghost_row('row', 'pos') + '        cur_b = zopt_bt_best(row,')
    sub('        int prev_b = zopt_bt_prev(row,', '        ' + ghost_row('row', 'pos') + '        int prev_b = zopt_bt_prev(row,')
    sub('        pos--;\n', f'        /*@ ghost if (prev_b == 0) zopt_proof_prev(row, (int)z->dp_nslot[pos], z->dp_cost0[pos - 1] < {UNR}); */\n        pos--;\n')

    core = walk_core()
    reach = C.reach_clause('z', 'start_pos', 'end_pos')
    walk_inv = f"""    /*@ loop invariant start_pos <= pos <= end_pos;
        loop invariant 0 <= nrev <= z->max_tuples;
        loop invariant 0 <= pending_lit <= end_pos - pos;
        loop invariant tuple_overflow == 0;
        loop invariant z->max_tuples == \\at(z->max_tuples, Pre);
        loop invariant z->dp_nslots == \\at(z->dp_nslots, Pre) && proof_ns == z->dp_nslots;
        loop invariant rev_len == z->rev_len && rev_dist == z->rev_dist && rev_lit_run == z->rev_lit_run;
        loop invariant pos > start_pos && cur_b == 0 ==> z->dp_cost0[pos] < {UNR};
{C.inv(core, '        ')}
        loop invariant {reach};
        loop assigns pos, cur_b, nrev, pending_lit, tuple_overflow,
                     rev_len[0 .. \\at(z->max_tuples, Pre) - 1],
                     rev_dist[0 .. \\at(z->max_tuples, Pre) - 1],
                     rev_lit_run[0 .. \\at(z->max_tuples, Pre) - 1];
        loop variant pos - start_pos;
    */
"""
    sub('    while (pos > start_pos) {', walk_inv + '    while (pos > start_pos) {')

    if mutant == 'rev_unchecked':
        sub('if (nrev >= z->max_tuples) { tuple_overflow = 1; break; }',
            'if (nrev > z->max_tuples) { tuple_overflow = 1; break; }')
    elif mutant == 'len_off_by_one':
        sub('pos -= len;', 'pos -= len + 1;')

    contract = f'''
/*@ requires \\valid(z);
{C.req(walk_layout())}
    requires 0 <= start_pos <= end_pos <= 65536;
    requires bucket0 == 0;
{C.req(core)}
    requires {reach};
    assigns z->rev_len[0 .. z->max_tuples - 1],
            z->rev_dist[0 .. z->max_tuples - 1],
            z->rev_lit_run[0 .. z->max_tuples - 1];
    ensures \\result.nrev == -1 || (0 <= \\result.nrev <= z->max_tuples);
    ensures \\result.pending_lit >= 0;
    ensures z->max_tuples == \\old(z->max_tuples);
*/
zopt_walk zopt_bt_walk(lzfse_zopt_scratch *z, lzfse_offset start_pos, lzfse_offset end_pos,
                       const uint8_t bucket0) '''
    return (C.DEFINES + C.TYPES + WALK_TYPE + C.PREDICATES + ROWS_PRED + LEMMAS + ROW_CONTRACT + ROW_SIG + ';\n'
            + BEST_CONTRACT + BEST_SIG + ';\n' + PREV_CONTRACT + PREV_SIG + ';\n' + contract + fn)


WALK_STUB_CONTRACT = f'''
/*@ requires \\valid(z);
{C.req(walk_layout())}
    requires 0 <= start_pos <= end_pos <= 65536;
    requires bucket0 == 0;
{C.req(walk_core())}
    requires {C.reach_clause('z', 'start_pos', 'end_pos')};
    assigns z->rev_len[0 .. z->max_tuples - 1],
            z->rev_dist[0 .. z->max_tuples - 1],
            z->rev_lit_run[0 .. z->max_tuples - 1];
    ensures \\result.nrev == -1 || (0 <= \\result.nrev <= z->max_tuples);
    ensures \\result.pending_lit >= 0;
    ensures z->max_tuples == \\old(z->max_tuples);
*/
'''

EMIT_CONTRACT = f'''
/*@ requires \\valid(z);
{C.req(emit_layout())}
    requires 0 <= z->n_tuples <= z->max_tuples;
    requires 0 <= nrev <= z->max_tuples;
    requires pending_lit >= 0;
    assigns z->n_tuples,
            z->tup_L[0 .. z->max_tuples - 1],
            z->tup_M[0 .. z->max_tuples - 1],
            z->tup_D[0 .. z->max_tuples - 1];
    ensures \\result == 0 || \\result == 1;
    ensures 0 <= z->n_tuples <= z->max_tuples;
    ensures \\result == 0 ==> 1 <= z->n_tuples;
    ensures z->max_tuples == \\old(z->max_tuples);
*/
'''


def emit_source(source):
    a = source.index('LZFSE_INLINE int zopt_bt_emit(')
    a = source.index('{\n', a)
    tail = '\n  return tuple_overflow;\n}\n'
    return source[a:source.index(tail, a) + len(tail)]


def generate_emit(source, mutant=None):
    fn = emit_source(source)
    loop = '    for (int32_t r = nrev - 1; r >= 0 && !tuple_overflow; r--) {'
    assert fn.count(loop) == 1
    fn = fn.replace(loop, f'''    /*@ loop invariant -1 <= r < nrev;
        loop invariant 0 <= z->n_tuples <= z->max_tuples;
        loop invariant z->max_tuples == \\at(z->max_tuples, Pre);
        loop invariant tuple_overflow == 0;
        loop invariant r < nrev - 1 ==> z->n_tuples >= 1;
        loop invariant rev_len == z->rev_len && rev_dist == z->rev_dist && rev_lit_run == z->rev_lit_run;
        loop assigns r, running_L, z->n_tuples, tuple_overflow,
                     z->tup_L[0 .. z->max_tuples - 1],
                     z->tup_M[0 .. z->max_tuples - 1],
                     z->tup_D[0 .. z->max_tuples - 1];
        loop variant r + 1;
    */
''' + loop)
    if mutant == 'tuple_index_unchecked':
        fn = fn.replace('if (z->n_tuples >= z->max_tuples) { tuple_overflow = 1; break; }',
                        'if (z->n_tuples > z->max_tuples) { tuple_overflow = 1; break; }', 1)
    elif mutant == 'tail_unchecked':
        fn = fn.replace('if (z->n_tuples >= z->max_tuples) {\n        tuple_overflow = 1;',
                        'if (z->n_tuples > z->max_tuples) {\n        tuple_overflow = 1;', 1)
    return C.DEFINES + C.TYPES + C.PREDICATES + EMIT_CONTRACT + '''int zopt_bt_emit(lzfse_zopt_scratch *z, int32_t nrev, int32_t pending_lit) ''' + fn


def generate_shell(source, mutant=None):
    a = source.index('LZFSE_INLINE int zopt_backtrack(')
    a = source.index('{\n', a)
    tail = '\n  return zopt_bt_emit(z, w.nrev, w.pending_lit);\n}\n'
    fn = source[a:source.index(tail, a) + len(tail)]
    r0, r1 = rows_body('z->dp_nslot', 'z->dp_slot', 'z->dp_cost0', 'z->dp_nslots', 'start_pos', 'end_pos')
    fn = fn.replace('  z->n_tuples = 0;',
                    '  /*@ assert \\forall integer p, t; start_pos <= p <= end_pos ==> 0 <= t < z->dp_nslot[p] ==> '
                    '1 <= z->dp_slot[p * z->dp_nslots + t].bucket < 20 && '
                    '0 <= z->dp_slot[p * z->dp_nslots + t].run_len <= 315 && '
                    f'z->dp_slot[p * z->dp_nslots + t].cost < {UNR} && '
                    f'((p == start_pos || z->dp_cost0[p - 1] < {UNR}) || z->dp_slot[p * z->dp_nslots + t].prev_bucket != 0); */\n'
                    '  /*@ ghost zopt_proof_bounds(start_pos, end_pos, z->dp_nslots); */\n'
                    '  z->n_tuples = 0;\n'
                    '  /*@ assert z->dp_nslots == \\at(z->dp_nslots, Pre) && '
                    'z->dp_nslot == \\at(z->dp_nslot, Pre) && '
                    'z->dp_slot == \\at(z->dp_slot, Pre) && '
                    'z->dp_cost0 == \\at(z->dp_cost0, Pre); */\n'
                    '  /*@ assert \\forall integer p; start_pos <= p <= end_pos ==> '
                    'z->dp_nslot[p] == \\at(z->dp_nslot[p], Pre) && '
                    'z->dp_cost0[p] == \\at(z->dp_cost0[p], Pre) && '
                    '0 <= z->dp_nslot[p] <= z->dp_nslots; */\n'
                    '  /*@ assert \\forall integer p; start_pos < p <= end_pos ==> '
                    'z->dp_cost0[p - 1] == \\at(z->dp_cost0[p - 1], Pre); */\n'
                    '  /*@ assert \\forall integer k; 0 <= k < 65537 * z->dp_nslots ==> '
                    'z->dp_slot[k].cost == \\at(z->dp_slot[k].cost, Pre) && '
                    'z->dp_slot[k].bucket == \\at(z->dp_slot[k].bucket, Pre) && '
                    'z->dp_slot[k].run_len == \\at(z->dp_slot[k].run_len, Pre) && '
                    'z->dp_slot[k].prev_bucket == \\at(z->dp_slot[k].prev_bucket, Pre); */\n'
                    '  /*@ assert \\forall integer p, t; start_pos <= p <= end_pos ==> 0 <= t < z->dp_nslot[p] ==> '
                    '0 <= p * z->dp_nslots + t < 65537 * z->dp_nslots; */\n'
                    '  /*@ assert \\forall integer p, t; start_pos <= p <= end_pos ==> 0 <= t < z->dp_nslot[p] ==> '
                    'z->dp_slot[p * z->dp_nslots + t].cost == \\at(z->dp_slot[p * z->dp_nslots + t].cost, Pre) && '
                    'z->dp_slot[p * z->dp_nslots + t].bucket == \\at(z->dp_slot[p * z->dp_nslots + t].bucket, Pre) && '
                    'z->dp_slot[p * z->dp_nslots + t].run_len == \\at(z->dp_slot[p * z->dp_nslots + t].run_len, Pre) && '
                    'z->dp_slot[p * z->dp_nslots + t].prev_bucket == \\at(z->dp_slot[p * z->dp_nslots + t].prev_bucket, Pre); */\n'
                    f'  /*@ assert {r0}; */\n'
                    f'  /*@ assert {r1}; */\n'
                    '  /*@ assert zopt_rows_ok(z->dp_nslot, z->dp_slot, z->dp_cost0, z->dp_nslots, start_pos, end_pos); */')
    if mutant == 'ignore_walk_overflow':
        fn = fn.replace('if (w.nrev < 0) return 1;', '', 1)
    core = walk_core()
    contract = f'''
/*@ requires \\valid(z);
{C.req(shell_layout())}
    requires 0 <= start_pos <= end_pos <= 65536;
    requires bucket0 == 0;
{C.req(core)}
    requires {C.reach_clause('z', 'start_pos', 'end_pos')};
    assigns z->n_tuples,
            z->rev_len[0 .. z->max_tuples - 1],
            z->rev_dist[0 .. z->max_tuples - 1],
            z->rev_lit_run[0 .. z->max_tuples - 1],
            z->tup_L[0 .. z->max_tuples - 1],
            z->tup_M[0 .. z->max_tuples - 1],
            z->tup_D[0 .. z->max_tuples - 1];
    ensures \\result == 0 || \\result == 1;
    ensures \\result == 0 ==> 1 <= z->n_tuples <= z->max_tuples;
    ensures 0 <= z->n_tuples <= z->max_tuples;
    ensures z->max_tuples == \\old(z->max_tuples);
*/
int zopt_backtrack(lzfse_zopt_scratch *z, lzfse_offset start_pos, lzfse_offset end_pos,
                   const uint8_t bucket0) '''
    walk = WALK_STUB_CONTRACT + 'zopt_walk zopt_bt_walk(lzfse_zopt_scratch *z, lzfse_offset start_pos, lzfse_offset end_pos,\n                       const uint8_t bucket0);\n'
    emit = EMIT_CONTRACT + 'int zopt_bt_emit(lzfse_zopt_scratch *z, int32_t nrev, int32_t pending_lit);\n'
    return C.DEFINES + C.TYPES + WALK_TYPE + C.PREDICATES + ROWS_PRED + walk + emit + contract + fn


def generate(source, mutant=None):
    return generate_walk(source, mutant)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    source = (root / 'crates/crushlzfse/csrc/lzfse_encode_base.c').read_text()
    output = root / 'harness/build/proofs-frama-lzfse-zopt-backtrack'
    output.mkdir(parents=True, exist_ok=True)
    jobs = (('row', generate_row, 'zopt_bt_row', ('row_off_by_one',)),
            ('best', generate_best, 'zopt_bt_best', ('row_overrun',)),
            ('prev', generate_prev, 'zopt_bt_prev', ('row_overrun',)),
            ('walk', generate_walk, 'zopt_bt_walk', ('rev_unchecked', 'len_off_by_one')),
            ('emit', generate_emit, 'zopt_bt_emit', ('tuple_index_unchecked', 'tail_unchecked')),
            ('shell', generate_shell, 'zopt_backtrack', ('ignore_walk_overflow',)))
    only = __import__('os').environ.get('BT_ONLY')
    failed = []
    for tag, gen, fct, mutants in jobs:
        if only and tag not in only.split(','):
            continue
        try:
            fcts = [fct] + (LEMMA_NAMES + ['zopt_proof_bounds', 'zopt_proof_slot_bounds'] if tag == 'walk' else ['zopt_proof_bounds'] if tag == 'shell' else [])
            hf = LEMMA_NAMES + ['zopt_proof_bounds', 'zopt_proof_slot_bounds'] if tag == 'walk' else ['zopt_proof_bounds'] if tag == 'shell' else ()
            verify('lzfse_zopt_bt_' + tag, gen(source), output, fcts, 10, split=(tag in ('walk', 'shell')), timeout=30,
                   harness_functions=hf)
        except AssertionError as e:
            print(e)
            failed.append(tag)
            continue
        if args.mutants:
            for m in mutants:
                verify(f'lzfse_zopt_bt_{tag}_{m}', gen(source, mutant=m), output, fcts, 10, False,
                       split=False, timeout=5, parallelism=2,
                       harness_functions=hf)
    if failed:
        raise SystemExit('not proved: ' + ', '.join(failed))

if __name__ == '__main__':
    main()
