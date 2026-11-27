#!/usr/bin/env python3
"""Native LZVN handlers; exhaustive dispatch comes from the shipping label table.

Only computed-goto syntax is normalized. This is not the separately implemented
portable switch decoder. Copy contracts are enforced by CBMC component targets.

The CBMC contract that callers consume (LZVN_DECODE_CONTRACT in
lzvn_decode_base.h) is translated clause by clause into ACSL and attached to a
wrapper that only calls lzvn_decode. WP then proves, over the same C state,
that the CBMC precondition implies this proof's precondition and that this
proof's postcondition and frame imply the CBMC ones. The translation is cbmc_acsl's fixed
primitive table; the CBMC object-size bound is the one model assumption added.
Callee contracts (copies, load2, extract, the sml_d distance) are translated
from the CBMC contracts their targets enforce, by the same table.
"""
from pathlib import Path
import argparse
import re
import sys
sys.dont_write_bytecode = True
from wp_common import verify
import cbmc_acsl
from cbmc_acsl import split_args, to_acsl


def cbmc_contract(header):
    """The clauses of LZVN_DECODE_CONTRACT, in order."""
    text = header.split('#define LZVN_DECODE_CONTRACT', 1)[1].split('\n#endif', 1)[0]
    clauses = cbmc_acsl.parse_clauses(text)
    assert [k for k, _ in clauses].count('assigns') == 1
    cbmc_acsl.check_pairs(clauses, minimum=10)
    return clauses


def alignment(header):
    """ACSL wrapper whose contract is the translated CBMC contract."""
    lines = []
    for kind, expr in cbmc_contract(header):
        if kind == 'assigns':
            lines.append('assigns ' + ','.join(to_acsl(a) for a in split_args(expr)) +
                         ' \\from state,*state,state->src[0 .. state->src_end-state->src-1],'
                         'state->dst_begin[0 .. state->dst_end-state->dst_begin-1];')
        else:
            lines.append(f'{kind} {to_acsl(expr)};')
    # CBMC objects hold fewer than 2^(64-object_bits) bytes (run.sh uses 10).
    lines.insert(0, 'requires cbmc_object_size: state->src_end-state->src<=PTRDIFF_MAX && '
                 'state->dst_end-state->dst_begin<=PTRDIFF_MAX;')
    return ('\n/*@ ' + '\n    '.join(lines) + '\n*/\n'
            'void lzvn_decode_cbmc_contract(lzvn_decoder_state *state) {\n'
            '  lzvn_decode(state);\n}\n')


def generate(source, header, internal):
    table = source.split('static const void *opc_tbl[256] = {', 1)[1].split('};', 1)[0]
    labels = re.findall(r'&&([a-z_]+)', table)
    assert len(labels) == 256
    assert source.count('static const void *opc_tbl[256]') == 1
    assert len(re.findall(r'&&[a-z_]+', source)) == 256, 'label addresses outside the table'
    # The portable fallback must classify every opcode as the shipping table does.
    classes = source.split('static const unsigned char opc_class[256] = {', 1)[1].split('};', 1)[0]
    classes = [c.lower() for c in re.findall(r'LZVN_OPC_([A-Z_]+)', classes)]
    assert classes == labels, 'opc_class and opc_tbl disagree'
    state = header[header.index('typedef struct {'):header.index('} lzvn_decoder_state;') + len('} lzvn_decoder_state;')]
    macros = source[source.index('#define PTR_LEN_INC'):source.index('#ifdef LZVN_PROOF')]
    start = source.index('#else\n  const unsigned char *src_ptr = state->src;')
    body = source[start+len('#else\n'):source.index('\n// API entry points', start)]
    loop = body.index('#ifdef LZVN_THREADED_PROOF')
    opening = body.index('  goto *opc_tbl[opc];', loop)
    body = body[:loop] + LOOP + '\n  {\n' + body[opening:]
    dispatch = 'switch (opc) {\n' + '\n'.join(
        ' '.join(f'case {i}:' for i, target in enumerate(labels) if target==label)
        + f' goto {label};' for label in dict.fromkeys(labels)) + '\n}'
    assert body.count('goto *opc_tbl[opc];') == 4
    body = body.replace('goto *opc_tbl[opc];', dispatch, 1)
    backedge = '''#ifdef LZVN_THREADED_PROOF
  continue;
#elif HAVE_LABELS_AS_VALUES
  goto *opc_tbl[opc];
#else
  continue;
#endif'''
    assert body.count(backedge) == 3
    body = body.replace(backedge, 'continue;')
    distance_guard='    goto invalid_match_distance;'
    # Two guards, as on main's layout: the literal+match ops check the full
    # range; the match-only ops (copy_match) reject only D == 0 and rely on
    # the loop invariant D <= dst_ptr - dst_begin for the upper bound.
    assert body.count(distance_guard)==2
    body=body.replace(distance_guard,distance_guard+r'''
  /*@ assert copy_distance: 1<=D<=dst_ptr-state->dst_begin; */''')
    # WP does not discharge the bitwise sml_d distance in the copy guard, so
    # it calls a function whose contract is that range. lzvn_small_distance
    # (CBMC) proves the identical expression, checked textually here, over
    # every opcode and second byte.
    distance_expression='(size_t)extract(opc, 0, 3) << 8 | src_ptr[1]'
    assert body.count(distance_expression)==1
    lemma=(Path(__file__).resolve().parents[1]/'lzvn_small_distance.c').read_text()
    assert 'static size_t proof_small_distance(uint8_t opc,uint8_t second)' in lemma
    assert '__CPROVER_ensures(__CPROVER_return_value<=2047)' in lemma
    assert '    return ' + distance_expression.replace('src_ptr[1]', 'second') + ';' in lemma
    assert 'const unsigned char *src_ptr = state->src;' in body
    body=body.replace(distance_expression,'proof_small_distance(opc, src_ptr[1])')
    assert 'goto *' not in body and 'opc_tbl' not in body
    assert body.endswith('#ifdef LZVN_THREADED_PROOF\n  }\n#endif\n#endif\n}\n')
    body = body[:-len('#ifdef LZVN_THREADED_PROOF\n  }\n#endif\n#endif\n}\n')] + '  }\n}\n'
    assert set(labels) <= set(re.findall(r'^([a-z_]+):', body, re.M))
    guard = source[source.index('  size_t src_len = state->src_end - state->src;'):source.index('#if !HAVE_LABELS_AS_VALUES\n  const unsigned char *const src')]
    # Ghost entry positions, taken once both buffers are known non-empty.
    assert guard.count(EMPTY) == 1
    # Callees go through the wrappers whose CBMC contracts their targets
    # enforce (lzvn_load2, lzvn_extract): same shipping function, one call.
    assert 'LZFSE_INLINE uintmax_t extract(' in internal and 'LZFSE_INLINE uint16_t load2(' in internal
    for name in ('extract', 'load2'):
        calls = len(re.findall(r'(?<![\w.])' + name + r'\(', guard + body))
        assert calls >= 1, name
        guard = re.sub(r'(?<![\w.])' + name + r'\(', 'proof_' + name + '(', guard)
        body = re.sub(r'(?<![\w.])' + name + r'\(', 'proof_' + name + '(', body)
    return (PREFIX + callee_contracts(source) + state + '\n' + macros + CONTRACT + '''
void lzvn_decode(lzvn_decoder_state *state) {
''' + guard.replace(EMPTY, EMPTY + GHOST) + body + alignment(header))


def harness_contract(file, name):
    text = (Path(__file__).resolve().parents[1] / file).read_text()
    return cbmc_acsl.function_clauses(text, name), text


def callee_contracts(source):
    """ACSL declarations translated from each callee's enforced CBMC contract."""
    out = []
    for name in ('lzvn_copy_match', 'lzvn_copy_literal', 'lzvn_copy_literal_short'):
        m = re.search(r'int ' + name + r'\([^)]*\)', source)
        clauses = cbmc_acsl.function_clauses(source, name)
        cbmc_acsl.check_pairs(clauses)
        out.append(cbmc_acsl.declaration(' '.join(m.group(0).split()), clauses))
    clauses, text = harness_contract('lzvn_words.c', 'proof_load_word')
    assert '#define WORD_BYTES 2' in text and '#define proof_load_word proof_load2' in text
    out.append(cbmc_acsl.declaration('uint16_t proof_load2(const unsigned char *source)', clauses,
                                     {'WORD_BYTES': (None, '2')}))
    # The exact bit value (first ensures) is omitted: only its range is
    # needed, and bitwise terms in pointer inequalities slow WP.
    clauses, _ = harness_contract('lzvn_extract.c', 'proof_extract')
    exact = [i for i, (k, e) in enumerate(clauses) if k == 'ensures' and '>>' in e]
    assert len(exact) == 1
    out.append(cbmc_acsl.declaration('uintmax_t proof_extract(uintmax_t container,unsigned lsb,unsigned width)',
                                     clauses, drop=exact))
    # generate() checks this wrapper's body is the shipping expression.
    clauses, _ = harness_contract('lzvn_small_distance.c', 'proof_small_distance')
    exact = [i for i, (k, e) in enumerate(clauses) if k == 'ensures' and '&' in e]
    assert len(exact) == 1
    out.append(cbmc_acsl.declaration('size_t proof_small_distance(uint8_t opc,uint8_t second)',
                                     clauses, drop=exact))
    return '\n'.join(out)


PREFIX = r'''
#include <stdint.h>
#include <stddef.h>
#include <limits.h>
#include <assert.h>
typedef int64_t lzvn_offset;
'''

CONTRACT = r'''
/* WP's mixed struct/byte memory model needs the C byte representation stated
 * explicitly after loop havoc. The domain includes every uint8_t value. */
/*@ requires \valid(state);
    requires \object_pointer(state->src) && \object_pointer(state->src_end);
    requires \object_pointer(state->dst_begin) && \object_pointer(state->dst) &&
      \object_pointer(state->dst_end);
    requires \base_addr(state)!=\base_addr(state->src);
    requires \base_addr(state)!=\base_addr(state->dst_begin);
    requires \base_addr(state->src)==\base_addr(state->src_end);
    requires 0<=state->src_end-state->src<=PTRDIFF_MAX;
    requires \valid_read(state->src+(0 .. state->src_end-state->src-1));
    requires \forall integer k; 0<=k<state->src_end-state->src ==>
      0<=state->src[k]<=UCHAR_MAX;
    requires \base_addr(state->dst_begin)==\base_addr(state->dst);
    requires \base_addr(state->dst_begin)==\base_addr(state->dst_end);
    requires 0<=state->dst-state->dst_begin<=state->dst_end-state->dst_begin<=PTRDIFF_MAX;
    requires \valid(state->dst_begin+(0 .. state->dst_end-state->dst_begin-1));
    requires \separated(state,state->src+(0 .. state->src_end-state->src-1),state->dst_begin+(0 .. state->dst_end-state->dst_begin-1));
    requires 0<=state->d_prev<=state->dst-state->dst_begin;
    requires 0<=state->end_of_stream<=1 && 0<=state->truncated_mid_op<=1;
    assigns state->src,state->dst,state->d_prev,state->end_of_stream,state->truncated_mid_op,
      state->dst_begin[0 .. state->dst_end-state->dst_begin-1]
      \from state,state->src,state->src_end,state->dst,state->dst_begin,state->dst_end,
        state->d_prev,state->end_of_stream,state->truncated_mid_op,
        state->src[0 .. state->src_end-state->src-1],
        state->dst_begin[0 .. state->dst_end-state->dst_begin-1];
    ensures state->src_end==\old(state->src_end);
    ensures state->dst_begin==\old(state->dst_begin) && state->dst_end==\old(state->dst_end);
    ensures \base_addr(state->src)==\base_addr(state->src_end);
    ensures source_range: 0<=state->src-\old(state->src)<=state->src_end-\old(state->src);
    ensures \base_addr(state->dst)==\base_addr(state->dst_begin);
    ensures 0<=state->dst-\old(state->dst)<=state->dst_end-\old(state->dst);
    ensures 0<=state->d_prev<=state->dst-state->dst_begin;
    ensures 0<=state->end_of_stream<=1 && 0<=state->truncated_mid_op<=1;
*/
'''

LOOP = r'''
  /*@ loop invariant \base_addr(src_ptr)==\base_addr(src_initial);
      loop invariant 0<=src_ptr-src_initial<state->src_end-src_initial;
      loop invariant src_len==state->src_end-src_ptr;
      loop invariant \valid_read(src_ptr+(0 .. src_len-1));
      loop invariant \forall integer k; 0<=k<state->src_end-src_initial ==>
        0<=src_initial[k]<=UCHAR_MAX;
      loop invariant src_len>1 ==> 0<=src_ptr[1]<=UCHAR_MAX;
      loop invariant \object_pointer(src_ptr) && \object_pointer(dst_ptr);
      loop invariant \base_addr(dst_ptr)==\base_addr(dst_initial);
      loop invariant 0<=dst_ptr-dst_initial<=state->dst_end-dst_initial;
      loop invariant dst_len==state->dst_end-dst_ptr;
      loop invariant \valid(dst_ptr+(0 .. dst_len-1));
      loop invariant \valid_read(state->dst_begin+(0 .. dst_ptr-state->dst_begin-1));
      loop invariant \separated(state,src_ptr+(0 .. src_len-1),
        state->dst_begin+(0 .. state->dst_end-state->dst_begin-1));
      loop invariant 0<=D<=dst_ptr-state->dst_begin;
      loop invariant opc==src_ptr[0];
      loop invariant \base_addr(state->src)==\base_addr(src_initial);
      loop invariant 0<=state->src-src_initial<=src_ptr-src_initial;
      loop invariant \base_addr(state->dst)==\base_addr(dst_initial);
      loop invariant 0<=state->dst-dst_initial<=dst_ptr-dst_initial;
      loop invariant 0<=state->d_prev<=state->dst-state->dst_begin;
      loop invariant 0<=state->end_of_stream<=1 && 0<=state->truncated_mid_op<=1;
      loop assigns src_ptr,dst_ptr,src_len,dst_len,D,M,L,opc_len,opc,l_written,m_written,
        state->src,state->dst,state->d_prev,state->end_of_stream,state->truncated_mid_op,
        state->dst_begin[0 .. state->dst_end-state->dst_begin-1];
      loop variant src_len;
  */
  for (;;)
'''


EMPTY = '    return; // empty buffer\n'
GHOST = ('  /*@ ghost const unsigned char *const src_initial=state->src; */\n'
         '  /*@ ghost unsigned char *const dst_initial=state->dst; */\n')

TRANSFORMED = {
    'lzvn_decode': 'computed-goto dispatch rewritten as a switch over the 256-entry opc_tbl, '
                   'backedges as continue, extract/load2/sml_d distance as calls to their '
                   'CBMC-enforced wrappers; generate() asserts the table, the 4 dispatch sites, '
                   '3 backedges, no remaining label address or computed goto, and the wrapper bodies',
}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--mutants',action='store_true')
    parser.add_argument('--output')
    args=parser.parse_args()
    root=Path(__file__).resolve().parents[3]
    source=(root/'crates/crushlzfse/csrc/lzvn_decode_base.c').read_text()
    header=(root/'crates/crushlzfse/csrc/lzvn_decode_base.h').read_text()
    internal=(root/'crates/crushlzfse/csrc/lzfse_internal.h').read_text()
    output=root/(args.output or 'harness/build/proofs-frama-lzvn-decode-native')
    output.mkdir(parents=True,exist_ok=True)
    verify('decode_native',generate(source,header,internal),output,['lzvn_decode','lzvn_decode_cbmc_contract'],1600,split=True,
           harness_functions=['lzvn_decode_cbmc_contract'],transformed=TRANSFORMED)
    if args.mutants:
        for name,old,new in [
            ('missing_header_bound','if (src_len <= opc_len + L)','if (0)'),
            ('missing_distance_bound','if (D > (size_t)(dst_ptr - state->dst_begin) || D == 0)','if (0)'),
            ('missing_zero_distance','  if (D == 0)\n    goto invalid_match_distance;','  if (0)\n    goto invalid_match_distance;'),
        ]:
            assert old in source
            verify(name,generate(source.replace(old,new),header,internal),output,['lzvn_decode'],100,False,split=True)
        # The alignment lemma must reject a CBMC contract this proof does not
        # establish: a missing destination-window precondition, and a
        # postcondition the body does not guarantee.
        for name,old,new in [
            ('cbmc_missing_window','__CPROVER_requires(__CPROVER_rw_ok(state->dst_begin,','__CPROVER_requires(1 || __CPROVER_rw_ok(state->dst_begin,'),
            ('cbmc_strict_progress','__CPROVER_ensures(LZVN_DECODE_OFF(state->src) >=','__CPROVER_ensures(LZVN_DECODE_OFF(state->src) >'),
        ]:
            assert header.count(old)==1
            verify(name,generate(source,header.replace(old,new),internal),output,['lzvn_decode_cbmc_contract'],10,False,split=True)


if __name__=='__main__':
    main()
