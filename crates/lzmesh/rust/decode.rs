// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0
//! LZMESH decoder. Payload: [raw/RLE streams][8 lanes][lane-size trailer]
//! [9-byte footer]; see docs/lzmesh-format-notes.md.

use crate::encode::{ld16, ld32, ld64};
use crate::error::Error;
use crate::huff::{MAX_CODE, TABLE_SIZE, UNUSED, build_dtable};

const LANES: usize = 8;
/// Apple's decoder rejects a block whose rounded stream sizes exceed this.
const BUDGET: usize = 62944;
/// The streams of one block, packed at 32-byte boundaries as the budget
/// counts them. Every arena position fits `MASK`, so the op loop indexes
/// with `p & MASK` and the slack past it covers the longest read from there
/// (a literal run of 257 bytes in 16-byte chunks), with no bounds checks.
const MASK: usize = 0xFFFF;
const ARENA: usize = MASK + 1 + 288;
const _: () = assert!(BUDGET + 64 <= MASK);

#[inline(always)]
fn r32(x: usize) -> usize {
    (x + 31) & !31
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Fail {
    Invalid,
    TooSmall,
}

type R<T = ()> = Result<T, Fail>;

/// One LSB-first lane over the payload. Past `end` it reads zeros; `p`
/// still counts those bytes, so `bit_pos` stays exact.
#[derive(Clone, Copy, Default)]
struct Lane {
    p: usize,
    end: usize,
    bits: u64,
    n: u32,
}

impl Lane {
    fn new(start: usize, end: usize) -> Lane {
        Lane { p: start, end, bits: 0, n: 0 }
    }

    /// Keeps at least 56 bits buffered.
    #[inline(always)]
    fn refill(&mut self, pl: &[u8]) {
        if self.p + 8 <= self.end {
            self.refill_fast(pl);
        } else {
            self.refill_slow(pl);
        }
    }

    /// `refill` when at least 8 bytes remain before `end`.
    #[inline(always)]
    fn refill_fast(&mut self, pl: &[u8]) {
        self.bits |= ld64(pl, self.p) << self.n;
        self.p += ((63 - self.n) >> 3) as usize;
        self.n |= 56;
    }

    #[inline(never)]
    fn refill_slow(&mut self, pl: &[u8]) {
        while self.n <= 56 {
            if self.p < self.end {
                self.bits |= (pl[self.p] as u64) << self.n;
            }
            self.p += 1;
            self.n += 8;
        }
    }

    #[inline(always)]
    fn read(&mut self, k: u32) -> u32 {
        let v = (self.bits & ((1u64 << k) - 1)) as u32;
        self.bits >>= k;
        self.n = self.n.wrapping_sub(k);
        v
    }

    /// One symbol from a table of `mask + 1` entries, or None for an unused code.
    #[inline(always)]
    fn sym(&mut self, table: &[u16], mask: u64) -> Option<u8> {
        let e = table[(self.bits & mask) as usize];
        if e & UNUSED != 0 {
            return None;
        }
        let len = (e >> 8) as u32;
        self.bits >>= len;
        self.n = self.n.wrapping_sub(len);
        Some(e as u8)
    }

    /// Absolute position of the next unread bit.
    #[inline(always)]
    fn bit_pos(&self) -> usize {
        8 * self.p - self.n as usize
    }

    /// The lane positioned at bit `bp`.
    #[inline(always)]
    fn at_bit(bp: usize, end: usize, pl: &[u8]) -> Lane {
        let mut l = Lane::new(bp >> 3, end);
        l.refill(pl);
        l.read((bp & 7) as u32);
        l
    }
}

/// Reads a Huffman table from the lanes into `table`.
fn read_table(lanes: &mut [Lane; LANES], pl: &[u8], table: &mut [u16; TABLE_SIZE]) -> R {
    let h = &mut lanes[0];
    let mut cl = [0u8; 11];
    h.refill(pl);
    for c in &mut cl {
        *c = h.read(3) as u8;
    }
    h.refill(pl);
    let cls = h.read(32);

    let mut ctable = [0u16; 1 << 7];
    if !build_dtable(&mut ctable, 7, &cl) {
        return Err(Fail::Invalid);
    }
    let mut lens = [0u8; 256];
    let mut j = 0usize;
    for hi in 0..16 {
        let c = (cls >> (2 * hi)) & 3;
        for half in 0..2 {
            if c & (if half == 1 { 2 } else { 1 }) == 0 {
                continue;
            }
            for lo in 0..8 {
                let l = &mut lanes[j & 7];
                j += 1;
                l.refill(pl);
                match l.sym(&ctable, 127) {
                    Some(v) if v as usize <= MAX_CODE => lens[hi * 16 + half * 8 + lo] = v,
                    _ => return Err(Fail::Invalid),
                }
            }
        }
    }
    if build_dtable(table, MAX_CODE, &lens) { Ok(()) } else { Err(Fail::Invalid) }
}

/// Decodes 32-symbol groups (four rounds of the eight lanes) into `out`,
/// whose length is a multiple of 32. Returns true if a code was unused.
///
/// All eight lanes run in one pass so their lookups overlap. Groups in which
/// every lane's 8-byte load stays before the lane end (each group consumes
/// at most 40 bits) run with each lane reduced to a bit position and a bit
/// buffer, in registers, and no end checks.
fn decode_groups(lanes: &mut [Lane; LANES], pl: &[u8], table: &[u16; TABLE_SIZE], out: &mut [u8]) -> bool {
    let mask = (TABLE_SIZE - 1) as u64;
    let end = lanes[0].end;
    let mut acc = 0u16;
    let mut groups = out.as_chunks_mut::<32>().0;
    while !groups.is_empty() {
        let mut bp = lanes.map(|l| l.bit_pos());
        let lim = 8 * end.saturating_sub(8);
        let safe = bp.iter().map(|&b| if b <= lim { (lim - b) / 40 + 1 } else { 0 }).min().unwrap().min(groups.len());
        if safe == 0 {
            let (g, rest) = groups.split_first_mut().unwrap();
            groups = rest;
            for l in lanes.iter_mut() {
                l.refill(pl);
            }
            for (j, slot) in g.iter_mut().enumerate() {
                let l = &mut lanes[j & 7];
                let e = table[(l.bits & mask) as usize];
                acc |= e;
                let len = ((e >> 8) & 0x7F) as u32;
                *slot = e as u8;
                l.bits >>= len;
                l.n = l.n.wrapping_sub(len);
            }
            continue;
        }
        let (now, rest) = groups.split_at_mut(safe);
        groups = rest;
        for blk in now.iter_mut() {
            let mut b = [0u64; LANES];
            for k in 0..LANES {
                b[k] = ld64(pl, bp[k] >> 3) >> (bp[k] & 7);
            }
            for row in blk.as_chunks_mut::<LANES>().0 {
                for k in 0..LANES {
                    let e = table[(b[k] & mask) as usize];
                    acc |= e;
                    let len = ((e >> 8) & 0x7F) as usize;
                    row[k] = e as u8;
                    b[k] >>= len;
                    bp[k] += len;
                }
            }
        }
        for (l, &b) in lanes.iter_mut().zip(&bp) {
            *l = Lane::at_bit(b, end, pl);
        }
    }
    acc & UNUSED != 0
}

fn read_coded(lanes: &mut [Lane; LANES], pl: &[u8], out: &mut [u8]) -> R {
    let mut table = [0u16; TABLE_SIZE];
    read_table(lanes, pl, &mut table)?;
    let n = out.len();
    let full = n & !31;
    if full != 0 && decode_groups(lanes, pl, &table, &mut out[..full]) {
        return Err(Fail::Invalid);
    }
    for (k, slot) in out[full..].iter_mut().enumerate() {
        let l = &mut lanes[k & 7];
        l.refill(pl);
        *slot = l.sym(&table, (TABLE_SIZE - 1) as u64).ok_or(Fail::Invalid)?;
    }
    Ok(())
}

/// Stream storage, laid out like the decoder budget.
pub(crate) struct Bufs {
    a: Box<[u8; ARENA]>,
}

impl Bufs {
    fn new() -> Bufs {
        Bufs { a: vec![0; ARENA].into_boxed_slice().try_into().unwrap() }
    }
}

#[inline(always)]
fn read_extra(ex: &[u8], p: &mut usize) -> R<u32> {
    let Some(&b) = ex.get(*p) else { return Err(Fail::Invalid) };
    *p += 1;
    if b != 0xFF {
        return Ok(b as u32);
    }
    let Some(v) = ex.get(*p..*p + 4) else { return Err(Fail::Invalid) };
    *p += 4;
    Ok(u32::from_le_bytes(v.try_into().unwrap()))
}

/// Where each stream sits in the arena.
#[derive(Clone, Copy)]
struct Layout {
    nl: usize,
    no: usize,
    ne: usize,
    nd: usize,
    ops: usize,
    ex: usize,
    dists: usize,
    dvals: usize,
}

#[allow(clippy::too_many_arguments)]
fn decode_compressed_block(
    dst: &mut [u8],
    dst_start: usize,
    usize_: usize,
    pl: &[u8],
    s1: usize,
    s2: usize,
    nd_hi: usize,
    reps: &mut [u32; 4],
    bufs: &mut Bufs,
) -> R {
    if s2 < 9 || s1 < 9 {
        return Err(Fail::Invalid);
    }
    let e = s2 - 9;
    let r = s1 - 9;
    if r > e {
        return Err(Fail::Invalid);
    }
    let f = &pl[e..e + 9];
    let modes = ld16(f, 0) as u32;
    let (nl, no, ne) = (ld16(f, 6) as usize, ld16(f, 2) as usize, ld16(f, 4) as usize);
    // The low byte of the distance count ends the payload; the high byte follows it.
    let nd = f[8] as usize | nd_hi << 8;
    if r32(nl) + r32(no) + r32(ne) + r32(nd) + r32(4 * nd) > BUDGET {
        return Err(Fail::Invalid);
    }
    let ops = r32(nl);
    let ex = ops + r32(no);
    let dists = ex + r32(ne);
    let lay = Layout { nl, no, ne, nd, ops, ex, dists, dvals: dists + r32(nd) };
    let mut m = [0u32; 4];
    for (i, mi) in m.iter_mut().enumerate() {
        *mi = (modes >> (3 * i)) & 7;
        if *mi > 2 {
            return Err(Fail::Invalid);
        }
    }

    let mut lanes = [Lane::default(); LANES];
    let have_lanes = r < e;
    if have_lanes {
        let w = (pl[e - 1] >> 3) as u32;
        let tlen = 4usize.max((7 * w as usize + 5).div_ceil(8));
        if e < r + tlen {
            return Err(Fail::Invalid);
        }
        let st = e - tlen;
        let mut t = Lane::new(st, e);
        let mut pos = r;
        for (k, lane) in lanes.iter_mut().enumerate() {
            let sz = if k < 7 {
                t.refill(pl);
                t.read(w) as usize
            } else {
                st - pos
            };
            if sz > st - pos {
                return Err(Fail::Invalid);
            }
            // Sizes only place each lane's start: as Apple's decoder accepts, a
            // lane that reads past its end continues into the bytes after it.
            *lane = Lane::new(pos, e);
            pos += sz;
        }
    }

    let a = &mut *bufs.a;
    let mut raw = 0usize;
    for i in 0..4 {
        let (at, n) = match i {
            0 => (0, nl),
            1 => (ops, no),
            2 => (ex, ne),
            _ => (dists, nd),
        };
        if i == 3 {
            let found = a[ops..ops + no].iter().filter(|&&op| op & 63 >= 32).count();
            if found != nd {
                return Err(Fail::Invalid);
            }
        }
        let buf = &mut a[at..at + n];
        match m[i] {
            0 => {
                if r - raw < n {
                    return Err(Fail::Invalid);
                }
                buf.copy_from_slice(&pl[raw..raw + n]);
                raw += n;
            }
            1 => {
                if raw >= r {
                    return Err(Fail::Invalid);
                }
                buf.fill(pl[raw]);
                raw += 1;
            }
            _ => {
                if !have_lanes {
                    return Err(Fail::Invalid);
                }
                read_coded(&mut lanes, pl, buf)?;
            }
        }
    }
    if raw != r {
        return Err(Fail::Invalid);
    }

    far_distances(&mut lanes, pl, have_lanes, a, &lay)?;
    execute(dst, dst_start, usize_, &lay, reps, a)
}

/// Resolves every new distance into the arena's dvals. Far bits follow the
/// coded streams; distance j reads its k bits from lane j % 8. With k = 0 the
/// general formula gives low + 1, so no branch is needed.
fn far_distances(lanes: &mut [Lane; LANES], pl: &[u8], have_lanes: bool, a: &mut [u8], lay: &Layout) -> R {
    let (codes, dv) = a[lay.dists..].split_at_mut(lay.dvals - lay.dists);
    let codes = &codes[..lay.nd];
    let dv = &mut dv[..4 * lay.nd];
    if !have_lanes {
        if codes.iter().any(|&b| b >= 8) {
            return Err(Fail::Invalid);
        }
        for (b, d) in codes.iter().zip(dv.as_chunks_mut::<4>().0) {
            *d = ((b & 7) as u32 + 1).to_le_bytes();
        }
        return Ok(());
    }
    // Apple keeps the low 32 bits; the match checks the result.
    #[inline(always)]
    fn dist(b: u8, v: u64) -> [u8; 4] {
        let a = (1u64 << (b >> 3)) | v;
        (((((a - 1) << 3) | (b & 7) as u64) + 1) as u32).to_le_bytes()
    }
    let end = lanes[0].end;
    let (mut cg, crest) = codes.as_chunks::<8>();
    let (mut dg, drest) = dv.as_chunks_mut::<32>();
    // As in decode_groups: a group reads at most 31 bits per lane.
    while !cg.is_empty() {
        let mut bp = lanes.map(|l| l.bit_pos());
        let lim = 8 * end.saturating_sub(8);
        let safe = bp.iter().map(|&b| if b <= lim { (lim - b) / 31 + 1 } else { 0 }).min().unwrap().min(cg.len());
        let n = safe.max(1);
        let (c_now, c_rest) = cg.split_at(n);
        let (d_now, d_rest) = std::mem::take(&mut dg).split_at_mut(n);
        (cg, dg) = (c_rest, d_rest);
        if safe == 0 {
            let d = d_now[0].as_chunks_mut::<4>().0;
            for k in 0..8 {
                let l = &mut lanes[k];
                l.refill(pl);
                let b = c_now[0][k];
                d[k] = dist(b, l.read((b >> 3) as u32) as u64);
            }
            continue;
        }
        for (c, d) in c_now.iter().zip(d_now.iter_mut()) {
            let d = d.as_chunks_mut::<4>().0;
            for k in 0..8 {
                let kb = (c[k] >> 3) as usize;
                let v = (ld64(pl, bp[k] >> 3) >> (bp[k] & 7)) & ((1u64 << kb) - 1);
                bp[k] += kb;
                d[k] = dist(c[k], v);
            }
        }
        for (l, &b) in lanes.iter_mut().zip(&bp) {
            *l = Lane::at_bit(b, end, pl);
        }
    }
    for (k, (&b, d)) in crest.iter().zip(drest.as_chunks_mut::<4>().0).enumerate() {
        let l = &mut lanes[k];
        l.refill(pl);
        *d = dist(b, l.read((b >> 3) as u32) as u64);
    }
    Ok(())
}

/// Op execution state.
#[derive(Clone, Copy)]
struct St {
    o: usize,
    lit: usize,
    ex: usize,
    dv: usize,
    opi: usize,
    first_bonus: usize,
    reps: [u32; 4],
}

/// Read-only views of one block's streams for execution.
struct View<'a> {
    lits: &'a [u8],
    ops: &'a [u8],
    exb: &'a [u8],
    dvals: &'a [u8],
    oend: usize,
}

/// Rep slot `r`, without indexing so the reps can stay in registers.
#[inline(always)]
fn rep(reps: [u32; 4], r: usize) -> u32 {
    let [r0, r1, r2, r3] = reps;
    let lo = if r & 1 != 0 { r1 } else { r0 };
    let hi = if r & 1 != 0 { r3 } else { r2 };
    if r & 2 != 0 { hi } else { lo }
}

/// Rep slot `r` moves to the front with value `d`; a new distance moves the
/// reps like slot 3.
#[inline(always)]
fn mtf(reps: [u32; 4], r: usize, d: u32) -> [u32; 4] {
    let [r0, r1, r2, r3] = reps;
    [d, if r >= 1 { r0 } else { r1 }, if r >= 2 { r1 } else { r2 }, if r >= 3 { r2 } else { r3 }]
}

/// Copies `ml` match bytes from distance `d` (1 <= d <= o) to `o`, writing
/// up to 31 bytes past `o + ml`, which the caller keeps inside `dst`.
#[inline(always)]
fn copy_match(dst: &mut [u8], o: usize, d: usize, ml: usize) {
    let m = o - d;
    if d >= 16 {
        // Sequential 16-byte copies stay correct for d >= 16. Within a
        // window of length d + 32 the first two need no further checks.
        let w = &mut dst[m..o + 32];
        w.copy_within(..16, d);
        w.copy_within(16..32, d + 16);
        let mut i = 32;
        while i < ml {
            dst.copy_within(m + i..m + i + 16, o + i);
            i += 16;
        }
    } else if d >= 8 {
        let mut i = 0;
        while i < ml {
            dst.copy_within(m + i..m + i + 8, o + i);
            i += 8;
        }
    } else {
        // Spread the period to at least 8 bytes, then copy 8 at a time.
        const INC: [usize; 8] = [0, 1, 2, 1, 0, 4, 4, 4];
        const DEC: [isize; 8] = [0, 0, 0, -1, -4, 1, 2, 3];
        for k in 0..4 {
            dst[o + k] = dst[m + k];
        }
        let s = m + INC[d];
        dst.copy_within(s..s + 4, o + 4);
        let s = s.wrapping_sub(DEC[d] as usize);
        let mut i = 8;
        while i < ml {
            dst.copy_within(s + i - 8..s + i, o + i);
            i += 8;
        }
    }
}

/// Runs one op with every check, including the block-end cases the fast loop
/// leaves out. Returns false when the block's size has been reached.
#[inline(never)]
fn step(dst: &mut [u8], v: &View, mut st: St) -> R<(St, bool)> {
    let wend = dst.len().saturating_sub(32);
    let oend = v.oend;
    let op = v.ops[st.opi] as usize;
    st.opi += 1;
    let lc = op >> 6;
    let mc = op & 63;
    let mut nl = lc;
    if lc == 3 {
        nl = 3 + read_extra(v.exb, &mut st.ex)? as usize;
    }
    nl += st.first_bonus;
    st.first_bonus = 0;
    // Only the literals actually written must exist; the block's size can
    // cut the final run short, but not past r32(lits) + the current op
    // index, which Apple's decoder rejects.
    if st.lit + nl > r32(v.lits.len()) + (st.opi - 1) {
        return Err(Fail::Invalid);
    }
    let take = nl.min(oend - st.o);
    if v.lits.len() - st.lit < take {
        return Err(Fail::Invalid);
    }
    dst[st.o..st.o + take].copy_from_slice(&v.lits[st.lit..st.lit + take]);
    st.lit += take;
    st.o += take;

    let isnew = mc >= 32;
    let d = if isnew {
        let Some(x) = v.dvals.get(st.dv..st.dv + 4) else { return Err(Fail::Invalid) };
        st.dv += 4;
        u32::from_le_bytes(x.try_into().unwrap())
    } else {
        rep(st.reps, mc >> 3)
    };
    let mut ml = if isnew { mc - 30 } else { (mc & 7) + 2 };
    if if isnew { mc == 63 } else { mc & 7 == 7 } {
        ml = (if isnew { 33 } else { 9 }) + read_extra(v.exb, &mut st.ex)? as usize;
    }
    st.reps = mtf(st.reps, if isnew { 3 } else { mc >> 3 }, d);
    if st.o >= oend {
        return Ok((st, false));
    }
    let d = d as usize;
    // A distance that wrapped to 0 is rejected, but only when a match
    // byte is written, as Apple does.
    if d == 0 || d > st.o {
        return Err(Fail::Invalid);
    }
    let o = st.o;
    if o + ml <= wend {
        copy_match(dst, o, d, ml);
        st.o = (o + ml).min(oend);
    } else {
        let ml = ml.min(oend - o);
        for i in 0..ml {
            dst[o + i] = dst[o - d + i];
        }
        st.o += ml;
    }
    Ok((st, true))
}

/// Runs the ops. The block size truncates the final match.
///
/// The fast loop handles ops that fit well inside the block and `dst`, with
/// no 32-bit extras and no stream overrun, reading the extras and the
/// distance speculatively and checking once whether the op qualifies;
/// everything else goes through `step`. Copies run in 8- and 16-byte chunks
/// and may write up to 32 bytes past the op, but never past the end of `dst`.
fn execute(dst: &mut [u8], dst_start: usize, usize_: usize, lay: &Layout, reps: &mut [u32; 4], a: &[u8; ARENA]) -> R {
    let v = View {
        lits: &a[..lay.nl],
        ops: &a[lay.ops..lay.ops + lay.no],
        exb: &a[lay.ex..lay.ex + lay.ne],
        dvals: &a[lay.dvals..lay.dvals + 4 * lay.nd],
        oend: dst_start + usize_,
    };
    let (no, ne, ndv, nl_end) = (lay.no, lay.ne, 4 * lay.nd, lay.nl);
    let limit = v.oend.min(dst.len().saturating_sub(32));
    // The state lives in locals so that it stays in registers; it is packed
    // into an St only to call `step`.
    let mut st = St { o: dst_start, lit: 0, ex: 0, dv: 0, opi: 0, first_bonus: (dst_start == 0) as usize, reps: *reps };
    if st.first_bonus != 0 && no != 0 {
        let (s, more) = step(dst, &v, st)?;
        st = s;
        if !more {
            return finish(st, &v, reps);
        }
    }
    // The fast loop keeps arena positions; St holds stream offsets.
    let (ob, eb, db) = (lay.ops, lay.ex, lay.dvals);
    let (op_end, ex_end, dv_end) = (ob + no, eb + ne, db + ndv);
    let St { mut o, mut lit, ex, dv, opi, reps: mut rp, .. } = st;
    let (mut ex, mut dv, mut opi) = (eb + ex, db + dv, ob + opi);
    loop {
        while opi < op_end {
            let op = a[opi & MASK] as usize;
            let lc = op >> 6;
            let mc = op & 63;
            let e1 = a[ex & MASK] as usize;
            let l3 = lc == 3;
            let nl = if l3 { 3 + e1 } else { lc };
            let ex1 = ex + l3 as usize;
            let isnew = mc >= 32;
            let mext = if isnew { mc == 63 } else { mc & 7 == 7 };
            let e2 = a[ex1 & MASK] as usize;
            let short = if isnew { mc - 30 } else { (mc & 7) + 2 };
            let ml = if mext { (if isnew { 33 } else { 9 }) + e2 } else { short };
            let ex2 = ex1 + mext as usize;
            let dp = dv & MASK;
            let dnew = u32::from_le_bytes(a[dp..dp + 4].try_into().unwrap());
            let r = if isnew { 3 } else { mc >> 3 };
            let d = if isnew { dnew } else { rep(rp, r) } as usize;
            let o2 = o + nl;
            let end = o2 + ml;
            let bad_ext = (l3 & (e1 == 255)) | (mext & (e2 == 255));
            let ok = !bad_ext
                & (ex2 <= ex_end)
                & (dv + 4 * isnew as usize <= dv_end)
                & (lit + nl <= nl_end)
                & (end <= limit)
                & (d.wrapping_sub(1) < o2);
            if !ok {
                break;
            }
            let lp = lit & MASK;
            dst[o..o + 16].copy_from_slice(&a[lp..lp + 16]);
            if nl > 16 {
                let mut i = 16;
                while i < nl {
                    let lp = (lit + i) & MASK;
                    dst[o + i..o + i + 16].copy_from_slice(&a[lp..lp + 16]);
                    i += 16;
                }
            }
            copy_match(dst, o2, d, ml);
            rp = mtf(rp, r, d as u32);
            o = end;
            lit += nl;
            ex = ex2;
            dv += 4 * isnew as usize;
            opi += 1;
        }
        if opi >= op_end || o >= v.oend {
            break;
        }
        let (s, more) = step(dst, &v, St { o, lit, ex: ex - eb, dv: dv - db, opi: opi - ob, first_bonus: 0, reps: rp })?;
        o = s.o;
        lit = s.lit;
        rp = s.reps;
        (ex, dv, opi) = (eb + s.ex, db + s.dv, ob + s.opi);
        if !more {
            break;
        }
    }
    finish(St { o, lit, ex: ex - eb, dv: dv - db, opi: opi - ob, first_bonus: 0, reps: rp }, &v, reps)
}

/// Apple's decoder also rejects blocks with unused stream elements.
fn finish(st: St, v: &View, reps: &mut [u32; 4]) -> R {
    *reps = st.reps;
    if st.o != v.oend || st.opi != v.ops.len() || st.lit != v.lits.len() || st.ex != v.exb.len() || st.dv != v.dvals.len() {
        return Err(Fail::Invalid);
    }
    Ok(())
}

/// Decodes a whole stream into `dst`. Returns (status, bytes of completed blocks).
fn decode(dst: &mut [u8], src: &[u8], bufs: &mut Option<Bufs>) -> (R, usize) {
    let mut sp = 0usize;
    let mut dp = 0usize;
    let mut reps = [1u32; 4];
    while sp < src.len() {
        let btype = src[sp];
        sp += 1;
        match btype {
            0xFF => return (Ok(()), dp),
            0x00 => {
                if src.len() - sp < 4 {
                    break;
                }
                let us = ld32(src, sp) as usize;
                sp += 4;
                if src.len() - sp < us {
                    break;
                }
                if dst.len() - dp < us {
                    return (Err(Fail::TooSmall), dp);
                }
                dst[dp..dp + us].copy_from_slice(&src[sp..sp + us]);
                dp += us;
                sp += us;
            }
            0x01 => {
                if src.len() - sp < 8 {
                    break;
                }
                let us = ld32(src, sp) as usize;
                let s1 = ld16(src, sp + 4) as usize;
                let s2 = ld16(src, sp + 6) as usize;
                sp += 8;
                if src.len() - sp < s2 + 1 || s2 >= us {
                    break;
                }
                if dst.len() - dp < us {
                    return (Err(Fail::TooSmall), dp);
                }
                let b = bufs.get_or_insert_with(Bufs::new);
                let pl = &src[sp..sp + s2];
                if decode_compressed_block(dst, dp, us, pl, s1, s2, src[sp + s2] as usize, &mut reps, b).is_err() {
                    break;
                }
                dp += us;
                sp += s2 + 1;
            }
            _ => break,
        }
    }
    (Err(Fail::Invalid), dp)
}

/// Decompresses `src` into `dst`, returning the bytes written.
pub fn decompress_into(dst: &mut [u8], src: &[u8]) -> Result<usize, Error> {
    Decoder::new().decompress_into(dst, src)
}

/// A decoder whose working buffer is reused across streams.
#[derive(Default)]
pub struct Decoder {
    bufs: Option<Bufs>,
}

impl Decoder {
    pub fn new() -> Decoder {
        Decoder { bufs: None }
    }

    /// Decompresses `src` into `dst`, returning the bytes written.
    pub fn decompress_into(&mut self, dst: &mut [u8], src: &[u8]) -> Result<usize, Error> {
        match decode(dst, src, &mut self.bufs) {
            (Ok(()), n) => Ok(n),
            (Err(Fail::TooSmall), n) => Err(Error::OutputTooSmall { written: n }),
            (Err(Fail::Invalid), _) => Err(Error::InvalidInput),
        }
    }
}

/// The decoded size a stream's block headers declare, checking only the
/// framing.
pub fn decoded_len(src: &[u8]) -> Result<usize, Error> {
    let mut pos = 0;
    let mut total = 0usize;
    while pos < src.len() {
        let btype = src[pos];
        pos += 1;
        let (us, skip) = match btype {
            0xFF => return Ok(total),
            0x00 if src.len() - pos >= 4 => {
                let us = ld32(src, pos) as usize;
                (us, 4 + us)
            }
            0x01 if src.len() - pos >= 8 => (ld32(src, pos) as usize, 8 + ld16(src, pos + 6) as usize + 1),
            _ => return Err(Error::InvalidInput),
        };
        if src.len() - pos < skip {
            return Err(Error::InvalidInput);
        }
        total = total.checked_add(us).ok_or(Error::InvalidInput)?;
        pos += skip;
    }
    Err(Error::InvalidInput)
}

/// Decompresses a whole stream.
pub fn decompress(src: &[u8]) -> Result<Vec<u8>, Error> {
    let mut dst = vec![0u8; decoded_len(src)?];
    let n = decompress_into(&mut dst, src)?;
    dst.truncate(n);
    Ok(dst)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A lane read past its end must report its true bit position, or the
    /// batched readers restart it on real bytes where zeros belong.
    #[test]
    fn bit_pos_counts_reads_past_end() {
        let pl: Vec<u8> = (0..40u8).map(|i| i.wrapping_mul(37) ^ 0x5A).collect();
        let end = 20;
        for skip in 0..200u32 {
            let mut a = Lane::new(3, end);
            let mut left = skip;
            while left > 0 {
                let k = left.min(25);
                a.refill(&pl);
                a.read(k);
                left -= k;
            }
            assert_eq!(a.bit_pos(), 24 + skip as usize);
            let mut b = Lane::at_bit(a.bit_pos(), end, &pl);
            a.refill(&pl);
            b.refill(&pl);
            assert_eq!(a.read(32), b.read(32), "skip={skip}");
        }
    }
}
