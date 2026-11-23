// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0
//! Encoder entry points and helpers shared by the parsers.

use crate::error::Error;
use crate::params::{Level, Params, Strategy};
use crate::{block, fast, optimal};

/// Prices are in 1/16 bit.
pub(crate) const PRICE_SHIFT: u32 = 4;

/// A parsed sequence: `lits` literals, then a match (len 0 for a trailing
/// literal-only run).
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Seq {
    pub(crate) lits: u32,
    pub(crate) len: u32,
    pub(crate) dist: u32,
}

/// Length of the common prefix of src[a..] and src[b..], with b < end <= len
/// and a < b.
#[inline(always)]
pub(crate) fn match_len(src: &[u8], a: usize, b: usize, end: usize) -> usize {
    let s = b;
    let (mut a, mut b) = (a, b);
    while end - b >= 8 {
        let x = ld64(src, a) ^ ld64(src, b);
        if x != 0 {
            return b - s + (x.trailing_zeros() >> 3) as usize;
        }
        a += 8;
        b += 8;
    }
    while b < end && src[a] == src[b] {
        a += 1;
        b += 1;
    }
    b - s
}

#[inline(always)]
pub(crate) fn ld16(s: &[u8], i: usize) -> u16 {
    u16::from_le_bytes(s[i..i + 2].try_into().unwrap())
}

#[inline(always)]
pub(crate) fn ld32(s: &[u8], i: usize) -> u32 {
    u32::from_le_bytes(s[i..i + 4].try_into().unwrap())
}

#[inline(always)]
pub(crate) fn ld64(s: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(s[i..i + 8].try_into().unwrap())
}

/// Worst-case compressed size for `n` input bytes.
pub fn compress_bound(n: usize) -> usize {
    n + 64
}

/// Compresses `src` at `level`.
pub fn compress(src: &[u8], level: Level) -> Result<Vec<u8>, Error> {
    compress_with(src, &Params::for_level(level))
}

/// Compresses `src` with `params`.
pub fn compress_with(src: &[u8], params: &Params) -> Result<Vec<u8>, Error> {
    let mut dst = vec![0u8; compress_bound(src.len())];
    let n = compress_into_with(&mut dst, src, params)?;
    dst.truncate(n);
    Ok(dst)
}

/// Compresses `src` into `dst`, returning the bytes written.
pub fn compress_into_with(dst: &mut [u8], src: &[u8], params: &Params) -> Result<usize, Error> {
    Encoder::new(params).compress_into(dst, src)
}

/// An encoder whose tables and buffers are reused across inputs, which saves
/// clearing and allocating them for each one. Output does not depend on what
/// was compressed before.
pub struct Encoder {
    params: Params,
    quick: Option<fast::QuickTabs>,
    bufs: Option<block::EncBufs>,
    seqs: Vec<Seq>,
}

impl Encoder {
    pub fn new(params: &Params) -> Encoder {
        Encoder { params: *params, quick: None, bufs: None, seqs: Vec::new() }
    }

    /// Compresses `src` into `dst`, returning the bytes written.
    pub fn compress_into(&mut self, dst: &mut [u8], src: &[u8]) -> Result<usize, Error> {
        let p = &self.params;
        let fail = |dst: &[u8]| if dst.len() < compress_bound(src.len()) { Error::OutputTooSmall { written: 0 } } else { Error::InvalidInput };
        let n = src.len();
        let mut o = block::Out { dst, pos: 0, raw_start: 0, raw_end: 0 };
        if !(16..=0xFFFF_FFF0).contains(&n) {
            o.raw_end = n;
            if !o.flush_raw(src) || o.pos >= o.dst.len() {
                return Err(fail(o.dst));
            }
            o.dst[o.pos] = 0xFF;
            return Ok(o.pos + 1);
        }
        let hb = p.hash_bits.clamp(10, 22);
        let optimal = p.strategy == Strategy::Optimal;
        let depth = (if optimal { p.search_depth } else { p.max_depth }).clamp(1, 1024);
        let nice = if p.lookahead > 8 { p.lookahead.min(4096) } else { 128 };
        let iterations = p.iterations.clamp(1, 8);

        let seqs = &mut self.seqs;
        seqs.clear();
        if optimal {
            let mf = optimal::Mf::new(n, hb, depth, nice);
            optimal::Parser::new(src, mf, iterations, nice).parse(seqs);
        } else if p.strategy == Strategy::Fast {
            let q = fast::Quick { hb, skip: p.lookahead.min(31), lazy: p.search_depth, ins: p.max_depth as usize };
            fast::parse_quick(src, &q, self.quick.get_or_insert_with(Default::default), seqs);
        } else {
            fast::parse_fast(src, hb, true, depth, seqs);
        }
        let bufs = self.bufs.get_or_insert_with(block::EncBufs::new);
        if !block::pack_blocks(&mut o, src, seqs, bufs) || o.pos >= o.dst.len() {
            return Err(fail(o.dst));
        }
        o.dst[o.pos] = 0xFF;
        Ok(o.pos + 1)
    }
}
