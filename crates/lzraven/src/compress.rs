// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

use crate::bcj;
use crate::coder::{Coder, finish};
use crate::constants::{LZR_TAIL, LZRAVEN_BLOCK_SIZE, LZRAVEN_MAGIC, LZRAVEN_MAX_BLOCKS};
use crate::error::Error;
use crate::grammar::exp;
use crate::lazy::Lazy;
use crate::matchfind::{BinTree, HashChain};
use crate::opt::Optimal;
use crate::params::{Level, Params, Strategy};
use crate::rans::wr32;

enum Parser {
    Lazy(Lazy),
    Chain(Optimal<HashChain>),
    Tree(Optimal<BinTree>),
}

impl Parser {
    fn skip(&mut self, src: &[u8], pos: usize) {
        match self {
            Parser::Lazy(_) => {}
            Parser::Chain(o) => o.skip(src, pos),
            Parser::Tree(o) => o.skip(src, pos),
        }
    }

    fn parse(&mut self, c: &mut Coder, src: &[u8], pos: usize, end: usize) {
        match self {
            Parser::Lazy(l) => l.parse(c, src, pos, end),
            Parser::Chain(o) => o.parse(c, src, pos, end),
            Parser::Tree(o) => o.parse(c, src, pos, end),
        }
    }

    fn model_reset(&mut self) {
        match self {
            Parser::Lazy(_) => {}
            Parser::Chain(o) => o.model_reset(),
            Parser::Tree(o) => o.model_reset(),
        }
    }
}

/// Counts how often a branch target repeats one seen recently, before and
/// after converting it to an absolute address. A filter pays off when the
/// absolute form repeats more.
#[derive(Default)]
struct Repeats {
    raw: Vec<u32>,
    abs: Vec<u32>,
    gain: i64,
    seen: usize,
}

impl Repeats {
    fn new() -> Self {
        Self { raw: vec![u32::MAX; 1 << 12], abs: vec![u32::MAX; 1 << 12], gain: 0, seen: 0 }
    }

    fn add(&mut self, raw: u32, abs: u32) {
        let h = |v: u32| (v.wrapping_mul(0x9E37_79B1) >> 20) as usize;
        let (hr, ha) = (h(raw), h(abs));
        self.gain += (self.abs[ha] == abs) as i64 - (self.raw[hr] == raw) as i64;
        self.raw[hr] = raw;
        self.abs[ha] = abs;
        self.seen += 1;
    }
}

/// Picks a branch filter for the block at `base`: flag bit 2 (ARM64, word
/// phase in bits 10..11), bit 4 (x86), or 0.
fn choose_filter(block: &[u8], base: usize) -> u16 {
    if block.len() < 4096 {
        return 0;
    }
    let rd = |i: usize| u32::from_le_bytes([block[i], block[i + 1], block[i + 2], block[i + 3]]);
    let mut best = (0i64, 0u16);
    for phase in 0..4 {
        let mut r = Repeats::new();
        let mut i = phase;
        while i + 4 <= block.len() {
            let w = rd(i);
            let at = (base + i) as u32;
            if (w >> 26) == 0x25 {
                r.add(w & 0x03FF_FFFF, w.wrapping_add(at >> 2) & 0x03FF_FFFF);
            } else if (w & 0x9F00_0000) == 0x9000_0000 {
                let imm = ((w >> 5) & 0x7FFFF) << 2 | ((w >> 29) & 3);
                r.add(imm, imm.wrapping_add(at >> 12) & 0x1F_FFFF);
            }
            i += 4;
        }
        if r.gain > best.0 {
            best = (r.gain, 2 | (phase as u16) << 10);
        }
    }
    let mut r = Repeats::new();
    let mut i = 0;
    while i + 5 <= block.len() {
        if block[i] & 0xFE == 0xE8 && (block[i + 4] == 0 || block[i + 4] == 0xFF) {
            let rel = rd(i + 1);
            r.add(rel, rel.wrapping_add((base + i + 1) as u32));
            i += 5;
        } else {
            i += 1;
        }
    }
    if r.gain > best.0 {
        best = (r.gain, 4);
    }
    if best.0 >= (block.len() as i64 / 2048).max(16) { best.1 } else { 0 }
}

pub fn compress_bound(src_len: usize) -> usize {
    12 + src_len.div_ceil(LZRAVEN_BLOCK_SIZE) * 4 + src_len
}

pub fn compress_into(dst: &mut [u8], src: &[u8], level: Level) -> Result<usize, Error> {
    let params = Params::for_level(level)?;
    if dst.len() < compress_bound(src.len()) {
        return Err(Error::OutputTooSmall);
    }
    if src.len().div_ceil(LZRAVEN_BLOCK_SIZE) > LZRAVEN_MAX_BLOCKS {
        return Err(Error::TooManyBlocks);
    }

    wr32(dst, 0, LZRAVEN_MAGIC);
    // Smallest dictionary-size code covering the input.
    let dict = (0..64u32).find(|&i| ((4 + (i & 3) as u64) << (14 + (i >> 2))) >= src.len() as u64).unwrap_or(63);
    wr32(dst, 4, dict << 26);
    let mut hdr = 8;

    // Filters run up front so the match finder only ever sees final bytes.
    let mut work = src.to_vec();
    let flags: Vec<u16> = work
        .chunks_mut(LZRAVEN_BLOCK_SIZE)
        .enumerate()
        .map(|(k, b)| {
            let base = k * LZRAVEN_BLOCK_SIZE;
            let f = choose_filter(b, base);
            if f & 2 != 0 {
                bcj::arm64(b, (f >> 10) as usize & 3, base as u64, true);
            } else if f & 4 != 0 {
                bcj::x86(b, base as u64, true);
            }
            f
        })
        .collect();

    let n = src.len();
    let window = params.window as usize;
    let nice = (params.nice as usize).clamp(8, 273);
    let mut parser = match params.strategy {
        Strategy::Lazy => Parser::Lazy(Lazy::new(n, window, params.depth, nice)),
        Strategy::Chain => Parser::Chain(Optimal::new(HashChain::new(n, window, params.depth, nice), params.combos)),
        Strategy::Tree => Parser::Tree(Optimal::new(BinTree::new(n, window, params.depth, nice), params.combos)),
    };
    let mut c = Coder::new();
    let mut words = Vec::new();

    for (k, &fl) in flags.iter().enumerate() {
        let off = k * LZRAVEN_BLOCK_SIZE;
        let size = (n - off).min(LZRAVEN_BLOCK_SIZE);
        let mut coded = None;
        if size >= 2 * LZR_TAIL {
            let checkpoint = c.m.clone();
            let delta = (size as u32).wrapping_sub(c.m.prev_len);
            let value = (delta << 1) ^ ((delta as i32 >> 31) as u32);
            let len_k = if value != 0 { exp(value as u64 + 1) } else { 0 };
            let len_raw = if len_k != 0 { value - ((1 << len_k) - 1) } else { 0 };
            c.m.prev_len = size as u32;
            c.rec.v.clear();
            c.rec.err = false;
            c.rec.next = if len_k != 0 { 2 } else { 1 };

            let mut start = off;
            if off == 0 {
                c.rec.bypass(8, work[0] as u32);
                parser.skip(&work, 0);
                start = 1;
            }
            let coded_end = off + size - LZR_TAIL;
            parser.parse(&mut c, &work, start, coded_end);
            for p in coded_end..off + size {
                parser.skip(&work, p);
            }

            let tail: [u8; 32] = work[coded_end..off + size].try_into().unwrap();
            words.resize((size + size / 4 + 1024) & !3, 0);
            let nw = if c.rec.err { None } else { finish(&mut words, &c.rec.v, &tail, len_raw, len_k) };
            match nw {
                // A filtered block stays coded, since a stored block holds raw bytes.
                Some(nw) if nw * 4 < size || fl != 0 => coded = Some(nw * 4),
                _ => {
                    assert!(fl == 0, "filtered block failed to code");
                    c.m = checkpoint;
                    parser.model_reset();
                }
            }
        } else {
            for p in off..off + size {
                parser.skip(&work, p);
            }
        }

        match coded {
            Some(csize) => {
                if hdr + 4 + csize + 4 > dst.len() {
                    return Err(Error::OutputTooSmall);
                }
                wr32(dst, hdr, ((csize as u32) << 12) | fl as u32);
                dst[hdr + 4..hdr + 4 + csize].copy_from_slice(&words[words.len() - csize..]);
                hdr += 4 + csize;
            }
            None => {
                wr32(dst, hdr, ((size as u32) << 12) | 1);
                dst[hdr + 4..hdr + 4 + size].copy_from_slice(&src[off..off + size]);
                hdr += 4 + size;
            }
        }
    }

    wr32(dst, hdr, 0);
    Ok(hdr + 4)
}

pub fn compress(src: &[u8], level: Level) -> Result<Vec<u8>, Error> {
    let mut dst = vec![0u8; compress_bound(src.len())];
    let n = compress_into(&mut dst, src, level)?;
    dst.truncate(n);
    Ok(dst)
}
