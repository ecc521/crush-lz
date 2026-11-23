// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

use crate::bcj;
use crate::cdf::cdf_decode;
use crate::constants::{LZR_LADDER_MAX, LZR_LIT_LAM_CTX, LZR_LIT_ROW, LZR_M, LZR_TAIL, LZRAVEN_BLOCK_SIZE, LZRAVEN_MAGIC, LZRAVEN_MAX_BLOCKS};
use crate::error::Error;
use crate::model::Model;
use crate::rans::{rd32, wr32};

/// Copies `len` bytes from `dist` back, where the ranges may overlap. May
/// write up to 15 bytes past `pos + len` while staying inside `dst`; the
/// caller decodes over them later.
#[inline(always)]
fn copy_match(dst: &mut [u8], pos: usize, dist: usize, len: usize) {
    let start = pos - dist;
    if pos + len + 16 <= dst.len() {
        if dist >= 16 {
            let mut k = 0;
            while k < len {
                dst.copy_within(start + k..start + k + 16, pos + k);
                k += 16;
            }
            return;
        }
        if dist >= 8 {
            let mut k = 0;
            while k < len {
                dst.copy_within(start + k..start + k + 8, pos + k);
                k += 8;
            }
            return;
        }
    }
    if len <= 16 {
        for k in 0..len {
            dst[pos + k] = dst[start + k];
        }
        return;
    }
    let mut done = 0;
    while done < len {
        let n = (dist + done).min(len - done);
        dst.copy_within(start..start + n, pos + done);
        done += n;
    }
}

macro_rules! cov {
    ($i:expr) => {
        #[cfg(test)]
        coverage::hit($i);
    };
}

/// `LZR_LIT_ROW` and the 2-bit `LZR_LIT_LAM_CTX` of states 3 and up, packed
/// so a state transition is a shift instead of a load.
const LIT_ROW_PACKED: u64 = {
    let mut v = 0u64;
    let mut s = 0;
    while s < 16 {
        v |= (LZR_LIT_ROW[s] as u64) << (4 * s);
        s += 1;
    }
    v
};
const LAM_PACKED: u64 = {
    let mut v = 0u64;
    let mut s = 3;
    while s < 16 {
        v |= ((LZR_LIT_LAM_CTX[s] & 3) as u64) << (2 * s);
        s += 1;
    }
    v
};

/// Decodes one entropy-coded block into `dst[dst_pos..]`, returning its size.
///
/// The eight rANS states take symbols round robin. Each step refills its
/// state from the next word when the state fell below 2^32; reads past the
/// last word repeat it and are caught by the final word count.
fn decode_block(m: &mut Model, payload: &[u8], words: &mut Vec<u32>, dst: &mut [u8], dst_pos: usize) -> Result<usize, Error> {
    if payload.len() < 8 {
        return Err(Error::Corrupt);
    }
    words.clear();
    words.extend(payload.as_chunks::<4>().0.iter().map(|c| u32::from_le_bytes(*c)));
    let words = &words[..];
    let Some(last) = words.len().checked_sub(1) else { return Err(Error::Corrupt) };
    let mut st = [0u64; 8];
    let mut wpos = 2usize;
    let mut next;

    macro_rules! renorm {
        ($i:expr) => {{
            let s = st[$i];
            let need = (s >> 32 == 0) as usize;
            let w = words[wpos.min(last)] as u64;
            wpos += need;
            (s << ((need as u32) << 5)) | (w & 0u64.wrapping_sub(need as u64))
        }};
    }
    macro_rules! bypass_at {
        ($i:expr, $n:expr) => {{
            let i = $i;
            let s = renorm!(i);
            st[i] = s >> $n;
            s & ((1u64 << $n) - 1)
        }};
    }
    macro_rules! slot {
        () => {{
            let i = next & 7;
            next += 1;
            i
        }};
    }
    macro_rules! bypass {
        ($n:expr) => {
            bypass_at!(slot!(), $n) as u32
        };
    }
    macro_rules! bit {
        ($prob:expr) => {{
            let i = slot!();
            let s = renorm!(i);
            let prob = &mut $prob;
            let x = s & 0x3FFF;
            let p = *prob as u64;
            let one = x >= p;
            let f = if one { LZR_M as u64 - p } else { p };
            let lo = if one { p } else { 0 };
            *prob = if one { p - (p >> 5) } else { p + ((LZR_M as u64 - p) >> 5) } as u16;
            st[i] = f * (s >> 14) + x - lo;
            one
        }};
    }
    macro_rules! sym {
        ($rate:literal, $cdf:expr) => {{
            let i = slot!();
            let s = renorm!(i);
            let cdf: &mut [u16; 16] = &mut $cdf;
            let x = s & 0x3FFF;
            let (k, lo, f) = cdf_decode::<$rate>(cdf, x as u32);
            st[i] = f.wrapping_mul(s >> 14).wrapping_add(x).wrapping_sub(lo);
            k
        }};
    }
    macro_rules! ladder {
        ($cov:expr, $rung1:expr, $esc10:expr, $esc14:expr, $rung2:expr) => {{
            let s1 = sym!(6, $rung1);
            cov!($cov + s1);
            if s1 <= 9 {
                s1
            } else if s1 == 15 {
                LZR_LADDER_MAX as usize
            } else {
                let (hi, s2) = match s1 {
                    10 => (10, sym!(6, $esc10)),
                    14 => {
                        let hi = sym!(6, $esc14) + 14;
                        (hi, sym!(6, $rung2))
                    }
                    _ => (s1, sym!(6, $rung2)),
                };
                16 * hi + s2 - 150
            }
        }};
    }

    st[0] = ((words[0] as u64) << 32) | words[1] as u64;
    for i in 1..8 {
        let lo = bypass_at!(0, 32);
        let k = bypass_at!(0, 5) as u32;
        let hi = (1u64 << k) + if k != 0 { bypass_at!(0, k) } else { 0 };
        st[i] = lo | (hi << 32);
    }
    let k = bypass_at!(0, 5) as u32;
    let value = if k != 0 {
        let v = (bypass_at!(1, k) as u32).wrapping_add((1u32 << k) - 1);
        next = 2;
        v
    } else {
        next = 1;
        0
    };
    if wpos > words.len() {
        return Err(Error::Corrupt);
    }
    let delta = (value >> 1) ^ 0u32.wrapping_sub(value & 1);
    let size = m.prev_len.wrapping_add(delta) as usize;
    m.prev_len = size as u32;

    if !(2 * LZR_TAIL..=LZRAVEN_BLOCK_SIZE).contains(&size) {
        return Err(Error::BadFraming);
    }
    if dst_pos + size > dst.len() {
        return Err(Error::OutputTooSmall);
    }

    let coded_end = dst_pos + size - LZR_TAIL;
    let mut pos = dst_pos;
    if pos == 0 {
        dst[0] = bypass!(8) as u8;
        pos = 1;
    }
    let mut state = m.state as usize & 15;
    let mut reps = m.reps;
    let mut prev = dst[pos - 1];

    while pos < coded_end {
        let ps = pos & 3;
        if bit!(m.is_match[state][ps]) {
            let t2 = (prev >> 6) as usize;
            // States 3 and up code against the byte at rep0.
            let b = if state >= 3 {
                let lam = (LAM_PACKED >> (state * 2)) as usize & 3;
                let mb = dst[pos - reps[0] as usize] as usize;
                let hi = sym!(6, m.lam_hi[lam][t2][mb >> 4]);
                let lo = if hi == mb >> 4 {
                    cov!(coverage::LAM_HIT);
                    sym!(6, m.lam_lo[lam][mb & 15])
                } else {
                    cov!(coverage::LAM_MISS);
                    sym!(7, m.lit_lo[ps][t2][hi])
                };
                (hi << 4) | lo
            } else {
                cov!(coverage::PLAIN_LIT);
                let hi = sym!(7, m.lit_hi[ps][t2]);
                let lo = sym!(7, m.lit_lo[ps][t2][hi]);
                (hi << 4) | lo
            };
            prev = b as u8;
            dst[pos] = prev;
            state = (LIT_ROW_PACKED >> (state * 4)) as usize & 15;
            pos += 1;
            continue;
        }

        let lit_prev = state <= 8;
        let cmd = sym!(6, m.cmd[state]);
        cov!(coverage::CMD + cmd);
        let (len, dist) = if cmd <= 6 {
            let len = 2 + ladder!(coverage::MATCH_RUNG, m.mat_len1[cmd][ps], m.mat_len_esc10, m.mat_len_esc14, m.mat_len2[ps]);
            let d1 = sym!(7, m.dist[cmd][0]) as u64;
            let d2 = sym!(7, m.dist[cmd][1]) as u64;
            let dist = if cmd == 0 {
                (d1 << 4) + d2 + 1
            } else {
                let kk = (d1 as u32 >> 2) + 4 * cmd as u32;
                let extra = bypass!(kk - 2) as u64;
                ((4 | (d1 & 3)) << (kk + 2)) + (extra << 4) + d2 + 1
            };
            if dist > pos as u64 {
                return Err(Error::DistanceOutOfRange);
            }
            reps = [dist as u32, reps[0], reps[1], reps[2]];
            state = if lit_prev { 11 } else { 13 };
            (len, dist as usize)
        } else if cmd == 7 {
            state = if lit_prev { 9 } else { 12 };
            (1, reps[0] as usize)
        } else {
            let slot = cmd & 3;
            let d = reps[slot];
            let len = if cmd <= 11 {
                2 + sym!(6, m.rep_short_len[ps])
            } else {
                18 + ladder!(coverage::REP_RUNG, m.rep_len1[ps], m.rep_len_esc10, m.rep_len_esc14, m.rep_len2[ps])
            };
            reps.copy_within(0..slot, 1);
            reps[0] = d;
            state = if lit_prev { 10 } else { 12 };
            (len, d as usize)
        };
        if dist > pos {
            return Err(Error::DistanceOutOfRange);
        }
        if len > coded_end - pos {
            return Err(Error::Corrupt);
        }
        copy_match(dst, pos, dist, len);
        pos += len;
        prev = dst[pos - 1];
    }
    m.state = state as u8;
    m.reps = reps;

    if wpos != words.len() || st.iter().any(|&s| (s >> 32) != 1) {
        return Err(Error::Corrupt);
    }
    for (i, &s) in st.iter().enumerate() {
        wr32(dst, coded_end + 4 * i, s as u32);
    }
    Ok(size)
}

fn check_header(src: &[u8]) -> Result<(), Error> {
    if src.len() < 12 {
        return Err(Error::Truncated);
    }
    if rd32(src, 0) != LZRAVEN_MAGIC {
        return Err(Error::InvalidMagic);
    }
    if (rd32(src, 4) & 0x03FF_FFFF) != 0 {
        return Err(Error::InvalidParams);
    }
    Ok(())
}

/// Where decoded bytes go: a caller's fixed buffer or a growing vector.
trait Sink {
    /// Grows a vector to at least `end` bytes; a fixed buffer stays as is.
    fn grow(&mut self, end: usize);
    fn buf(&mut self) -> &mut [u8];
}

impl Sink for &mut [u8] {
    fn grow(&mut self, _end: usize) {}
    fn buf(&mut self) -> &mut [u8] {
        self
    }
}

impl Sink for Vec<u8> {
    fn grow(&mut self, end: usize) {
        if end > self.len() {
            self.resize(end, 0);
        }
    }
    fn buf(&mut self) -> &mut [u8] {
        self
    }
}

fn decode_stream<S: Sink>(sink: &mut S, src: &[u8]) -> Result<usize, Error> {
    check_header(src)?;
    let mut model = Model::new();
    let mut words = Vec::new();
    let mut block_flags: Vec<u16> = Vec::new();
    let mut out = 0;
    let mut hdr = 8;

    loop {
        if hdr + 4 > src.len() {
            return Err(Error::Truncated);
        }
        let h = rd32(src, hdr);
        if h < 0x1000 {
            break;
        }
        let csize = (h >> 12) as usize;
        let flags = (h & 0xFFF) as u16;
        let pay = hdr + 4;
        if pay + csize > src.len() {
            return Err(Error::Truncated);
        }
        if out % LZRAVEN_BLOCK_SIZE != 0 {
            return Err(Error::BadFraming);
        }
        if block_flags.len() >= LZRAVEN_MAX_BLOCKS {
            return Err(Error::TooManyBlocks);
        }
        block_flags.push(flags);
        cov!(if flags & 1 != 0 {
            coverage::STORED
        } else if flags & 2 != 0 {
            coverage::ARM64
        } else if flags & 4 != 0 {
            coverage::X86
        } else {
            coverage::LEN - 1
        });
        let payload = &src[pay..pay + csize];

        if (flags & 1) != 0 {
            sink.grow(out + csize);
            let dst = sink.buf().get_mut(out..out + csize).ok_or(Error::OutputTooSmall)?;
            dst.copy_from_slice(payload);
            out += csize;
        } else {
            // The block's size is only known once its first symbols decode.
            sink.grow(out + LZRAVEN_BLOCK_SIZE);
            out += decode_block(&mut model, payload, &mut words, sink.buf(), out)?;
        }
        hdr = pay + csize;
    }

    unfilter(sink.buf(), &block_flags, out);
    Ok(out)
}

fn unfilter(dst: &mut [u8], block_flags: &[u16], out: usize) {
    for (k, &fl) in block_flags.iter().enumerate() {
        let base = k * LZRAVEN_BLOCK_SIZE;
        if (fl & 6) == 0 || base >= out || out - base < 64 {
            continue;
        }
        let end = (base + LZRAVEN_BLOCK_SIZE).min(out);
        let chunk = &mut dst[base..end];
        if (fl & 4) != 0 {
            bcj::x86(chunk, base as u64, false);
        }
        if (fl & 2) != 0 {
            bcj::arm64(chunk, ((fl >> 10) & 3) as usize, base as u64, false);
        }
    }
}

/// Decodes `src` into `dst`, returning the decoded length. Bytes of `dst`
/// past that length may be overwritten.
pub fn decompress_into(mut dst: &mut [u8], src: &[u8]) -> Result<usize, Error> {
    decode_stream(&mut dst, src)
}

/// Decodes `src` into a new vector.
pub fn decompress(src: &[u8]) -> Result<Vec<u8>, Error> {
    let mut v = Vec::new();
    let n = decode_stream(&mut v, src)?;
    v.truncate(n);
    Ok(v)
}

/// Grammar paths taken, counted in test builds so the vector test can show
/// what Apple's streams exercise.
#[cfg(test)]
pub(crate) mod coverage {
    use std::cell::RefCell;

    pub const CMD: usize = 0;
    pub const MATCH_RUNG: usize = 16;
    pub const REP_RUNG: usize = 32;
    pub const LAM_HIT: usize = 48;
    pub const LAM_MISS: usize = 49;
    pub const PLAIN_LIT: usize = 50;
    pub const ARM64: usize = 51;
    pub const X86: usize = 52;
    pub const STORED: usize = 53;
    pub const LEN: usize = 54;

    thread_local! {
        pub static HITS: RefCell<[u64; LEN]> = const { RefCell::new([0; LEN]) };
    }

    pub fn hit(i: usize) {
        HITS.with(|h| h.borrow_mut()[i] += 1);
    }
}
