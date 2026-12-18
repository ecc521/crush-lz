// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

//! Symbol prices in 1/256 bit, read straight off the adaptive model.

use crate::constants::{LZR_LADDER_MAX, LZR_M};
use crate::grammar::{encode_ladder, lit_lam_context};
use crate::model::Model;

pub(crate) const PRICE_SHIFT: u32 = 8;
/// Price of a symbol the model cannot code; large enough never to win.
pub(crate) const INF: u32 = 1 << 24;

const fn log2_q8(x: u32) -> u32 {
    // floor(log2 x) plus eight fraction bits by repeated squaring.
    let e = 31 - x.leading_zeros();
    let mut m = (x as u64) << (31 - e);
    let mut frac = 0u32;
    let mut i = 0;
    while i < 8 {
        m = (m * m) >> 31;
        frac <<= 1;
        if m >= 1u64 << 32 {
            frac |= 1;
            m >>= 1;
        }
        i += 1;
    }
    (e << 8) | frac
}

const fn build() -> [u32; LZR_M as usize + 2] {
    let mut t = [INF; LZR_M as usize + 2];
    let mut f = 1;
    while f <= LZR_M {
        t[f as usize] = (14 << PRICE_SHIFT) - log2_q8(f);
        f += 1;
    }
    t
}

static FREQ_PRICE: [u32; LZR_M as usize + 2] = build();

#[inline(always)]
pub(crate) fn freq_price(f: u32) -> u32 {
    FREQ_PRICE[f.min(LZR_M + 1) as usize]
}

#[inline(always)]
pub(crate) fn sym_price(cdf: &[u16; 16], s: usize) -> u32 {
    let lo = if s == 0 { 0 } else { (cdf[s - 1] & 0x3FFF) as u32 };
    freq_price((cdf[s] as u32).wrapping_sub(lo))
}

#[inline(always)]
pub(crate) fn bit_price(p: u16, b: u32) -> u32 {
    freq_price(if b != 0 { LZR_M - p as u32 } else { p as u32 })
}

fn ladder_tail(esc10: &[u16; 16], esc14: &[u16; 16], rung2: &[u16; 16], v: u32) -> u32 {
    let l = encode_ladder(v);
    if !l.split {
        0
    } else if l.hi == 10 {
        sym_price(esc10, l.s2 as usize)
    } else if l.hi <= 13 {
        sym_price(rung2, l.s2 as usize)
    } else {
        sym_price(esc14, (l.hi - 14) as usize) + sym_price(rung2, l.s2 as usize)
    }
}

#[inline(always)]
pub(crate) fn rung1(v: u32) -> usize {
    encode_ladder(v).rung1 as usize
}

const LADDER: usize = LZR_LADDER_MAX as usize + 1;

/// Cached prices for everything except literals, refreshed from the model
/// every so often while parsing.
pub(crate) struct Prices {
    pub is_match: [[[u32; 2]; 4]; 14],
    pub cmd: [[u32; 16]; 14],
    pub mlen1: [[[u32; 16]; 4]; 7],
    pub mtail: [[u32; LADDER]; 4],
    pub rshort: [[u32; 16]; 4],
    pub rlen1: [[u32; 16]; 4],
    pub rtail: [[u32; LADDER]; 4],
    pub dist: [[[u32; 16]; 2]; 7],
}

impl Prices {
    pub fn new() -> Box<Self> {
        Box::new(Self {
            is_match: [[[0; 2]; 4]; 14],
            cmd: [[0; 16]; 14],
            mlen1: [[[0; 16]; 4]; 7],
            mtail: [[0; LADDER]; 4],
            rshort: [[0; 16]; 4],
            rlen1: [[0; 16]; 4],
            rtail: [[0; LADDER]; 4],
            dist: [[[0; 16]; 2]; 7],
        })
    }

    pub fn refresh(&mut self, m: &Model) {
        for s in 0..14 {
            for ps in 0..4 {
                let p = m.is_match[s][ps];
                self.is_match[s][ps] = [bit_price(p, 0), bit_price(p, 1)];
            }
            for (k, v) in self.cmd[s].iter_mut().enumerate() {
                *v = sym_price(&m.cmd[s], k);
            }
        }
        for c in 0..7 {
            for ps in 0..4 {
                for (k, v) in self.mlen1[c][ps].iter_mut().enumerate() {
                    *v = sym_price(&m.mat_len1[c][ps], k);
                }
            }
            for h in 0..2 {
                for (k, v) in self.dist[c][h].iter_mut().enumerate() {
                    *v = sym_price(&m.dist[c][h], k);
                }
            }
        }
        for ps in 0..4 {
            for k in 0..16 {
                self.rshort[ps][k] = sym_price(&m.rep_short_len[ps], k);
                self.rlen1[ps][k] = sym_price(&m.rep_len1[ps], k);
            }
            for v in 0..LADDER {
                self.mtail[ps][v] = ladder_tail(&m.mat_len_esc10, &m.mat_len_esc14, &m.mat_len2[ps], v as u32);
                self.rtail[ps][v] = ladder_tail(&m.rep_len_esc10, &m.rep_len_esc14, &m.rep_len2[ps], v as u32);
            }
        }
    }

    /// Length part of a fresh match of `len` (>= 2) in distance class `cls`.
    #[inline(always)]
    pub fn match_len(&self, cls: usize, ps: usize, len: usize) -> u32 {
        let v = len - 2;
        self.mlen1[cls][ps][rung1(v as u32)] + self.mtail[ps][v]
    }

    /// Length part of a rep match of `len` (>= 2).
    #[inline(always)]
    pub fn rep_len(&self, ps: usize, len: usize) -> u32 {
        if len <= 17 {
            self.rshort[ps][len - 2]
        } else {
            let v = len - 18;
            self.rlen1[ps][rung1(v as u32)] + self.rtail[ps][v]
        }
    }
}

/// Price of the literal at `pos`, flag included, coded in `state` with
/// `rep0` as the match distance.
#[inline(always)]
pub(crate) fn literal(m: &Model, pr: &Prices, src: &[u8], pos: usize, state: usize, rep0: usize) -> u32 {
    let ps = pos & 3;
    let t2 = (src[pos - 1] >> 6) as usize;
    let b = src[pos] as usize;
    let (hi, lo) = (b >> 4, b & 15);
    let lam = lit_lam_context(state);
    let p = pr.is_match[state][ps][1];
    if lam <= 2 {
        let mb = src[pos - rep0] as usize;
        let h = sym_price(&m.lam_hi[lam][t2][mb >> 4], hi);
        if hi == mb >> 4 {
            p + h + sym_price(&m.lam_lo[lam][mb & 15], lo)
        } else {
            p + h + sym_price(&m.lit_lo[ps][t2][hi], lo)
        }
    } else {
        p + sym_price(&m.lit_hi[ps][t2], hi) + sym_price(&m.lit_lo[ps][t2][hi], lo)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn freq_prices() {
        assert_eq!(freq_price(LZR_M), 0);
        assert_eq!(freq_price(LZR_M / 2), 256);
        assert_eq!(freq_price(1), 14 * 256);
        assert_eq!(freq_price(0), INF);
        assert_eq!(freq_price(LZR_M + 5), INF);
        assert!((freq_price(LZR_M / 3) as i32 - 406).abs() <= 1);
    }
}
