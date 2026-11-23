// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

//! Adaptive 16-symbol CDFs. Entry `k` holds the cumulative frequency of
//! symbols `0..=k` out of 2^14; the last entry is above 2^14 so that every
//! symbol keeps a floor frequency of 32.

use crate::constants::{LZR_HI_TARGET, LZR_LO_TARGET};

/// Low edge and width of symbol `s`.
#[inline(always)]
pub(crate) fn cdf_interval(cdf: &[u16; 16], s: usize) -> (u32, u32) {
    let lo = if s == 0 { 0 } else { (cdf[s - 1] & 0x3FFF) as u32 };
    (lo, (cdf[s] as u32).wrapping_sub(lo))
}

/// Decodes the symbol whose interval holds `x` and adapts the CDF, returning
/// the symbol and its interval. Entries `<= x` are exactly those below the
/// symbol, so the update needs only `x`.
#[inline(always)]
pub(crate) fn cdf_decode<const RATE: u32>(cdf: &mut [u16; 16], x: u32) -> (usize, u64, u64) {
    let x = x as i16;
    let mut n = 16i16;
    for &c in cdf.iter() {
        n += x.wrapping_sub(c as i16) >> 15;
    }
    // The top entry always exceeds x, so the symbol is at most 15.
    let k = n as usize & 15;
    let lo = (cdf[(k + 15) & 15] & 0x3FFF) as u64 & 0u64.wrapping_sub((k != 0) as u64);
    let f = (cdf[k] as u64).wrapping_sub(lo);
    let hi = &LZR_HI_TARGET[(RATE - 6) as usize];
    for j in 0..16 {
        let c = cdf[j];
        let above = (x.wrapping_sub(c as i16) >> 15) as u16;
        let t = (hi[j] & above) | (LZR_LO_TARGET[j] & !above);
        cdf[j] = c.wrapping_add((t.wrapping_sub(c) as i16 >> RATE) as u16);
    }
    (k, lo, f)
}

/// Moves every entry toward its target after coding symbol `s`: the low
/// target below `s`, the high one from `s` up.
#[inline(always)]
pub(crate) fn cdf_update<const RATE: u32>(cdf: &mut [u16; 16], s: usize) {
    let hi = &LZR_HI_TARGET[(RATE - 6) as usize];
    for j in 0..16 {
        let t = if j < s { LZR_LO_TARGET[j] } else { hi[j] };
        let c = cdf[j] as i16;
        cdf[j] = c.wrapping_add((t as i16).wrapping_sub(c) >> RATE) as u16;
    }
}
