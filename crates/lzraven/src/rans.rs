// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

//! Eight interleaved 64-bit rANS states over 32-bit words, 14-bit
//! probabilities. Symbols take the states round robin.

use crate::constants::LZR_M;

#[inline(always)]
pub(crate) fn rd32(p: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([p[at], p[at + 1], p[at + 2], p[at + 3]])
}

#[inline(always)]
pub(crate) fn wr32(p: &mut [u8], at: usize, v: u32) {
    p[at..at + 4].copy_from_slice(&v.to_le_bytes());
}

/// Writes words from the end of `w` toward its start.
pub(crate) struct RansEncoder<'a> {
    pub st: [u64; 8],
    w: &'a mut [u8],
    pub wi: usize,
    pub err: bool,
}

impl<'a> RansEncoder<'a> {
    pub fn new(w: &'a mut [u8], tail: &[u8; 32]) -> Self {
        let mut st = [0u64; 8];
        for (i, s) in st.iter_mut().enumerate() {
            *s = (1u64 << 32) | rd32(tail, 4 * i) as u64;
        }
        let wi = w.len() / 4;
        Self { st, w, wi, err: false }
    }

    #[inline(always)]
    pub fn word(&mut self, v: u32) {
        if self.wi == 0 {
            self.err = true;
            return;
        }
        self.wi -= 1;
        wr32(self.w, 4 * self.wi, v);
    }

    #[inline(always)]
    pub fn sym(&mut self, slot: usize, cum: u32, freq: u32) {
        let mut x = self.st[slot];
        if (x >> 50) >= freq as u64 {
            self.word(x as u32);
            x >>= 32;
        }
        let f = freq as u64;
        self.st[slot] = ((x / f) << 14) + (x % f) + cum as u64;
    }

    #[inline(always)]
    pub fn bypass(&mut self, slot: usize, n: u32, v: u32) {
        debug_assert!((1..=32).contains(&n));
        let mut x = self.st[slot];
        if (x >> (64 - n)) != 0 {
            self.word(x as u32);
            x >>= 32;
        }
        self.st[slot] = (x << n) | v as u64;
    }
}

/// Updates an adaptive bit and returns the coded bit's `(cum, freq)`.
#[inline(always)]
pub(crate) fn bit_apply(probs: &mut [u16], k: usize, b: u32) -> (u32, u32) {
    let p = probs[k] as u32;
    if b == 0 {
        probs[k] = (p + ((LZR_M - p) >> 5)) as u16;
        (0, p)
    } else {
        probs[k] = (p - (p >> 5)) as u16;
        (p, LZR_M - p)
    }
}
