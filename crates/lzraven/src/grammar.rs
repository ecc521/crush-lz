// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

use crate::constants::{LZR_LADDER_MAX, LZR_LIT_LAM_CTX, LZR_LIT_ROW};

#[inline(always)]
pub(crate) fn lit_lam_context(state: usize) -> usize {
    LZR_LIT_LAM_CTX[state] as usize
}

#[inline(always)]
pub(crate) fn next_state(cmd: usize, state: usize) -> u8 {
    if cmd == 16 {
        LZR_LIT_ROW[state]
    } else if cmd <= 6 {
        if state <= 8 { 11 } else { 13 }
    } else if cmd == 7 {
        if state <= 8 { 9 } else { 12 }
    } else {
        if state <= 8 { 10 } else { 12 }
    }
}

#[derive(Clone, Copy, Default)]
pub(crate) struct LadderCode {
    pub rung1: u32,
    pub hi: u32,
    pub s2: u32,
    pub split: bool,
}

#[inline(always)]
pub(crate) fn encode_ladder(v: u32) -> LadderCode {
    if v <= 9 {
        return LadderCode {
            rung1: v,
            hi: 0,
            s2: 0,
            split: false,
        };
    }
    if v >= LZR_LADDER_MAX {
        return LadderCode {
            rung1: 15,
            hi: 0,
            s2: 0,
            split: false,
        };
    }
    let hi = (v + 150) >> 4;
    let s2 = (v + 150) & 15;
    let rung1 = if hi <= 13 { hi } else { 14 };
    LadderCode {
        rung1,
        hi,
        s2,
        split: true,
    }
}

#[inline(always)]
pub(crate) fn exp(v: u64) -> u32 {
    if v <= 1 {
        0
    } else {
        63 - v.leading_zeros()
    }
}

#[derive(Clone, Copy, Default)]
pub(crate) struct DistCode {
    pub cls: usize,
    pub d1: u32,
    pub d2: u32,
    pub nbits: u32,
    pub extra: u32,
}

#[inline(always)]
pub(crate) fn encode_dist(dist: u32) -> DistCode {
    let u = dist - 1;
    if u < 256 {
        DistCode {
            cls: 0,
            d1: u >> 4,
            d2: u & 15,
            nbits: 0,
            extra: 0,
        }
    } else {
        let kk = exp(u as u64) - 4;
        let cls = (kk >> 2) as usize;
        let d1 = ((kk & 3) << 2) | ((u >> (kk + 2)) & 3);
        let d2 = u & 15;
        let nbits = kk - 2;
        let extra = (u >> 4) & ((1 << (kk - 2)) - 1);
        DistCode {
            cls,
            d1,
            d2,
            nbits,
            extra,
        }
    }
}
