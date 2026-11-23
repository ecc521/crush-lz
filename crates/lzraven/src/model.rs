// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

use crate::constants::{LZR_LIT_STATE_COUNT, LZR_MAT_STATE_COUNT};

fn uniform() -> [u16; 16] {
    core::array::from_fn(|k| (1024 * (k + 1)) as u16)
}

fn from_counts(counts: &[u8; 16]) -> [u16; 16] {
    let mut acc = 0u32;
    core::array::from_fn(|k| {
        acc += counts[k] as u32;
        (acc * 256) as u16
    })
}

#[derive(Clone)]
pub(crate) struct Model {
    /// Indexed by state (14 used; padded so a masked index needs no check).
    pub is_match: [[u16; 4]; 16],
    pub cmd: [[u16; 16]; 16],
    pub lam_hi: [[[[u16; 16]; 16]; 4]; 3],
    pub lam_lo: [[[u16; 16]; 16]; 3],
    pub lit_hi: [[[u16; 16]; 4]; 4],
    pub lit_lo: [[[[u16; 16]; 16]; 4]; 4],
    pub rep_short_len: [[u16; 16]; 4],
    pub rep_len1: [[u16; 16]; 4],
    pub rep_len2: [[u16; 16]; 4],
    pub rep_len_esc10: [u16; 16],
    pub rep_len_esc14: [u16; 16],
    pub mat_len1: [[[u16; 16]; 4]; 7],
    pub mat_len2: [[u16; 16]; 4],
    pub mat_len_esc10: [u16; 16],
    pub mat_len_esc14: [u16; 16],
    pub dist: [[[u16; 16]; 2]; 7],
    pub reps: [u32; 4],
    pub prev_len: u32,
    pub state: u8,
}

impl Model {
    pub fn new() -> Self {
        let u = uniform();
        Self {
            is_match: [[8192; 4]; 16],
            cmd: core::array::from_fn(|s| {
                from_counts(if s <= 8 { &LZR_LIT_STATE_COUNT } else { &LZR_MAT_STATE_COUNT })
            }),
            lam_hi: [[[u; 16]; 4]; 3],
            lam_lo: [[u; 16]; 3],
            lit_hi: [[u; 4]; 4],
            lit_lo: [[[u; 16]; 4]; 4],
            rep_short_len: [u; 4],
            rep_len1: [u; 4],
            rep_len2: [u; 4],
            rep_len_esc10: u,
            rep_len_esc14: u,
            mat_len1: [[u; 4]; 7],
            mat_len2: [u; 4],
            mat_len_esc10: u,
            mat_len_esc14: u,
            dist: [[u; 2]; 7],
            reps: [1; 4],
            prev_len: 0,
            state: 0,
        }
    }
}

impl Default for Model {
    fn default() -> Self {
        Self::new()
    }
}
