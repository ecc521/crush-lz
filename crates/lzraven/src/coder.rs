// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

//! Forward half of the encoder: applies parse decisions to the model and
//! records each coded symbol, which `finish` then rANS-codes backward.

use crate::cdf::{cdf_interval, cdf_update};
use crate::constants::{LZR_LIT_ROW, LZR_M};
use crate::grammar::{encode_dist, encode_ladder, exp, lit_lam_context, next_state};
use crate::model::Model;
use crate::rans::{RansEncoder, bit_apply};

const BYPASS: u32 = 0x8000_0000;

/// One recorded symbol: slot in bits 28..31, then either `freq - 1` and
/// `cum` (14 bits each), or a bypass marker preceded by its value.
#[derive(Default)]
pub(crate) struct Rec {
    pub v: Vec<u32>,
    pub next: u32,
    pub err: bool,
}

impl Rec {
    #[inline(always)]
    fn slot(&mut self) -> u32 {
        let s = self.next & 7;
        self.next = self.next.wrapping_add(1);
        s << 28
    }

    #[inline(always)]
    fn sym<const RATE: u32>(&mut self, cdf: &mut [u16; 16], s: usize) {
        let slot = self.slot();
        let (cum, freq) = cdf_interval(cdf, s);
        if freq == 0 || freq > LZR_M {
            self.err = true;
            return;
        }
        cdf_update::<RATE>(cdf, s);
        self.v.push(slot | ((freq - 1) << 14) | cum);
    }

    #[inline(always)]
    fn bit(&mut self, p: &mut u16, b: u32) {
        let slot = self.slot();
        let (cum, freq) = bit_apply(std::slice::from_mut(p), 0, b);
        self.v.push(slot | ((freq - 1) << 14) | cum);
    }

    #[inline(always)]
    pub fn bypass(&mut self, n: u32, v: u32) {
        let slot = self.slot();
        self.v.push(v);
        self.v.push(BYPASS | slot | n);
    }

    fn ladder(&mut self, rung1: &mut [u16; 16], esc10: &mut [u16; 16], esc14: &mut [u16; 16], rung2: &mut [u16; 16], v: u32) {
        let l = encode_ladder(v);
        self.sym::<6>(rung1, l.rung1 as usize);
        if !l.split {
            return;
        }
        if l.hi == 10 {
            self.sym::<6>(esc10, l.s2 as usize);
        } else if l.hi <= 13 {
            self.sym::<6>(rung2, l.s2 as usize);
        } else {
            self.sym::<6>(esc14, (l.hi - 14) as usize);
            self.sym::<6>(rung2, l.s2 as usize);
        }
    }
}

pub(crate) struct Coder {
    pub m: Model,
    pub rec: Rec,
}

impl Coder {
    pub fn new() -> Self {
        Self { m: Model::new(), rec: Rec::default() }
    }

    pub fn lit(&mut self, src: &[u8], pos: usize) {
        let m = &mut self.m;
        let state = m.state as usize;
        let ps = pos & 3;
        let t2 = (src[pos - 1] >> 6) as usize;
        let b = src[pos] as usize;
        let (hi, lo) = (b >> 4, b & 15);
        let lam = lit_lam_context(state);
        self.rec.bit(&mut m.is_match[state][ps], 1);
        if lam <= 2 {
            let mb = src[pos - m.reps[0] as usize] as usize;
            self.rec.sym::<6>(&mut m.lam_hi[lam][t2][mb >> 4], hi);
            if hi == mb >> 4 {
                self.rec.sym::<6>(&mut m.lam_lo[lam][mb & 15], lo);
            } else {
                self.rec.sym::<7>(&mut m.lit_lo[ps][t2][hi], lo);
            }
        } else {
            self.rec.sym::<7>(&mut m.lit_hi[ps][t2], hi);
            self.rec.sym::<7>(&mut m.lit_lo[ps][t2][hi], lo);
        }
        m.state = LZR_LIT_ROW[state];
    }

    pub fn mat(&mut self, pos: usize, len: usize, dist: u32) {
        let m = &mut self.m;
        let state = m.state as usize;
        let ps = pos & 3;
        let d = encode_dist(dist);
        self.rec.bit(&mut m.is_match[state][ps], 0);
        self.rec.sym::<6>(&mut m.cmd[state], d.cls);
        self.rec.ladder(
            &mut m.mat_len1[d.cls][ps],
            &mut m.mat_len_esc10,
            &mut m.mat_len_esc14,
            &mut m.mat_len2[ps],
            (len - 2) as u32,
        );
        self.rec.sym::<7>(&mut m.dist[d.cls][0], d.d1 as usize);
        self.rec.sym::<7>(&mut m.dist[d.cls][1], d.d2 as usize);
        if d.cls != 0 {
            self.rec.bypass(d.nbits, d.extra);
        }
        m.reps = [dist, m.reps[0], m.reps[1], m.reps[2]];
        m.state = next_state(d.cls, state);
    }

    /// A rep match from `slot`; `len == 1` is the short rep of slot 0.
    pub fn rep(&mut self, pos: usize, len: usize, slot: usize) {
        let m = &mut self.m;
        let state = m.state as usize;
        let ps = pos & 3;
        self.rec.bit(&mut m.is_match[state][ps], 0);
        let cmd = if len == 1 {
            debug_assert_eq!(slot, 0);
            7
        } else if len <= 17 {
            8 + slot
        } else {
            12 + slot
        };
        self.rec.sym::<6>(&mut m.cmd[state], cmd);
        if cmd >= 12 {
            self.rec.ladder(
                &mut m.rep_len1[ps],
                &mut m.rep_len_esc10,
                &mut m.rep_len_esc14,
                &mut m.rep_len2[ps],
                (len - 18) as u32,
            );
        } else if cmd >= 8 {
            self.rec.sym::<6>(&mut m.rep_short_len[ps], len - 2);
        }
        let d = m.reps[slot];
        m.reps.copy_within(0..slot, 1);
        m.reps[0] = d;
        m.state = next_state(cmd, state);
    }
}

/// rANS-codes the recorded symbols into the end of `w`, followed by the
/// block-size prefix and the seven state headers. Returns the word count.
pub(crate) fn finish(w: &mut [u8], rec: &[u32], tail: &[u8; 32], len_raw: u32, len_k: u32) -> Option<usize> {
    let mut e = RansEncoder::new(w, tail);
    let words = e.wi;
    let mut j = rec.len();
    while j > 0 {
        j -= 1;
        let v = rec[j];
        let slot = ((v >> 28) & 7) as usize;
        if (v & BYPASS) != 0 {
            j -= 1;
            e.bypass(slot, v & 0x3F, rec[j]);
        } else {
            e.sym(slot, v & 0x3FFF, ((v >> 14) & 0x3FFF) + 1);
        }
        if e.err {
            return None;
        }
    }
    if len_k != 0 {
        e.bypass(1, len_k, len_raw);
    }
    e.bypass(0, 5, len_k);
    for i in (1..8).rev() {
        let x = e.st[i];
        if (x >> 32) == 0 {
            return None;
        }
        let k = exp(x >> 32);
        if k != 0 {
            e.bypass(0, k, ((x >> 32) - (1u64 << k)) as u32);
        }
        e.bypass(0, 5, k);
        e.bypass(0, 32, x as u32);
    }
    e.word(e.st[0] as u32);
    e.word((e.st[0] >> 32) as u32);
    if e.err { None } else { Some(words - e.wi) }
}
