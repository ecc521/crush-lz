// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

//! Lazy parse: the longest hash-chain match or the best rep, deferred by
//! one byte when the next position offers a better deal. Decisions compare
//! prices per byte from the live model.

use crate::coder::Coder;
use crate::grammar::{encode_dist, next_state};
use crate::matchfind::{Finder, HashChain, Match, extend};
use crate::opt::{MATCH_MAX, REP_MAX};
use crate::price::{Prices, literal};

pub(crate) struct Lazy {
    mf: HashChain,
    prices: Box<Prices>,
    since_refresh: usize,
}

#[derive(Clone, Copy)]
struct Cand {
    len: usize,
    /// Slot for a rep, or 4 for a fresh match.
    slot: usize,
    dist: u32,
    price: u32,
}

impl Lazy {
    pub fn new(n: usize, window: usize, depth: u32, nice: usize) -> Self {
        Self { mf: HashChain::new(n, window, depth, nice), prices: Prices::new(), since_refresh: usize::MAX }
    }

    /// Best candidate at `pos` in coder state `state` with `reps`.
    fn best(&mut self, src: &[u8], pos: usize, end: usize, state: usize, reps: &[u32; 4]) -> Option<Cand> {
        let pr = &*self.prices;
        let ps = pos & 3;
        let room = end - pos;
        let m0 = pr.is_match[state][ps][0];
        let mut best: Option<Cand> = None;
        let better = |c: &Cand, b: &Option<Cand>| match b {
            None => true,
            Some(b) => (c.price as u64) * (b.len as u64) < (b.price as u64) * (c.len as u64),
        };
        for (i, &d) in reps.iter().enumerate() {
            let d = d as usize;
            if d > pos || src[pos] != src[pos - d] || reps[..i].contains(&(d as u32)) {
                continue;
            }
            let len = extend(src, pos - d, pos, 1, room.min(REP_MAX));
            if len < 2 {
                continue;
            }
            let cmd = if len <= 17 { 8 + i } else { 12 + i };
            let c = Cand { len, slot: i, dist: d as u32, price: m0 + pr.cmd[state][cmd] + pr.rep_len(ps, len) };
            if better(&c, &best) {
                best = Some(c);
            }
        }
        if best.is_some_and(|b| b.len >= self.mf.nice()) {
            return best;
        }
        let Match { len, dist } = self.mf.longest(src, pos);
        let len = (len as usize).min(room).min(MATCH_MAX);
        if len >= 3 && !reps.contains(&dist) {
            let len = if len == self.mf.nice() { extend(src, pos - dist as usize, pos, len, room.min(MATCH_MAX)) } else { len };
            let dc = encode_dist(dist);
            let price = m0
                + pr.cmd[state][dc.cls]
                + pr.dist[dc.cls][0][dc.d1 as usize]
                + pr.dist[dc.cls][1][dc.d2 as usize]
                + (dc.nbits << 8)
                + pr.match_len(dc.cls, ps, len);
            let c = Cand { len, slot: 4, dist, price };
            if better(&c, &best) {
                best = Some(c);
            }
        }
        best
    }

    pub fn parse(&mut self, c: &mut Coder, src: &[u8], mut pos: usize, end: usize) {
        while pos < end {
            if self.since_refresh >= 2048 {
                self.prices.refresh(&c.m);
                self.since_refresh = 0;
            }
            let start = pos;
            let state = c.m.state as usize;
            let reps = c.m.reps;
            let lit = literal(&c.m, &self.prices, src, pos, state, reps[0] as usize);
            let cand = self.best(src, pos, end, state, &reps).filter(|b| (b.price as u64) < (lit as u64) * (b.len as u64));
            let Some(mut b) = cand else {
                // A short rep beats a literal when the model expects it.
                let sr = self.prices.is_match[state][pos & 3][0] + self.prices.cmd[state][7];
                if src[pos] == src[pos - reps[0] as usize] && sr < lit {
                    c.rep(pos, 1, 0);
                } else {
                    c.lit(src, pos);
                }
                pos += 1;
                self.since_refresh += 1;
                continue;
            };
            // One step of lookahead: emit a literal if the next position
            // codes more bytes per bit.
            while b.len < self.mf.nice() && pos + 1 < end {
                let st1 = crate::constants::LZR_LIT_ROW[c.m.state as usize] as usize;
                let Some(n) = self.best(src, pos + 1, end, st1, &c.m.reps) else { break };
                let lit = literal(&c.m, &self.prices, src, pos, c.m.state as usize, c.m.reps[0] as usize);
                if n.len > b.len && ((lit + n.price) as u64) * (b.len as u64) < (b.price as u64) * (n.len as u64 + 1) {
                    c.lit(src, pos);
                    pos += 1;
                    b = n;
                } else {
                    break;
                }
            }
            if b.slot < 4 {
                c.rep(pos, b.len, b.slot);
            } else {
                c.mat(pos, b.len, b.dist);
            }
            let _ = next_state;
            pos += b.len;
            self.since_refresh += pos - start;
        }
    }
}
