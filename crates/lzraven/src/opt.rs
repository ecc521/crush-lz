// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

//! Optimal parse. Each chunk is a shortest-path search over positions,
//! priced from the live adaptive model; every position reached knows its
//! coder state and four rep distances. Besides single literals, reps and
//! matches, an edge can be a rep or match followed by a literal and a rep0
//! of the same distance. A chunk ends where no path crosses, or where a
//! match reaches `nice`, which is then taken whole.

use crate::coder::Coder;
use crate::constants::LZR_LIT_ROW;
use crate::grammar::{encode_dist, next_state};
use crate::matchfind::{Finder, Match, extend};
use crate::price::{Prices, literal};

pub(crate) const MATCH_MAX: usize = 332;
pub(crate) const REP_MAX: usize = 348;
const OPT_MAX: usize = 4096;

const LIT: u8 = 0;
const SHORT_REP: u8 = 1;
const REP: u8 = 2;
const MATCH: u8 = 3;
/// Added to REP or MATCH: followed by a literal and a rep0 of `len2`.
const COMBO: u8 = 2;

/// Cheapest known way to reach a position.
#[derive(Clone, Copy, Default)]
struct Edge {
    price: u32,
    prev: u32,
    /// Rep slot or match distance.
    arg: u32,
    len: u16,
    len2: u16,
    kind: u8,
}

/// Coder state at a position, filled in once it is reached for good.
#[derive(Clone, Copy, Default)]
struct At {
    state: u8,
    reps: [u32; 4],
}

pub(crate) struct Optimal<M: Finder> {
    mf: M,
    edges: Vec<Edge>,
    at: Vec<At>,
    matches: Vec<Match>,
    prices: Box<Prices>,
    since_refresh: usize,
    refresh_every: usize,
    path: Vec<Edge>,
    combos: bool,
    combo_buf: Vec<(Edge, usize, usize)>,
}

#[inline(always)]
fn rep_len(src: &[u8], pos: usize, dist: usize, lim: usize) -> usize {
    if dist > pos || src[pos] != src[pos - dist] {
        return 0;
    }
    extend(src, pos - dist, pos, 1, lim)
}

#[inline(always)]
fn mtf(reps: [u32; 4], slot: usize) -> [u32; 4] {
    let mut r = reps;
    r.copy_within(0..slot, 1);
    r[0] = reps[slot];
    r
}

/// State and reps after taking `e` from `from`.
#[inline(always)]
fn follow(from: At, e: &Edge) -> At {
    let s = from.state as usize;
    let (state, reps) = match e.kind & 1 {
        _ if e.kind == LIT => (LZR_LIT_ROW[s], from.reps),
        _ if e.kind == SHORT_REP => (next_state(7, s), from.reps),
        0 => (next_state(8, s), mtf(from.reps, e.arg as usize)),
        _ => (next_state(0, s), [e.arg, from.reps[0], from.reps[1], from.reps[2]]),
    };
    if e.kind >= REP + COMBO {
        (next_state(8, LZR_LIT_ROW[state as usize] as usize), reps).into()
    } else {
        (state, reps).into()
    }
}

impl From<(u8, [u32; 4])> for At {
    fn from((state, reps): (u8, [u32; 4])) -> Self {
        At { state, reps }
    }
}

impl<M: Finder> Optimal<M> {
    pub fn new(mf: M, combos: bool) -> Self {
        let nice = mf.nice();
        let size = OPT_MAX + 2 * REP_MAX + 4;
        Self {
            mf,
            edges: vec![Edge::default(); size],
            at: vec![At::default(); size],
            matches: vec![Match::default(); nice + 8],
            prices: Prices::new(),
            since_refresh: usize::MAX,
            refresh_every: 0,
            path: Vec::with_capacity(OPT_MAX),
            combos,
            combo_buf: Vec::with_capacity(nice + 8),
        }
    }

    /// Forces a price refresh after the model was rolled back.
    pub fn model_reset(&mut self) {
        self.since_refresh = usize::MAX;
    }

    pub fn skip(&mut self, src: &[u8], pos: usize) {
        self.mf.skip(src, pos);
    }

    /// Parses `src[pos..end]` into `c`. Every position up to `end` passes
    /// through the match finder exactly once.
    pub fn parse(&mut self, c: &mut Coder, src: &[u8], mut pos: usize, end: usize) {
        while pos < end {
            if self.since_refresh >= self.refresh_every {
                self.prices.refresh(&c.m);
                self.since_refresh = 0;
                // Often while the model is young, rarely later.
                self.refresh_every = (pos / 16).clamp(64, 1024);
            }
            let next = self.chunk(c, src, pos, end);
            self.since_refresh += next - pos;
            pos = next;
        }
    }

    fn take_long(&mut self, c: &mut Coder, src: &[u8], pos: usize, end: usize, long: (usize, u8, u32)) -> usize {
        let (len, kind, arg) = long;
        // A fresh match equal to a rep is cheaper as the rep.
        match (kind, c.m.reps.iter().position(|&r| r == arg)) {
            (MATCH, Some(slot)) => c.rep(pos, len, slot),
            (MATCH, None) => c.mat(pos, len, arg),
            _ => c.rep(pos, len, arg as usize),
        }
        for p in pos + 1..(pos + len).min(end) {
            self.mf.skip(src, p);
        }
        pos + len
    }

    /// Finds matches at `pos` and returns a match or rep of at least
    /// `nice` if there is one, as (len, kind, arg).
    fn search(&mut self, src: &[u8], pos: usize, end: usize, reps: &[u32; 4]) -> (usize, Option<(usize, u8, u32)>) {
        let nice = self.mf.nice();
        let room = end - pos;
        let nm = self.mf.find(src, pos, &mut self.matches);
        if room < nice {
            return (nm, None);
        }
        for (i, &d) in reps.iter().enumerate() {
            let l = rep_len(src, pos, d as usize, nice);
            if l >= nice {
                let l = extend(src, pos - d as usize, pos, l, room.min(REP_MAX));
                return (nm, Some((l, REP, i as u32)));
            }
        }
        if nm > 0 {
            let m = self.matches[nm - 1];
            if m.len as usize >= nice {
                let l = extend(src, pos - m.dist as usize, pos, nice, room.min(MATCH_MAX));
                return (nm, Some((l, MATCH, m.dist)));
            }
        }
        (nm, None)
    }

    fn chunk(&mut self, c: &mut Coder, src: &[u8], p0: usize, end: usize) -> usize {
        let (nm, long) = self.search(src, p0, end, &c.m.reps);
        if let Some(long) = long {
            return self.take_long(c, src, p0, end, long);
        }

        self.at[0] = At { state: c.m.state, reps: c.m.reps };
        self.edges[0].price = 0;
        let mut len_end = 0usize;
        self.relax(c, src, p0, 0, nm, end, &mut len_end);

        let mut cur = 1;
        let mut long = None;
        while cur < len_end && cur < OPT_MAX {
            let e = self.edges[cur];
            self.at[cur] = follow(self.at[e.prev as usize], &e);
            let reps = self.at[cur].reps;
            let (nm, l) = self.search(src, p0 + cur, end, &reps);
            if l.is_some() {
                long = l;
                break;
            }
            self.relax(c, src, p0, cur, nm, end, &mut len_end);
            cur += 1;
        }

        // Walk back from `cur` and replay the chosen path through the coder.
        self.path.clear();
        let mut i = cur;
        while i > 0 {
            let e = self.edges[i];
            self.path.push(e);
            i = e.prev as usize;
        }
        let mut pos = p0;
        while let Some(e) = self.path.pop() {
            let len = e.len as usize;
            match e.kind {
                LIT => c.lit(src, pos),
                SHORT_REP => c.rep(pos, 1, 0),
                k if k & 1 == 0 => c.rep(pos, len, e.arg as usize),
                _ => c.mat(pos, len, e.arg),
            }
            pos += len;
            if e.kind >= REP + COMBO {
                c.lit(src, pos);
                c.rep(pos + 1, e.len2 as usize, 0);
                pos += 1 + e.len2 as usize;
            }
        }
        debug_assert_eq!(pos, p0 + cur);
        match long {
            Some(long) => self.take_long(c, src, pos, end, long),
            None => pos,
        }
    }

    #[inline(always)]
    fn arrive(edges: &mut [Edge], len_end: &mut usize, t: usize, price: u32, e: impl FnOnce() -> Edge) {
        while *len_end < t {
            *len_end += 1;
            edges[*len_end].price = u32::MAX;
        }
        if price < edges[t].price {
            edges[t] = Edge { price, ..e() };
        }
    }

    /// After a rep or match `first` (priced in full) from `cur` to
    /// `cur + len`, tries a literal and then a rep0 of distance `d`.
    #[allow(clippy::too_many_arguments)]
    fn combo(&mut self, c: &Coder, src: &[u8], p0: usize, end: usize, len_end: &mut usize, first: Edge, st: usize, d: usize) {
        let cur = first.prev as usize;
        let lp = p0 + cur + first.len as usize;
        if lp + 3 > end {
            return;
        }
        let l2 = rep_len(src, lp + 1, d, (end - lp - 1).min(self.mf.nice()));
        if l2 < 2 {
            return;
        }
        let pr = &*self.prices;
        let st2 = LZR_LIT_ROW[st] as usize;
        let ps2 = (lp + 1) & 3;
        let cmd = if l2 <= 17 { 8 } else { 12 };
        let price = first.price
            + literal(&c.m, pr, src, lp, st, d)
            + pr.is_match[st2][ps2][0]
            + pr.cmd[st2][cmd]
            + pr.rep_len(ps2, l2);
        let t = cur + first.len as usize + 1 + l2;
        Self::arrive(&mut self.edges, len_end, t, price, || Edge { kind: first.kind + COMBO, len2: l2 as u16, ..first });
    }

    #[allow(clippy::too_many_arguments)]
    fn relax(&mut self, c: &Coder, src: &[u8], p0: usize, cur: usize, nm: usize, end: usize, len_end: &mut usize) {
        let pos = p0 + cur;
        let ps = pos & 3;
        let At { state, reps } = self.at[cur];
        let s = state as usize;
        let price0 = self.edges[cur].price;
        let lim = (end - pos).min(self.mf.nice());
        let prev = cur as u32;
        let mut combos = std::mem::take(&mut self.combo_buf);
        combos.clear();
        {
            let pr = &*self.prices;
            let edges = &mut self.edges;

            let lit = price0 + literal(&c.m, pr, src, pos, s, reps[0] as usize);
            Self::arrive(edges, len_end, cur + 1, lit, || Edge { prev, len: 1, kind: LIT, ..Edge::default() });

            let m0 = price0 + pr.is_match[s][ps][0];
            if src[pos] == src[pos - reps[0] as usize] {
                let p = m0 + pr.cmd[s][7];
                Self::arrive(edges, len_end, cur + 1, p, || Edge { prev, len: 1, kind: SHORT_REP, ..Edge::default() });
            }

            for i in 0..4 {
                let d = reps[i];
                if reps[..i].contains(&d) {
                    continue;
                }
                let l = rep_len(src, pos, d as usize, lim);
                if l < 2 {
                    continue;
                }
                let short = m0 + pr.cmd[s][8 + i];
                let long = m0 + pr.cmd[s][12 + i];
                let mut p = 0;
                for len in 2..=l {
                    p = if len <= 17 { short } else { long } + pr.rep_len(ps, len);
                    Self::arrive(edges, len_end, cur + len, p, || Edge {
                        prev,
                        arg: i as u32,
                        len: len as u16,
                        kind: REP,
                        ..Edge::default()
                    });
                }
                let e = Edge { price: p, prev, arg: i as u32, len: l as u16, kind: REP, len2: 0 };
                combos.push((e, next_state(8, s) as usize, d as usize));
            }

            let mut from = 2;
            for j in 0..nm {
                let Match { len, dist } = self.matches[j];
                let l = (len as usize).min(lim);
                if l < from {
                    continue;
                }
                let dc = encode_dist(dist);
                let p = m0
                    + pr.cmd[s][dc.cls]
                    + pr.dist[dc.cls][0][dc.d1 as usize]
                    + pr.dist[dc.cls][1][dc.d2 as usize]
                    + (dc.nbits << 8);
                for len in from..=l {
                    let pl = p + pr.match_len(dc.cls, ps, len);
                    Self::arrive(edges, len_end, cur + len, pl, || Edge {
                        prev,
                        arg: dist,
                        len: len as u16,
                        kind: MATCH,
                        ..Edge::default()
                    });
                }
                from = l + 1;
                let e = Edge { price: p + pr.match_len(dc.cls, ps, l), prev, arg: dist, len: l as u16, kind: MATCH, len2: 0 };
                combos.push((e, next_state(0, s) as usize, dist as usize));
            }
        }
        if self.combos {
            for &(e, st, d) in &combos {
                self.combo(c, src, p0, end, len_end, e, st, d);
            }
        }
        self.combo_buf = combos;
    }
}
