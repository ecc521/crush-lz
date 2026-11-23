// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

//! Match finders over the whole input. Positions are stored plus one so an
//! all-zero table means empty.

#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Match {
    pub len: u32,
    pub dist: u32,
}

#[inline(always)]
fn rd32(src: &[u8], p: usize) -> u32 {
    u32::from_le_bytes([src[p], src[p + 1], src[p + 2], src[p + 3]])
}

/// Length of the common run of `src[a..]` and `src[b..]`, starting from
/// `len` known-equal bytes, up to `lim`.
#[inline(always)]
pub(crate) fn extend(src: &[u8], a: usize, b: usize, mut len: usize, lim: usize) -> usize {
    while len + 8 <= lim {
        let x = u64::from_le_bytes(src[a + len..a + len + 8].try_into().unwrap());
        let y = u64::from_le_bytes(src[b + len..b + len + 8].try_into().unwrap());
        let d = x ^ y;
        if d != 0 {
            return len + (d.trailing_zeros() >> 3) as usize;
        }
        len += 8;
    }
    while len < lim && src[a + len] == src[b + len] {
        len += 1;
    }
    len
}

const H2_BITS: u32 = 16;
const H3_BITS: u32 = 16;

#[inline(always)]
fn hashes(src: &[u8], pos: usize, h4_bits: u32) -> (usize, usize, usize) {
    let v = rd32(src, pos);
    let h2 = (v & 0xFFFF) as usize;
    let h3 = ((v & 0x00FF_FFFF).wrapping_mul(0x9E37_79B1) >> (32 - H3_BITS)) as usize;
    let h4 = (v.wrapping_mul(0x9E37_79B1) >> (32 - h4_bits)) as usize;
    (h2, h3, h4)
}

/// Binary-tree match finder: exact 2- and 3-byte heads plus a tree of
/// 4-byte-hashed positions sorted by their suffixes.
pub(crate) struct BinTree {
    h2: Vec<u32>,
    h3: Vec<u32>,
    h4: Vec<u32>,
    son: Vec<u32>,
    h4_bits: u32,
    mask: usize,
    window: usize,
    depth: u32,
    nice: usize,
}

impl BinTree {
    pub fn new(n: usize, window: usize, depth: u32, nice: usize) -> Self {
        let cyc = n.min(window).next_power_of_two().max(1 << 8);
        let h4_bits = cyc.trailing_zeros().clamp(12, 22);
        Self {
            h2: vec![0; 1 << H2_BITS],
            h3: vec![0; 1 << H3_BITS],
            h4: vec![0; 1 << h4_bits],
            son: vec![0; 2 * cyc],
            h4_bits,
            mask: cyc - 1,
            window: cyc - 1,
            depth,
            nice,
        }
    }

    #[inline(always)]
    fn walk<const REPORT: bool>(&mut self, src: &[u8], pos: usize, out: &mut [Match]) -> usize {
        let avail = src.len() - pos;
        if avail < 4 {
            return 0;
        }
        let lim = self.nice.min(avail);
        let (h2, h3, h4) = hashes(src, pos, self.h4_bits);
        let me = pos as u32 + 1;
        let p2 = self.h2[h2];
        let p3 = self.h3[h3];
        let mut cm = self.h4[h4];
        self.h2[h2] = me;
        self.h3[h3] = me;
        self.h4[h4] = me;

        let mut n = 0;
        let mut best = 1usize;
        if REPORT {
            let d2 = me.wrapping_sub(p2) as usize;
            if p2 != 0 && d2 <= self.window {
                let len = extend(src, pos - d2, pos, 2, lim);
                best = len;
                out[n] = Match { len: len as u32, dist: d2 as u32 };
                n += 1;
            }
            let d3 = me.wrapping_sub(p3) as usize;
            if p3 != 0 && p3 != p2 && d3 <= self.window {
                let len = extend(src, pos - d3, pos, 0, lim);
                if len >= 3 && len > best {
                    best = len;
                    out[n] = Match { len: len as u32, dist: d3 as u32 };
                    n += 1;
                }
            }
        }

        let cur = pos & self.mask;
        let mut ptr0 = 2 * cur + 1;
        let mut ptr1 = 2 * cur;
        let (mut len0, mut len1) = (0usize, 0usize);
        let mut depth = self.depth;
        loop {
            let delta = me.wrapping_sub(cm) as usize;
            if cm == 0 || delta > self.window || depth == 0 {
                self.son[ptr0] = 0;
                self.son[ptr1] = 0;
                break;
            }
            depth -= 1;
            let cp = pos - delta;
            let pair = 2 * (cp & self.mask);
            let len = extend(src, cp, pos, len0.min(len1), lim);
            if len == lim {
                if REPORT && len > best && n < out.len() {
                    best = len;
                    out[n] = Match { len: len as u32, dist: delta as u32 };
                    n += 1;
                }
                self.son[ptr1] = self.son[pair];
                self.son[ptr0] = self.son[pair + 1];
                break;
            }
            if REPORT && len > best && n < out.len() {
                best = len;
                out[n] = Match { len: len as u32, dist: delta as u32 };
                n += 1;
            }
            if src[cp + len] < src[pos + len] {
                self.son[ptr1] = cm;
                ptr1 = pair + 1;
                cm = self.son[pair + 1];
                len1 = len;
            } else {
                self.son[ptr0] = cm;
                ptr0 = pair;
                cm = self.son[pair];
                len0 = len;
            }
        }
        let _ = best;
        n
    }
}

/// Match finders the optimal parse can drive. Every position is passed to
/// `find` or `skip` once, in order.
pub(crate) trait Finder {
    fn find(&mut self, src: &[u8], pos: usize, out: &mut [Match]) -> usize;
    fn skip(&mut self, src: &[u8], pos: usize);
    fn nice(&self) -> usize;
}

impl Finder for BinTree {
    fn find(&mut self, src: &[u8], pos: usize, out: &mut [Match]) -> usize {
        self.walk::<true>(src, pos, out)
    }
    fn skip(&mut self, src: &[u8], pos: usize) {
        self.walk::<false>(src, pos, &mut []);
    }
    fn nice(&self) -> usize {
        self.nice
    }
}

/// Hash-chain match finder: a 3-byte head for near matches and chains of
/// 4-byte-hashed positions.
pub(crate) struct HashChain {
    h3: Vec<u32>,
    h4: Vec<u32>,
    prev: Vec<u32>,
    h4_bits: u32,
    mask: usize,
    window: usize,
    depth: u32,
    nice: usize,
    next: usize,
}

impl HashChain {
    pub fn new(n: usize, window: usize, depth: u32, nice: usize) -> Self {
        let cyc = n.min(window).next_power_of_two().max(1 << 8);
        let h4_bits = (cyc.trailing_zeros()).clamp(14, 20);
        Self {
            h3: vec![0; 1 << H3_BITS],
            h4: vec![0; 1 << h4_bits],
            prev: vec![0; cyc],
            h4_bits,
            mask: cyc - 1,
            window: cyc - 1,
            depth,
            nice,
            next: 0,
        }
    }

    /// Inserts every position before `pos` not yet inserted.
    #[inline(always)]
    fn catch_up(&mut self, src: &[u8], pos: usize) {
        while self.next < pos {
            let p = self.next;
            self.next += 1;
            if p + 4 > src.len() {
                continue;
            }
            let (_, h3, h4) = hashes(src, p, self.h4_bits);
            let me = p as u32 + 1;
            self.prev[p & self.mask] = self.h4[h4];
            self.h4[h4] = me;
            self.h3[h3] = me;
        }
    }

    /// Matches at `pos` in increasing length; `pos` itself is inserted by
    /// the next call past it, so a position may be searched twice.
    pub fn search(&mut self, src: &[u8], pos: usize, out: &mut [Match]) -> usize {
        self.catch_up(src, pos);
        let avail = src.len() - pos;
        if avail < 4 {
            return 0;
        }
        let lim = self.nice.min(avail);
        let (_, h3, h4) = hashes(src, pos, self.h4_bits);
        let me = pos as u32 + 1;
        let mut n = 0;
        let mut best = 2usize;
        let p3 = self.h3[h3];
        let d3 = me.wrapping_sub(p3) as usize;
        if p3 != 0 && d3 <= self.window {
            let len = extend(src, pos - d3, pos, 0, lim);
            if len >= 3 {
                best = len;
                out[n] = Match { len: len as u32, dist: d3 as u32 };
                n += 1;
            }
        }
        let mut cm = self.h4[h4];
        let mut depth = self.depth;
        while cm != 0 && depth > 0 && best < lim {
            let delta = me.wrapping_sub(cm) as usize;
            if delta > self.window {
                break;
            }
            depth -= 1;
            let cp = pos - delta;
            if src[cp + best] == src[pos + best] {
                let len = extend(src, cp, pos, 0, lim);
                if len > best {
                    best = len;
                    // When `out` is full, the longest replaces the last.
                    n -= (n == out.len()) as usize;
                    out[n] = Match { len: len as u32, dist: delta as u32 };
                    n += 1;
                }
            }
            cm = self.prev[cp & self.mask];
        }
        n
    }

    /// Longest match at `pos`.
    pub fn longest(&mut self, src: &[u8], pos: usize) -> Match {
        let mut out = [Match::default(); 48];
        let n = self.search(src, pos, &mut out);
        if n == 0 { Match::default() } else { out[n - 1] }
    }
}

impl Finder for HashChain {
    fn find(&mut self, src: &[u8], pos: usize, out: &mut [Match]) -> usize {
        self.search(src, pos, out)
    }
    fn skip(&mut self, _src: &[u8], _pos: usize) {}
    fn nice(&self) -> usize {
        self.nice
    }
}
