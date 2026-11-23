// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0
//! Canonical Huffman: length-limited code lengths, codes and decode tables.

/// Longest symbol code.
pub(crate) const MAX_CODE: usize = 10;
/// Decode table size for symbol codes.
pub(crate) const TABLE_SIZE: usize = 1 << MAX_CODE;

#[inline]
pub(crate) fn bitrev(v: u32, n: u32) -> u32 {
    if n == 0 { 0 } else { v.reverse_bits() >> (32 - n) }
}

/// Length-limited code lengths by package-merge; unused symbols get 0.
/// `lens.len()` is the symbol count; `limit` is at most [`MAX_CODE`].
pub(crate) fn huff_lengths(freq: &[u32], limit: usize, lens: &mut [u8]) {
    const QMAX: usize = 512;
    let nsym = lens.len();
    let mut idx = [0usize; 256];
    let mut n = 0;
    lens.fill(0);
    for s in 0..nsym {
        if freq[s] != 0 {
            idx[n] = s;
            n += 1;
        }
    }
    if n == 0 {
        return;
    }
    if n == 1 {
        lens[idx[0]] = 1;
        return;
    }
    // Stable sort by frequency (ties stay in symbol order): LSD radix sort
    // over the bytes the largest frequency needs.
    let maxf = idx[..n].iter().map(|&s| freq[s]).max().unwrap();
    let mut tmp = [0usize; 256];
    let mut sh = 0;
    while sh < 32 && (maxf >> sh) != 0 {
        let mut cnt = [0usize; 257];
        for &s in &idx[..n] {
            cnt[((freq[s] >> sh) & 0xFF) as usize + 1] += 1;
        }
        for b in 0..256 {
            cnt[b + 1] += cnt[b];
        }
        for &s in &idx[..n] {
            let c = &mut cnt[((freq[s] >> sh) & 0xFF) as usize];
            tmp[*c] = s;
            *c += 1;
        }
        idx[..n].copy_from_slice(&tmp[..n]);
        sh += 8;
    }
    // An unlimited optimal code is usually short enough already.
    let mut w = [0u32; 256];
    for i in 0..n {
        w[i] = freq[idx[i]];
    }
    if min_redundancy(&mut w[..n]) as usize <= limit {
        for i in 0..n {
            lens[idx[i]] = w[i] as u8;
        }
        return;
    }
    let mut wq = [[0u64; QMAX]; 2];
    let mut leaf = [[0u8; QMAX]; MAX_CODE];
    let mut qn = [0usize; MAX_CODE];
    // Level limit-1 is the deepest and holds only leaves.
    let mut cur = 0;
    for i in 0..n {
        wq[cur][i] = freq[idx[i]] as u64;
        leaf[limit - 1][i] = 1;
    }
    qn[limit - 1] = n;
    for lev in (0..limit - 1).rev() {
        let np = qn[lev + 1] / 2;
        let nxt = cur ^ 1;
        let (mut a, mut b, mut k) = (0, 0, 0);
        while (a < n || b < np) && k < QMAX {
            let pw = if b < np { wq[cur][2 * b] + wq[cur][2 * b + 1] } else { 0 };
            if b >= np || (a < n && freq[idx[a]] as u64 <= pw) {
                wq[nxt][k] = freq[idx[a]] as u64;
                a += 1;
                leaf[lev][k] = 1;
            } else {
                wq[nxt][k] = pw;
                b += 1;
                leaf[lev][k] = 0;
            }
            k += 1;
        }
        qn[lev] = k;
        cur = nxt;
    }
    let mut t = 2 * n - 2;
    let mut lev = 0;
    while lev < limit && t != 0 {
        let x: usize = leaf[lev][..t.min(qn[lev])].iter().map(|&b| b as usize).sum();
        for &s in &idx[..x] {
            lens[s] += 1;
        }
        t = 2 * (t - x);
        lev += 1;
    }
}

/// Optimal code lengths in place for weights sorted ascending (Moffat and
/// Katajainen); returns the longest. `a.len() >= 2`.
fn min_redundancy(a: &mut [u32]) -> u32 {
    let n = a.len();
    a[0] += a[1];
    let (mut root, mut leaf) = (0usize, 2usize);
    for next in 1..n - 1 {
        if leaf >= n || a[root] < a[leaf] {
            a[next] = a[root];
            a[root] = next as u32;
            root += 1;
        } else {
            a[next] = a[leaf];
            leaf += 1;
        }
        if leaf >= n || (root < next && a[root] < a[leaf]) {
            a[next] += a[root];
            a[root] = next as u32;
            root += 1;
        } else {
            a[next] += a[leaf];
            leaf += 1;
        }
    }
    a[n - 2] = 0;
    for next in (0..n - 2).rev() {
        a[next] = a[a[next] as usize] + 1;
    }
    let (mut avail, mut used, mut depth) = (1u32, 0u32, 0u32);
    let (mut root, mut next) = (n as isize - 2, n as isize - 1);
    while avail > 0 {
        while root >= 0 && a[root as usize] == depth {
            used += 1;
            root -= 1;
        }
        while avail > used {
            a[next as usize] = depth;
            next -= 1;
            avail -= 1;
        }
        avail = 2 * used;
        depth += 1;
        used = 0;
    }
    a[0]
}

fn next_codes(lens: &[u8], table_bits: usize) -> [u32; MAX_CODE + 2] {
    let mut count = [0u32; MAX_CODE + 1];
    for &l in lens {
        count[l as usize] += 1;
    }
    count[0] = 0;
    let mut next = [0u32; MAX_CODE + 2];
    let mut code = 0u32;
    for len in 1..=table_bits {
        code = (code + count[len - 1]) << 1;
        next[len] = code;
    }
    next
}

/// Bit-reversed canonical codes, ready for LSB-first writing.
pub(crate) fn huff_codes(lens: &[u8], rcodes: &mut [u16]) {
    let mut next = next_codes(lens, MAX_CODE);
    for (s, &l) in lens.iter().enumerate() {
        rcodes[s] = if l != 0 {
            let c = next[l as usize];
            next[l as usize] += 1;
            bitrev(c, l as u32) as u16
        } else {
            0
        };
    }
}

/// Decode table entry for an unused code: length 0 plus a flag bit, so
/// OR-ing entries together detects one.
pub(crate) const UNUSED: u16 = 0x8000;

/// Decode table: entry = symbol | length << 8, or [`UNUSED`]. Codes are
/// canonical (by length, then symbol) and stored bit-reversed. Returns false
/// for an oversubscribed or too-long code.
///
/// Fills by doubling: after the codes of length `len` are placed, the first
/// 2^len entries are complete for an index of `len` bits, and copying them up
/// extends every shorter code to `len + 1` bits.
///
/// Counting and sorting split the symbols into four quarters with their own
/// counters, so the four read-modify-write chains overlap instead of running
/// one symbol at a time.
pub(crate) fn build_dtable<const N: usize>(table: &mut [u16], table_bits: usize, lens: &[u8; N]) -> bool {
    const { assert!(N <= 256) };
    let qs = N.div_ceil(4);
    if lens.iter().fold(0, |m, &l| m.max(l)) as usize > table_bits {
        return false;
    }
    let mut hist = [[0u16; 16]; 4];
    for j in 0..qs {
        for (q, h) in hist.iter_mut().enumerate() {
            if q * qs + j < N {
                h[lens[q * qs + j] as usize & 15] += 1;
            }
        }
    }
    let count = |len: usize| (hist[0][len] + hist[1][len] + hist[2][len] + hist[3][len]) as usize;
    let kraft: usize = (1..=table_bits).map(|len| count(len) << (table_bits - len)).sum();
    if kraft > 1 << table_bits {
        return false;
    }
    // Symbols sorted by length, then by symbol; unused symbols go last.
    // pos[q][len] is where quarter q's next symbol of length len goes.
    let mut pos = [[0u16; 16]; 4];
    let mut at = 0u16;
    for len in (1..=table_bits).chain(0..1) {
        for q in 0..4 {
            pos[q][len] = at;
            at += hist[q][len];
        }
    }
    let mut sorted = [0u16; 256];
    for j in 0..qs {
        for (q, p) in pos.iter_mut().enumerate() {
            let s = q * qs + j;
            if s < N {
                let l = lens[s] as usize & 15;
                sorted[p[l] as usize & 255] = s as u16 | (l as u16) << 8;
                p[l] += 1;
            }
        }
    }
    let table = &mut table[..1 << table_bits];
    table[0] = UNUSED;
    table[1] = UNUSED;
    let mut code = 0u32; // next canonical code of length len
    let mut si = 0;
    for len in 1..=table_bits {
        let half = 1usize << (len - 1);
        if len > 1 {
            table.copy_within(..half, half);
        }
        // Kraft holds, so every code fits in len bits.
        let n = count(len);
        for &e in &sorted[si..si + n] {
            table[(code.reverse_bits() >> (32 - len)) as usize & (2 * half - 1)] = e;
            code += 1;
        }
        si += n;
        code <<= 1;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every table entry must decode to the symbol whose bit-reversed
    /// canonical code matches its low bits, and entries no code reaches must
    /// stay unused, so incomplete codes are still rejected while decoding.
    #[test]
    fn dtable_matches_canonical_codes() {
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut built = 0;
        while built < 2000 {
            let mut lens = [0u8; 256];
            let used = 1 + next() as usize % 256;
            for l in lens.iter_mut().take(used) {
                *l = (next() % 11) as u8;
            }
            lens.rotate_left(next() as usize % 256);
            let kraft: usize = lens.iter().filter(|&&l| l != 0).map(|&l| 1 << (MAX_CODE - l as usize)).sum();
            let mut table = [0u16; TABLE_SIZE];
            let ok = build_dtable(&mut table, MAX_CODE, &lens);
            assert_eq!(ok, kraft <= TABLE_SIZE);
            if !ok {
                continue;
            }
            built += 1;
            let mut rc = [0u16; 256];
            huff_codes(&lens, &mut rc);
            let mut want = [UNUSED; TABLE_SIZE];
            for (s, &l) in lens.iter().enumerate() {
                if l != 0 {
                    for idx in (rc[s] as usize..TABLE_SIZE).step_by(1 << l) {
                        want[idx] = s as u16 | (l as u16) << 8;
                    }
                }
            }
            assert_eq!(table, want, "lens {lens:?}");
        }
    }
}
