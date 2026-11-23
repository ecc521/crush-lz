// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

//! Deterministic plaintexts for the decoder vectors. Each `<name>.rav` next
//! to this file is the plaintext of the same name compressed by Apple's
//! libcompression (`examples/gen_vectors.rs` writes them).

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) as u32
    }
    fn below(&mut self, n: u32) -> u32 {
        self.next() % n
    }
    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
}

const WORDS: &[&str] = &[
    "the", "of", "and", "river", "stone", "north", "lantern", "seven", "copper", "quietly", "over", "under", "a", "is",
    "harbor", "winter", "signal", "garden", "to", "was", "beneath", "orchard", "falcon", "engine", "with", "her", "his",
];

fn prose(seed: u64, n: usize) -> Vec<u8> {
    let mut r = Rng(seed);
    let mut v = Vec::new();
    while v.len() < n {
        let words = 4 + r.below(10);
        for w in 0..words {
            let word = WORDS[r.below(WORDS.len() as u32) as usize];
            if w == 0 {
                v.push(word.as_bytes()[0].to_ascii_uppercase());
                v.extend_from_slice(&word.as_bytes()[1..]);
            } else {
                v.push(b' ');
                v.extend_from_slice(word.as_bytes());
            }
        }
        v.extend_from_slice(if r.below(4) == 0 { b".\n" } else { b". " });
    }
    v.truncate(n);
    v
}

/// Fixed-layout records whose fields repeat at several distances, so rep
/// slots 1 to 3 get used.
fn records(seed: u64, n: usize) -> Vec<u8> {
    let mut r = Rng(seed);
    let names = ["alpha", "bravo", "charlie", "delta"];
    let mut v = Vec::new();
    let mut id = 1000u32;
    while v.len() < n {
        id += 1 + r.below(3);
        let name = names[r.below(4) as usize];
        let qty = r.below(100);
        let line = format!("{{id:{id},name:\"{name}\",qty:{qty:03},tag:\"{}\"}}\n", if qty.is_multiple_of(3) { "x" } else { "yy" });
        v.extend_from_slice(line.as_bytes());
        if r.below(5) == 0 {
            let n = 1 + r.below(3) as usize;
            v.extend_from_slice(&r.bytes(n));
        }
    }
    v.truncate(n);
    v
}

/// Byte runs of many lengths, then the same runs again, to reach every
/// rung of both length ladders.
fn runs(seed: u64) -> Vec<u8> {
    let mut r = Rng(seed);
    let lens = [
        2, 3, 5, 9, 11, 12, 17, 18, 19, 26, 27, 34, 43, 59, 64, 75, 80, 91, 107, 112, 123, 128, 150, 151, 160, 200, 250, 300,
        331, 332, 333, 348, 349, 350, 420, 700, 1500,
    ];
    let mut v = Vec::new();
    for pass in 0..2 {
        for &l in &lens {
            v.extend_from_slice(&r.bytes(3));
            let b = if pass == 0 { r.next() as u8 } else { b'q' };
            v.extend(std::iter::repeat_n(b, l));
        }
        // A random chunk repeated after gaps gives fresh matches of each length.
        let chunk = r.bytes(1600);
        for &l in &lens {
            v.extend_from_slice(&r.bytes(5));
            v.extend_from_slice(&chunk[..l.min(chunk.len())]);
        }
    }
    v
}

/// Random chunks repeated at distances in each distance class, separated
/// by zeros; spans three blocks.
fn far(seed: u64) -> Vec<u8> {
    let mut r = Rng(seed);
    let mut v = Vec::new();
    for gap in [100usize, 900, 3_000, 40_000, 300_000, 1_100_000] {
        let chunk = r.bytes(48);
        v.extend_from_slice(&chunk);
        v.resize(v.len() + gap, 0);
        v.extend_from_slice(&chunk);
        v.extend_from_slice(&r.bytes(16));
    }
    v
}

/// Synthetic ARM64 code: calls and page addresses to a few absolute
/// targets from many places, which the branch filter turns into repeats.
fn arm64(seed: u64, n: usize) -> Vec<u8> {
    let mut r = Rng(seed);
    let targets: Vec<u32> = (0..12).map(|_| r.below(1 << 18) * 4).collect();
    let body = [0xA9BF_7BFDu32, 0x9100_03FD, 0xF940_0260, 0xAA00_03F3, 0x5280_0020, 0xA8C1_7BFD, 0xD65F_03C0];
    let mut v = Vec::with_capacity(n);
    while v.len() + 4 <= n {
        let pc = v.len() as u32;
        let w = match r.below(8) {
            0..=2 => {
                let t = targets[r.below(targets.len() as u32) as usize];
                0x9400_0000 | (t.wrapping_sub(pc) >> 2) & 0x03FF_FFFF
            }
            3 => {
                let page = (targets[r.below(4) as usize] >> 12).wrapping_sub(pc >> 12) & 0x1F_FFFF;
                0x9000_0000 | ((page & 3) << 29) | ((page >> 2) << 5) | 8
            }
            _ => body[r.below(body.len() as u32) as usize],
        };
        v.extend_from_slice(&w.to_le_bytes());
    }
    v
}

/// Synthetic x86 code: rel32 calls to a few absolute targets between short
/// instruction fillers.
fn x86(seed: u64, n: usize) -> Vec<u8> {
    let mut r = Rng(seed);
    let targets: Vec<u32> = (0..24).map(|_| r.below(1 << 19)).collect();
    let fills: [&[u8]; 4] = [&[0x48, 0x89, 0xC7], &[0x31, 0xC0], &[0x5D], &[0x48, 0x83, 0xEC, 0x08]];
    let mut v = Vec::with_capacity(n);
    while v.len() + 8 <= n {
        if r.below(3) == 0 {
            let t = targets[r.below(targets.len() as u32) as usize];
            let rel = t.wrapping_sub(v.len() as u32 + 5);
            v.push(0xE8);
            v.extend_from_slice(&rel.to_le_bytes());
        } else {
            v.extend_from_slice(fills[r.below(4) as usize]);
        }
    }
    v
}

/// A compressible block followed by a short incompressible last block,
/// which is stored.
fn stored_tail(seed: u64) -> Vec<u8> {
    let mut v = runs(seed);
    while v.len() < 1 << 19 {
        let more = v[..((1 << 19) - v.len()).min(v.len())].to_vec();
        v.extend(more.iter().rev());
    }
    v.extend(Rng(seed + 1).bytes(3000));
    v
}

/// Two full blocks and a last block too short to code.
fn short_last(seed: u64) -> Vec<u8> {
    let mut v = far(seed);
    v.resize(1 << 20, 7);
    v.extend_from_slice(b"forty bytes that end the stream, stored.");
    v
}

pub fn all() -> Vec<(&'static str, Vec<u8>)> {
    vec![
        ("tiny1", b"Z".to_vec()),
        ("tiny63", prose(1, 63)),
        ("tiny64", prose(1, 64)),
        ("tiny65", prose(1, 65)),
        ("tiny_coded", b"abcabcabd".repeat(10)),
        ("prose", prose(2, 40_000)),
        ("records", records(3, 30_000)),
        ("runs", runs(4)),
        ("far", far(5)),
        ("arm64", arm64(6, 120_000)),
        ("x86", x86(7, 100_000)),
        ("stored_tail", stored_tail(8)),
        ("short_last", short_last(9)),
    ]
}
