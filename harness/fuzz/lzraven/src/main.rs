// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

//! Hostile-input target for the LZRAVEN crate, which forbids unsafe code, so
//! the failures worth finding are panics, wrong bytes and runaway output.
//!
//! `lzraven-fuzz <iters> <seed>` runs a deterministic campaign; naming files
//! replays them instead. Each input either damages a valid stream (flips,
//! truncation, trailing bytes) and decodes it, or round-trips a payload at a
//! level the input picks. On macOS, round trips also go through Apple's
//! decoder.

use lzraven::{Level, compress, decompress, decompress_into};

const MAX_OUT: usize = 4 << 20;

#[cfg(target_os = "macos")]
fn apple_decode(src: &[u8], len: usize) -> Vec<u8> {
    #[link(name = "compression")]
    unsafe extern "C" {
        fn compression_decode_buffer(d: *mut u8, dn: usize, s: *const u8, sn: usize, scratch: *mut u8, algo: u32) -> usize;
    }
    let mut out = vec![0u8; len + 1];
    // SAFETY: both buffers are valid for the sizes passed.
    let n = unsafe { compression_decode_buffer(out.as_mut_ptr(), out.len(), src.as_ptr(), src.len(), std::ptr::null_mut(), 0xD05) };
    out.truncate(n);
    out
}

fn payload(data: &[u8]) -> Vec<u8> {
    // Repeat the input with small edits so the parser finds matches.
    let reps = 1 + data[1] as usize % 64;
    let mut v = Vec::with_capacity(data.len() * reps);
    for r in 0..reps {
        v.extend_from_slice(data);
        let at = (data[2] as usize * 31 + r * 7) % v.len();
        v[at] = v[at].wrapping_add(r as u8);
    }
    v
}

fn level(data: &[u8]) -> Level {
    let span = (Level::MAX.0 - Level::MIN.0 + 1) as u8;
    Level(Level::MIN.0 + (data[3] % span) as i32)
}

fn damage(data: &[u8], stream: &mut Vec<u8>) {
    let n = data.len();
    let cut = |len: usize| 1 + ((data[8 % n] as usize) << 8 | data[9 % n] as usize) % len;
    let flip = |s: &mut Vec<u8>, from: usize| {
        for k in from..n.min(24) {
            let len = s.len();
            s[((data[k] as usize) << 3 | k) % len] ^= data[n - 1 - k % n];
        }
    };
    match (data[0] >> 1) & 3 {
        0 => flip(stream, 8),
        1 => stream.truncate(cut(stream.len())),
        2 => {
            stream.truncate(cut(stream.len()));
            flip(stream, 10);
        }
        _ => stream.extend_from_slice(&data[8.min(n)..n.min(40)]),
    }
}

fn run_one(data: &[u8]) {
    if data.len() < 12 {
        return;
    }
    let plain = payload(&data[4..]);
    let ours = compress(&plain, level(data)).expect("compress failed");
    if data[0] & 1 == 0 {
        let back = decompress(&ours).expect("our stream failed to decode");
        assert!(back == plain, "round trip differs");
        #[cfg(target_os = "macos")]
        assert!(apple_decode(&ours, plain.len()) == plain, "Apple decodes our stream differently");
        return;
    }
    let mut stream = ours;
    damage(data, &mut stream);
    if let Ok(out) = decompress(&stream) {
        assert!(out.len() <= stream.len().saturating_mul(1 << 12) + (1 << 20), "runaway output");
    }
    let mut dst = vec![0u8; data[5] as usize * (MAX_OUT / 256)];
    if let Ok(n) = decompress_into(&mut dst, &stream) {
        assert!(n <= dst.len());
    }
    // Raw input as a stream, mostly rejected at the header or first block.
    let _ = decompress(data);
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Some(first) = args.first()
        && std::path::Path::new(first).is_file()
    {
        for a in &args {
            let buf = std::fs::read(a).unwrap_or_else(|e| panic!("{a}: {e}"));
            println!("replaying {a} ({} bytes)", buf.len());
            run_one(&buf);
        }
        println!("replay complete, no failures");
        return;
    }
    let iters: u64 = args.first().and_then(|s| s.parse().ok()).unwrap_or(20_000);
    let mut x: u32 = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(1).max(1);
    let mut next = || {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        x
    };
    println!("standalone campaign: {iters} iterations");
    let mut prog = [0u8; 2048];
    for it in 0..iters {
        let len = 12 + next() as usize % (prog.len() - 12);
        for b in &mut prog[..len] {
            *b = (next() >> 16) as u8;
        }
        run_one(&prog[..len]);
        if it % 2000 == 1999 {
            println!("  {}/{iters}", it + 1);
        }
    }
    println!("campaign complete, no failures");
}
