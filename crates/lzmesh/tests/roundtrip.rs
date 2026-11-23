// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

use lzmesh::{compress, compress_bound, compress_into_with, decompress, decompress_into, Encoder, Error, Level, Params};

fn sample(n: usize) -> Vec<u8> {
    const WORDS: [&str; 8] = ["alpha", "bravo", "charlie", "delta", "echo", "foxtrot", "golf", "hotel"];
    let mut x: u32 = 0x1234_5678;
    let mut out = Vec::with_capacity(n + 16);
    while out.len() < n {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        out.extend_from_slice(WORDS[(x % 8) as usize].as_bytes());
        out.push(b' ');
    }
    out.truncate(n);
    out
}

#[test]
fn every_level_roundtrips_sample() {
    let sizes = [0, 1, 14, 15, 16, 64, 500, 4096, 32768];
    for &sz in &sizes {
        let data = sample(sz);
        for lvl in [Level::MIN, Level(-2), Level(0), Level(1), Level(5), Level::MAX] {
            let packed = compress(&data, lvl).unwrap_or_else(|e| panic!("compress failed sz={sz} lvl={lvl:?}: {e}"));
            let unpacked = match decompress(&packed) {
                Ok(u) => u,
                Err(e) => {
                    eprintln!("sz={sz} lvl={lvl:?} packed.len()={} packed[0]={:#x}", packed.len(), packed[0]);
                    if packed.len() > 20 {
                        eprintln!("packed header: {:02x?}", &packed[..12]);
                        eprintln!("packed tail: {:02x?}", &packed[packed.len() - 16..]);
                    }
                    panic!("decompress failed sz={sz} lvl={lvl:?}: {e}");
                }
            };
            assert_eq!(unpacked, data, "roundtrip mismatch sz={sz} lvl={lvl:?}");

            if sz > 0 {
                let mut dst = vec![0u8; sz];
                let n = decompress_into(&mut dst, &packed).expect("decompress_into");
                assert_eq!(n, sz);
                assert_eq!(dst, data);
            }
        }
    }
}

/// Text-like data with long and short repeats and an incompressible stretch,
/// so blocks of every kind appear.
fn mixed(n: usize) -> Vec<u8> {
    let mut out = sample(n / 2);
    let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
    while out.len() < n * 3 / 4 {
        x ^= x << 7;
        x ^= x >> 9;
        out.push(x as u8);
    }
    while out.len() < n {
        let k = out.len();
        let from = (x as usize) % (k / 2);
        let len = (32 + (x >> 20) as usize % 900).min(n - k);
        out.extend_from_within(from..from + len);
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    }
    out
}

fn all_levels() -> impl Iterator<Item = Level> {
    (Level::MIN.0..=Level::MAX.0).map(Level)
}

#[test]
fn every_level_roundtrips_past_64k() {
    for n in [65535, 65536, 65537, 200_000, 300_001] {
        let data = mixed(n);
        for lvl in all_levels() {
            let packed = compress(&data, lvl).unwrap();
            assert!(packed.len() <= compress_bound(n), "n={n} lvl={lvl:?}");
            let mut dst = vec![0u8; n];
            assert_eq!(decompress_into(&mut dst, &packed).unwrap(), n, "n={n} lvl={lvl:?}");
            assert!(dst == data, "mismatch n={n} lvl={lvl:?}");
            let mut short = vec![0u8; n - 1];
            assert!(decompress_into(&mut short, &packed).is_err(), "n={n} lvl={lvl:?}");
        }
    }
}

#[test]
fn encoder_reuse_matches_fresh_output() {
    let inputs = [mixed(70_000), sample(4096), vec![7u8; 100_000], mixed(16), mixed(65536)];
    for lvl in all_levels() {
        let p = Params::for_level(lvl);
        let mut e = Encoder::new(&p);
        for _ in 0..2 {
            for data in &inputs {
                let mut a = vec![0u8; compress_bound(data.len())];
                let na = e.compress_into(&mut a, data).unwrap();
                let mut b = vec![0u8; compress_bound(data.len())];
                let nb = compress_into_with(&mut b, data, &p).unwrap();
                assert!(a[..na] == b[..nb], "lvl={lvl:?} n={}", data.len());
            }
        }
    }
}

#[test]
fn small_output_buffers_fail_cleanly() {
    let data = mixed(100_000);
    for lvl in [Level::MIN, Level(0), Level(3), Level(6)] {
        let p = Params::for_level(lvl);
        let full = compress(&data, lvl).unwrap();
        let mut dst = vec![0u8; full.len()];
        assert_eq!(compress_into_with(&mut dst, &data, &p).unwrap(), full.len());
        for cap in [0, 1, full.len() / 2, full.len() - 1] {
            let mut dst = vec![0u8; cap];
            match compress_into_with(&mut dst, &data, &p) {
                Err(Error::OutputTooSmall { .. }) => {}
                r => panic!("cap={cap} lvl={lvl:?}: {r:?}"),
            }
        }
    }
}

#[test]
fn periodic_data_compresses_well() {
    for period in 1..=8 {
        let pattern: Vec<u8> = (0..period).map(|i| b'a' + i as u8).collect();
        let data: Vec<u8> = pattern.repeat(200);
        let packed = compress(&data, Level(0)).expect("compress");
        assert!(
            packed.len() < data.len() / 4,
            "period {period}: packed len {} was not < 1/4 of {}",
            packed.len(),
            data.len()
        );
        let unpacked = decompress(&packed).expect("decompress");
        assert_eq!(unpacked, data);
    }
}

#[cfg(target_os = "macos")]
#[test]
fn differential_crosscheck_apple() {
    use std::os::raw::{c_uint, c_void};
    #[link(name = "compression")]
    unsafe extern "C" {
        fn compression_decode_buffer(
            dst: *mut u8,
            dst_size: usize,
            src: *const u8,
            src_size: usize,
            scratch: *mut c_void,
            algorithm: c_uint,
        ) -> usize;

        fn compression_encode_buffer(
            dst: *mut u8,
            dst_size: usize,
            src: *const u8,
            src_size: usize,
            scratch: *mut c_void,
            algorithm: c_uint,
        ) -> usize;
    }

    let apple_decode = |src: &[u8], n: usize| {
        let mut dst = vec![0u8; n + 64];
        // SAFETY: buffers valid for their lengths; NULL scratch is allowed.
        let got = unsafe { compression_decode_buffer(dst.as_mut_ptr(), dst.len(), src.as_ptr(), src.len(), std::ptr::null_mut(), 0xE05) };
        dst.truncate(got);
        dst
    };
    let apple_encode = |src: &[u8]| {
        let mut dst = vec![0u8; src.len() + src.len() / 8 + 4096];
        // SAFETY: buffers valid for their lengths; NULL scratch is allowed.
        let got = unsafe { compression_encode_buffer(dst.as_mut_ptr(), dst.len(), src.as_ptr(), src.len(), std::ptr::null_mut(), 0xE05) };
        dst.truncate(got);
        dst
    };

    let test_inputs: Vec<Vec<u8>> = vec![
        vec![],
        vec![b'A'],
        vec![b'X'; 50],
        vec![b'X'; 500],
        b"ABCDEFGH".repeat(50),
        b"The quick brown fox jumps over the lazy dog. ".repeat(15),
        sample(2048),
        mixed(70_000),
        mixed(250_000),
    ];

    for data in &test_inputs {
        for lvl in all_levels() {
            let ours = compress(data, lvl).expect("our compress failed");
            assert!(apple_decode(&ours, data.len()) == *data, "Apple decode mismatch n={} lvl={lvl:?}", data.len());
        }
        if !data.is_empty() {
            let theirs = apple_encode(data);
            let mut dst = vec![0u8; data.len()];
            assert_eq!(decompress_into(&mut dst, &theirs).expect("decode Apple stream"), data.len());
            assert!(dst == *data, "decode of Apple stream mismatch n={}", data.len());
        }
    }
}
