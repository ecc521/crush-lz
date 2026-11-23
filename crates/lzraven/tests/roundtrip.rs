// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

mod common;

use lzraven::{Level, compress, compress_bound, compress_into, decompress, decompress_into};

fn samples() -> Vec<Vec<u8>> {
    let mut text = Vec::new();
    for i in 0..4000u32 {
        text.extend_from_slice(format!("line {i}: the value is {} and {}\n", i * 7 % 13, i ^ 0x55).as_bytes());
    }
    vec![
        Vec::new(),
        b"H".to_vec(),
        b"Hello world!".to_vec(),
        vec![b'A'; 63],
        vec![b'A'; 64],
        vec![b'A'; 65],
        vec![0; 2000],
        b"The quick brown fox jumps over the lazy dog. ".repeat(40),
        b"ab".repeat(300),
        (0..256u32).map(|i| (i % 7) as u8).collect(),
        common::noise(5000, 3),
        text,
    ]
}

fn levels() -> impl Iterator<Item = Level> {
    (Level::MIN.0..=Level::MAX.0).map(Level)
}

#[test]
fn roundtrip_every_level() {
    for data in samples() {
        for l in levels() {
            let enc = compress(&data, l).unwrap();
            assert!(enc.len() <= compress_bound(data.len()));
            assert_eq!(decompress(&enc).unwrap(), data, "level {l:?} len {}", data.len());
        }
    }
}

#[test]
fn multi_block_and_stored_blocks() {
    // A compressible block, an incompressible one, then a short tail.
    let mut data = b"0123456789abcdef".repeat(40_000);
    data.extend(common::noise(600_000, 9));
    data.extend(b"tail tail tail".repeat(100));
    for l in [Level::MIN, Level::DEFAULT, Level::MAX] {
        let enc = compress(&data, l).unwrap();
        assert_eq!(decompress(&enc).unwrap(), data);
        let mut exact = vec![0u8; data.len()];
        assert_eq!(decompress_into(&mut exact, &enc).unwrap(), data.len());
        assert_eq!(exact, data);
        let mut short = vec![0u8; data.len() - 1];
        assert!(decompress_into(&mut short, &enc).is_err());
    }
}

#[test]
fn compress_into_rejects_small_buffer() {
    let data = vec![7u8; 1000];
    let mut dst = vec![0u8; 10];
    assert!(compress_into(&mut dst, &data, Level::DEFAULT).is_err());
}

#[test]
fn bad_level() {
    assert!(compress(b"x", Level(Level::MAX.0 + 1)).is_err());
}

#[test]
fn hostile_inputs_fail_cleanly() {
    let data = b"some text some text some text, more text".repeat(200);
    let enc = compress(&data, Level::DEFAULT).unwrap();
    for cut in 0..enc.len() {
        let _ = decompress(&enc[..cut]);
    }
    let mut x = 1u32;
    for i in 0..enc.len() * 8 {
        let mut e = enc.clone();
        e[i / 8] ^= 1 << (i % 8);
        x = x.wrapping_mul(1664525).wrapping_add(1013904223);
        let _ = decompress(&e);
    }
    // A header promising many blocks must not allocate ahead of decoding.
    let mut bogus = enc[..8].to_vec();
    for _ in 0..20_000 {
        bogus.extend_from_slice(&(0xFFFF_F000u32).to_le_bytes());
    }
    assert!(decompress(&bogus).is_err());
}

#[cfg(target_os = "macos")]
#[test]
fn apple_decodes_ours() {
    for data in samples() {
        for l in levels() {
            let enc = compress(&data, l).unwrap();
            let got = common::apple_decode(&enc, data.len()).expect("Apple rejected our stream");
            assert_eq!(got, data, "level {l:?} len {}", data.len());
        }
    }
}

#[cfg(target_os = "macos")]
#[test]
fn we_decode_apple() {
    for data in samples() {
        if data.is_empty() {
            continue;
        }
        let enc = common::apple_encode(&data);
        assert_eq!(decompress(&enc).unwrap(), data);
    }
}
