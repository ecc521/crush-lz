// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0
//! Apple LZMESH (`COMPRESSION_LZMESH`, 0xE05) encoder and decoder in safe Rust.
//! Streams decode with macOS `libcompression`, and the decoder reads Apple's
//! own streams.

#![forbid(unsafe_code)]
// Hot loops index several parallel tables by one counter.
#![allow(clippy::needless_range_loop, clippy::too_many_arguments)]

mod block;
mod decode;
mod encode;
mod error;
mod fast;
mod huff;
mod optimal;
mod params;

pub use decode::{decoded_len, decompress, decompress_into, Decoder};
pub use encode::{compress, compress_bound, compress_into_with, compress_with, Encoder};
pub use error::Error;
pub use params::{Level, Params, Strategy};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_empty() {
        let empty = b"";
        let enc = compress(empty, Level::DEFAULT).expect("encode failed");
        let dec = decompress(&enc).expect("decode failed");
        assert_eq!(dec, empty);
    }

    #[test]
    fn roundtrip_short() {
        let data = b"Hello world!";
        let enc = compress(data, Level::DEFAULT).expect("encode failed");
        let dec = decompress(&enc).expect("decode failed");
        assert_eq!(dec, data);
    }

    #[test]
    fn roundtrip_repeats() {
        let patterns: Vec<Vec<u8>> = vec![
            vec![b'A'; 500],
            b"The quick brown fox jumps over the lazy dog. ".repeat(20),
            b"01234567".repeat(40),
            b"ab".repeat(100),
            (0..256u32).map(|i| (i % 7) as u8).collect(),
        ];
        for data in &patterns {
            for l in [Level::MIN, Level(-1), Level::DEFAULT, Level(1), Level(5), Level::MAX] {
                let enc = compress(data, l).expect("encode failed");
                let dec = decompress(&enc).expect("decode failed");
                assert_eq!(&dec, data, "Mismatch at level {:?}", l);
            }
        }
    }
}
