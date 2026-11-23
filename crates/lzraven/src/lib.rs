// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

//! Apple LZRAVEN (`COMPRESSION_LZRAVEN`, `0xD05`) encoder and decoder.

#![forbid(unsafe_code)]

mod bcj;
mod cdf;
mod coder;
mod compress;
mod constants;
mod decompress;
mod error;
mod grammar;
mod lazy;
mod matchfind;
mod model;
mod opt;
mod params;
mod price;
mod rans;
#[cfg(test)]
mod vectors_test;

pub use compress::{compress, compress_bound, compress_into};
pub use decompress::{decompress, decompress_into};
pub use error::Error;
pub use params::{Level, Params};
