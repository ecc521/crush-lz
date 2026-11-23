// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

#![allow(dead_code)]

#[cfg(target_os = "macos")]
mod ffi {
    use std::os::raw::c_void;

    #[link(name = "compression")]
    unsafe extern "C" {
        fn compression_encode_buffer(d: *mut u8, dn: usize, s: *const u8, sn: usize, scratch: *mut c_void, algo: u32) -> usize;
        fn compression_decode_buffer(d: *mut u8, dn: usize, s: *const u8, sn: usize, scratch: *mut c_void, algo: u32) -> usize;
    }

    const LZRAVEN: u32 = 0xD05;

    pub fn apple_encode(src: &[u8]) -> Vec<u8> {
        let mut dst = vec![0u8; src.len() + src.len() / 16 + 4096];
        // SAFETY: both buffers are valid for their lengths; NULL scratch is allowed.
        let n = unsafe { compression_encode_buffer(dst.as_mut_ptr(), dst.len(), src.as_ptr(), src.len(), std::ptr::null_mut(), LZRAVEN) };
        assert!(n > 0 || src.is_empty(), "Apple encode failed");
        dst.truncate(n);
        dst
    }

    /// Decodes with a buffer one byte larger than `expect`, so a stream that
    /// decodes long is caught. Returns None when Apple reports failure.
    pub fn apple_decode(src: &[u8], expect: usize) -> Option<Vec<u8>> {
        let mut dst = vec![0u8; expect + 1];
        // SAFETY: both buffers are valid for their lengths; NULL scratch is allowed.
        let n = unsafe { compression_decode_buffer(dst.as_mut_ptr(), dst.len(), src.as_ptr(), src.len(), std::ptr::null_mut(), LZRAVEN) };
        if n == 0 && expect != 0 {
            return None;
        }
        dst.truncate(n);
        Some(dst)
    }
}

#[cfg(target_os = "macos")]
pub use ffi::*;

/// Deterministic pseudo-random bytes.
pub fn noise(n: usize, seed: u64) -> Vec<u8> {
    let mut x = seed | 1;
    (0..n)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x >> 24) as u8
        })
        .collect()
}
