// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0
//! Writes tests/vectors/<name>.rav: each plaintext from
//! tests/vectors/plaintexts.rs compressed by Apple's libcompression.
//! macOS only. Run from the crate directory.

#[cfg(target_os = "macos")]
#[path = "../tests/vectors/plaintexts.rs"]
mod plaintexts;

#[cfg(target_os = "macos")]
fn main() {
    use std::os::raw::c_void;

    #[link(name = "compression")]
    unsafe extern "C" {
        fn compression_encode_buffer(d: *mut u8, dn: usize, s: *const u8, sn: usize, scratch: *mut c_void, algo: u32) -> usize;
    }
    for (name, data) in plaintexts::all() {
        let mut dst = vec![0u8; data.len() + data.len() / 8 + 4096];
        // SAFETY: buffers valid for their lengths; NULL scratch is allowed.
        let n = unsafe { compression_encode_buffer(dst.as_mut_ptr(), dst.len(), data.as_ptr(), data.len(), std::ptr::null_mut(), 0xD05) };
        assert!(n > 0, "{name}: Apple encode failed");
        std::fs::write(format!("tests/vectors/{name}.rav"), &dst[..n]).unwrap();
        println!("{name:<12} {:>8} -> {:>7}", data.len(), n);
    }
}

#[cfg(not(target_os = "macos"))]
fn main() {
    eprintln!("gen_vectors needs macOS libcompression");
}
