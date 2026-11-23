// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0
//! The crushlzmesh.h C API over the safe `lzmesh` crate. The only unsafe code
//! turns the caller's pointers into slices.

#![allow(clippy::missing_safety_doc)]

use std::cell::RefCell;
use std::os::raw::{c_int, c_void};

use lzmesh::{Decoder, Encoder, Error, Level, Params, Strategy};

thread_local! {
    // Kept per thread so repeated calls skip allocating and clearing tables.
    static ENC: RefCell<Option<(Params, Encoder)>> = const { RefCell::new(None) };
    static DEC: RefCell<Decoder> = RefCell::new(Decoder::new());
}

#[repr(C)]
pub struct CParams {
    strategy: c_int,
    hash_bits: c_int,
    max_depth: c_int,
    lookahead: c_int,
    search_depth: c_int,
    iterations: c_int,
}

fn to_c(p: &Params) -> CParams {
    CParams {
        strategy: match p.strategy {
            Strategy::Fast => 1,
            Strategy::Lazy => 2,
            Strategy::Optimal => 3,
        },
        hash_bits: p.hash_bits as c_int,
        max_depth: p.max_depth as c_int,
        lookahead: p.lookahead as c_int,
        search_depth: p.search_depth as c_int,
        iterations: p.iterations as c_int,
    }
}

fn from_c(c: &CParams) -> Option<Params> {
    // The encoder clamps out-of-range values; negative ones count as 0.
    let u = |v: c_int| Some(v.max(0) as u32);
    Some(Params {
        strategy: match c.strategy {
            1 => Strategy::Fast,
            2 => Strategy::Lazy,
            3 => Strategy::Optimal,
            _ => return None,
        },
        hash_bits: u(c.hash_bits)?,
        max_depth: u(c.max_depth)?,
        lookahead: u(c.lookahead)?,
        search_depth: u(c.search_depth)?,
        iterations: u(c.iterations)?,
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn crushlzmesh_encode_bound(src_size: usize) -> usize {
    lzmesh::compress_bound(src_size)
}

#[unsafe(no_mangle)]
pub extern "C" fn crushlzmesh_encode_scratch_buffer_size(_params: *const CParams) -> usize {
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn crushlzmesh_params_for_level(level: c_int, out: *mut CParams) -> c_int {
    if out.is_null() {
        return -1;
    }
    // SAFETY: the caller passes a valid, writable params struct.
    unsafe { out.write(to_c(&Params::for_level(Level(level)))) };
    0
}

/// # Safety
/// `src`/`dst` must be valid for `src_size`/`dst_size` bytes (or null with size 0).
unsafe fn slices<'a>(dst: *mut u8, dst_size: usize, src: *const u8, src_size: usize) -> (&'a mut [u8], &'a [u8]) {
    // SAFETY: per the function contract.
    unsafe {
        let d = if dst_size == 0 { &mut [][..] } else { std::slice::from_raw_parts_mut(dst, dst_size) };
        let s = if src_size == 0 { &[][..] } else { std::slice::from_raw_parts(src, src_size) };
        (d, s)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn crushlzmesh_encode_buffer(
    dst: *mut u8,
    dst_size: usize,
    src: *const u8,
    src_size: usize,
    _scratch: *mut c_void,
    params: *const CParams,
) -> usize {
    // SAFETY: the caller's params pointer is valid or null.
    let p = match unsafe { params.as_ref() } {
        None => Params::for_level(Level::DEFAULT),
        Some(c) => match from_c(c) {
            Some(p) => p,
            None => return 0,
        },
    };
    // SAFETY: the caller's buffers are valid for their sizes.
    let (d, s) = unsafe { slices(dst, dst_size, src, src_size) };
    ENC.with_borrow_mut(|slot| {
        if slot.as_ref().is_none_or(|(q, _)| *q != p) {
            *slot = Some((p, Encoder::new(&p)));
        }
        slot.as_mut().unwrap().1.compress_into(d, s).unwrap_or(0)
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn crushlzmesh_decode_buffer(
    dst: *mut u8,
    dst_size: usize,
    src: *const u8,
    src_size: usize,
    decoded_size: *mut usize,
) -> c_int {
    // SAFETY: the caller's buffers are valid for their sizes.
    let (d, s) = unsafe { slices(dst, dst_size, src, src_size) };
    let (rc, n) = match DEC.with_borrow_mut(|dec| dec.decompress_into(d, s)) {
        Ok(n) => (0, n),
        Err(Error::OutputTooSmall { written }) => (-2, written),
        Err(_) => (-1, 0),
    };
    if !decoded_size.is_null() {
        // SAFETY: a non-null decoded_size is writable.
        unsafe { decoded_size.write(n) };
    }
    rc
}
