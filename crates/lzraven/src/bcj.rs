// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

pub(crate) const LZRAVEN_BCJ_MIN_CHUNK: usize = 64;

#[inline(always)]
fn rd32(p: &[u8]) -> u32 {
    u32::from_le_bytes(p[..4].try_into().unwrap())
}

#[inline(always)]
fn wr32(p: &mut [u8], v: u32) {
    p[..4].copy_from_slice(&v.to_le_bytes());
}

pub(crate) fn arm64(buf: &mut [u8], phase: usize, base_off: u64, encode: bool) {
    let len = buf.len();
    if len < LZRAVEN_BCJ_MIN_CHUNK || len < 4 {
        return;
    }
    let phase = phase & 3;
    let last = len - 4;

    let mut off = phase;
    while off <= last {
        let w = rd32(&buf[off..]);
        let pos = base_off + off as u64;

        if (w & 0xFC000000) == 0x94000000 {
            // BL
            if ((w.wrapping_add(0x00800000)) & 0x03000000) == 0 {
                let delta = (pos >> 2) as u32;
                let t = if encode {
                    w.wrapping_add(delta)
                } else {
                    w.wrapping_sub(delta)
                } & 0x00FFFFFF;
                let s = (t >> 23) & 1;
                wr32(&mut buf[off..], 0x94000000 | (s << 25) | (s << 24) | t);
            }
        } else if (w & 0x9F000000) == 0x90000000 {
            // ADRP
            if ((w.wrapping_add(0x00400000)) & 0x00800000) == 0 {
                let immlo = (w >> 29) & 3;
                let immhi = (w >> 5) & 0x7FFFF;
                let delta = (pos >> 12) as u32;

                let (nlo, nhi) = if encode {
                    let nat = ((immhi & 0x3FFFF) << 2) | immlo;
                    let v = nat.wrapping_add(delta) & 0x000FFFFF;
                    let nlo = (v >> 18) & 3;
                    let nhi = (v & 0x3FFFF) | (((v >> 17) & 1) << 18);
                    (nlo, nhi)
                } else {
                    let u = (immlo << 18) | (immhi & 0x3FFFF);
                    let v = u.wrapping_sub(delta) & 0x000FFFFF;
                    let nlo = v & 3;
                    let nhi = ((v >> 2) & 0x3FFFF) | (((v >> 19) & 1) << 18);
                    (nlo, nhi)
                };
                wr32(
                    &mut buf[off..],
                    (w & 0x9000001F) | (nlo << 29) | (nhi << 5),
                );
            }
        }
        off += 4;
    }
}

pub(crate) fn x86(buf: &mut [u8], base_off: u64, encode: bool) {
    let len = buf.len();
    if len < LZRAVEN_BCJ_MIN_CHUNK || len < 5 {
        return;
    }
    let last = len - 5;
    let mut p = 0;

    while p <= last {
        if (buf[p] & 0xFE) != 0xE8 {
            p += 1;
            continue;
        }
        let q = p + 1;
        if buf[q + 3] != 0x00 && buf[q + 3] != 0xFF {
            p += 4;
            continue;
        }
        let pos = (base_off + q as u64) as u32;

        if encode {
            let a = (rd32(&buf[q..]).wrapping_add(pos)) & 0x01FFFFFF;
            buf[q] = ((a >> 16) & 0xFF) as u8;
            buf[q + 1] = ((a >> 8) & 0xFF) as u8;
            buf[q + 2] = (a & 0xFF) as u8;
            buf[q + 3] = if ((a >> 24) & 1) != 0 { 0xFF } else { 0x00 };
        } else {
            let mut a = ((buf[q] as u32) << 16)
                | ((buf[q + 1] as u32) << 8)
                | (buf[q + 2] as u32);
            a |= (buf[q + 3] as u32 & 1) << 24;
            let mut r = a.wrapping_sub(pos) & 0x01FFFFFF;
            if (r & 0x01000000) != 0 {
                r |= 0xFE000000;
            }
            wr32(&mut buf[q..], r);
        }
        p += 5;
    }
}
