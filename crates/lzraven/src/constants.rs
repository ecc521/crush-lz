// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

pub(crate) const LZRAVEN_MAGIC: u32 = 0xECCA002B;
pub(crate) const LZRAVEN_BLOCK_SIZE: usize = 0x80000; // 512 KiB
pub(crate) const LZRAVEN_MAX_BLOCKS: usize = 8192;
pub(crate) const LZR_TAIL: usize = 32;
pub(crate) const LZR_M: u32 = 16384;
pub(crate) const LZR_LADDER_MAX: u32 = 330;

pub(crate) const LZR_LO_TARGET: [u16; 16] = [
    32, 64, 96, 128, 160, 192, 224, 256,
    288, 320, 352, 384, 416, 448, 480, 512,
];

pub(crate) const LZR_HI_TARGET: [[u16; 16]; 2] = [
    [
        15967, 15999, 16031, 16063, 16095, 16127, 16159, 16191,
        16223, 16255, 16287, 16319, 16351, 16383, 16415, 16447,
    ], // rate 6
    [
        16031, 16063, 16095, 16127, 16159, 16191, 16223, 16255,
        16287, 16319, 16351, 16383, 16415, 16447, 16479, 16511,
    ], // rate 7
];

pub(crate) const LZR_LIT_STATE_COUNT: [u8; 16] = [
    17, 1, 1, 1, 1, 1, 1, 17, 17, 1, 1, 1, 1, 1, 1, 1,
];

pub(crate) const LZR_MAT_STATE_COUNT: [u8; 16] = [
    17, 17, 17, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
];

pub(crate) const LZR_LIT_LAM_CTX: [u8; 16] = [
    4, 3, 3, 2, 1, 2, 1, 2, 1, 0, 0, 0, 0, 0, 4, 4,
];

pub(crate) const LZR_LIT_ROW: [u8; 16] = [
    0, 0, 0, 2, 3, 1, 5, 1, 7, 4, 6, 8, 6, 8, 0, 0,
];
