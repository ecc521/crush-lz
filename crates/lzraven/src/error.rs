// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    InvalidMagic,
    InvalidParams,
    Truncated,
    BadFraming,
    OutputTooSmall,
    TooManyBlocks,
    DistanceOutOfRange,
    Corrupt,
    InvalidLevel(i32),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::InvalidMagic => write!(f, "bad stream magic"),
            Error::InvalidParams => write!(f, "reserved params bits set"),
            Error::Truncated => write!(f, "truncated stream"),
            Error::BadFraming => write!(f, "bad block framing"),
            Error::OutputTooSmall => write!(f, "output buffer too small"),
            Error::TooManyBlocks => write!(f, "stream exceeds the block limit"),
            Error::DistanceOutOfRange => write!(f, "match distance out of range"),
            Error::Corrupt => write!(f, "corrupt entropy-coded block"),
            Error::InvalidLevel(l) => write!(f, "invalid compression level: {l}"),
        }
    }
}

impl std::error::Error for Error {}
