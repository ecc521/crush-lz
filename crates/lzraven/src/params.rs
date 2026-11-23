// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

use crate::error::Error;

/// Compression level; higher is smaller and slower.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Level(pub i32);

impl Level {
    pub const MIN: Level = Level(-5);
    pub const DEFAULT: Level = Level(0);
    pub const MAX: Level = Level(6);
}

impl Default for Level {
    fn default() -> Self {
        Level::DEFAULT
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Strategy {
    /// Lazy parse over a hash chain.
    Lazy,
    /// Optimal parse over a hash chain.
    Chain,
    /// Optimal parse over a binary tree.
    Tree,
}

/// Encoder settings for one level.
#[derive(Debug, Clone, Copy)]
pub struct Params {
    pub strategy: Strategy,
    /// Candidates visited per position.
    pub depth: u32,
    /// Match length at which the search stops and takes the match.
    pub nice: u32,
    /// Largest match distance, in bytes.
    pub window: u32,
    /// Whether the optimal parse tries rep/match + literal + rep0 edges.
    pub combos: bool,
}

impl Params {
    pub fn for_level(level: Level) -> Result<Self, Error> {
        use Strategy::*;
        let (strategy, depth, nice) = match level.0 {
            -5 => (Lazy, 4, 16),
            -4 => (Lazy, 16, 32),
            -3 => (Lazy, 64, 64),
            -2 => (Chain, 4, 24),
            -1 => (Chain, 8, 32),
            0 => (Tree, 8, 32),
            1 => (Tree, 12, 48),
            2 => (Tree, 24, 64),
            3 => (Tree, 32, 96),
            4 => (Tree, 64, 128),
            5 => (Tree, 96, 192),
            6 => (Tree, 128, 273),
            l => return Err(Error::InvalidLevel(l)),
        };
        Ok(Self { strategy, depth, nice, window: 1 << 24, combos: true })
    }
}
