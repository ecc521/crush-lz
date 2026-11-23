// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

/// A compression level from [`Level::MIN`] to [`Level::MAX`]; others clamp.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Level(pub i32);

impl Level {
    pub const MIN: Level = Level(-2);
    pub const MAX: Level = Level(10);
    pub const DEFAULT: Level = Level(0);
}

impl Default for Level {
    fn default() -> Self {
        Level::DEFAULT
    }
}

/// How the encoder parses its input into literals and matches.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Strategy {
    /// Three hash tables and the four reps probed at each position, with an
    /// optional one-step lazy check.
    Fast,
    /// Hash chains or rows, with lazy matching.
    Lazy,
    /// Optimal parse over a binary-tree match finder.
    Optimal,
}

/// Encoder settings. [`Params::for_level`] gives each level's values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Params {
    pub strategy: Strategy,
    /// log2 of the main hash table's entry count, 10 to 22.
    pub hash_bits: u32,
    /// Lazy: candidates followed per position, 1 to 1024. Fast: positions
    /// indexed inside each match, counted from each end.
    pub max_depth: u32,
    /// Fast: log2 of the literal run that adds one byte to the search step.
    /// Optimal: a match this long is taken without further search.
    pub lookahead: u32,
    /// Optimal: binary-tree nodes visited per position, 1 to 1024. Fast: a
    /// match shorter than this is checked against the next position (0 for
    /// greedy).
    pub search_depth: u32,
    /// Pricing passes for a single-chunk input (Optimal), 1 to 8.
    pub iterations: u32,
}

impl Params {
    pub fn for_level(level: Level) -> Params {
        let l = level.0.clamp(Level::MIN.0, Level::MAX.0);
        let base = Params { strategy: Strategy::Lazy, hash_bits: 16, max_depth: 1, lookahead: 0, search_depth: 0, iterations: 1 };
        match l {
            -2 => Params { strategy: Strategy::Fast, hash_bits: 14, max_depth: 2, lookahead: 3, search_depth: 0, ..base },
            -1 => Params { strategy: Strategy::Fast, hash_bits: 16, max_depth: 8, lookahead: 6, search_depth: 0, ..base },
            0 => Params { strategy: Strategy::Fast, hash_bits: 16, max_depth: 8, lookahead: 6, search_depth: 12, ..base },
            1..=5 => {
                const HB: [u32; 5] = [17, 17, 17, 18, 18];
                const DEPTH: [u32; 5] = [2, 4, 8, 24, 64];
                let i = (l - 1) as usize;
                Params { hash_bits: HB[i], max_depth: DEPTH[i], ..base }
            }
            _ => {
                const HB: [u32; 5] = [17, 17, 18, 18, 18];
                const DEPTH: [u32; 5] = [8, 16, 16, 32, 128];
                const NICE: [u32; 5] = [64, 96, 128, 128, 192];
                const ITERS: [u32; 5] = [1, 1, 2, 3, 3];
                let i = (l - 6) as usize;
                Params { strategy: Strategy::Optimal, hash_bits: HB[i], search_depth: DEPTH[i], lookahead: NICE[i], iterations: ITERS[i], ..base }
            }
        }
    }
}
