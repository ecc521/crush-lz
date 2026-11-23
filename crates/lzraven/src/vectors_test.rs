// Copyright (c) 2026 Tucker Willenborg
// SPDX-License-Identifier: MPL-2.0

//! Decodes Apple-made streams of our own plaintexts and checks that together
//! they reach every grammar path a stream this small can.

#[path = "../tests/vectors/plaintexts.rs"]
mod plaintexts;

use crate::decompress::coverage::{self, HITS};

#[test]
fn apple_vectors_decode_and_cover_the_grammar() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/vectors");
    HITS.with(|h| *h.borrow_mut() = [0; coverage::LEN]);
    for (name, plain) in plaintexts::all() {
        let rav = std::fs::read(dir.join(format!("{name}.rav"))).unwrap_or_else(|e| panic!("{name}.rav: {e}"));
        let got = crate::decompress(&rav).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert!(got == plain, "{name}: decoded bytes differ");
    }
    let hits = HITS.with(|h| *h.borrow());
    let mut missing = Vec::new();
    // Distance classes 5 and 6 need matches 16 MiB away.
    for cmd in (0..=4).chain(7..16) {
        if hits[coverage::CMD + cmd] == 0 {
            missing.push(format!("cmd {cmd}"));
        }
    }
    for rung in 0..16 {
        if hits[coverage::MATCH_RUNG + rung] == 0 {
            missing.push(format!("match rung {rung}"));
        }
        if hits[coverage::REP_RUNG + rung] == 0 {
            missing.push(format!("rep rung {rung}"));
        }
    }
    for (i, what) in [
        (coverage::LAM_HIT, "matched literal, high nibble hit"),
        (coverage::LAM_MISS, "matched literal, high nibble miss"),
        (coverage::PLAIN_LIT, "plain literal"),
        (coverage::ARM64, "ARM64 filter"),
        (coverage::X86, "x86 filter"),
        (coverage::STORED, "stored block"),
    ] {
        if hits[i] == 0 {
            missing.push(what.to_string());
        }
    }
    assert!(missing.is_empty(), "not covered: {missing:?}");
}
