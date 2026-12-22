// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Block comments, raw strings, and a float that ends in its point.

macro_rules! inner {
    (/* ) */ $pair:ident $index:tt) => { /* } */ $pair.0.$index };
}

fn rank(text: &str, bytes: &[u8]) -> u8 {
    match (text, bytes) {
        (r"\", _) => 1,
        (_, br#""}"#) => 2,
        _ => 3,
    }
}

fn main() -> u8 {
    /* A comment can hold } and /* another */ one. */ fn half() -> f64 {
        1. / 2.
    }

    let pair = ((5u8, 6u8), ());
    let is_right = rank("\\", b"") == 1
        && rank(r##""#"##, b"\"}") == 2
        && rank(r"\n", br"\") == 3
        && half() == 0.5
        && inner!(pair 1) == 6;
    !is_right as u8
}
