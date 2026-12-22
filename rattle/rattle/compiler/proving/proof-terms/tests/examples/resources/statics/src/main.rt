// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Strings, constants and statics, which need no description.

#![total]

#[derive(Clone, Copy)]
struct Point {
    x: u8,
    y: isize,
}

#[derive(Drop)]
struct Sizes {
    each: [usize; 4],
    spare: Option<Box<u8>>,
}

static START: Point = Point { x: 5, y: -4 };
static NEAREST: &Point = &START;

const NAME: &str = "rattle";
const WORDS: &[(&str, bool)] = &[("yes", true), ("", false)];

/// The compiler runs this loop, so it has no goals.
const SIZES: Sizes = {
    let (mut each, mut i) = ([1; 4], 1);
    while i < 4 {
        each[i] = 2 * each[i - 1];
        i += 1;
    }
    Sizes { each, spare: None }
};

fn or_default<'a>(given: Option<&'a str>) -> &'a str {
    match given {
        Some(text) => text,
        None => "none",
    }
}

fn three() -> usize
    ensures { result ≡ 3 }
{
    let bytes: &[u8] = b"abc";
    bytes.len()
}

fn pairs() -> &'static [(u8, i32)] {
    &[(0, 1), (2, -3)]
}

fn constants() -> (&'static str, &'static [(&'static str, bool)], Sizes) {
    (NAME, WORDS, SIZES)
}

fn main() -> u8
    ensures { result ≡ 6 }
{
    NEAREST.x + 1
}
