// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What goals know of the parts of a slice that a pattern binds.

#[derive(Drop)]
pub struct Digit {
    value: u8,
    ghost small: { value < 10 },
}

#[total]
pub fn ends(bytes: &[u8]) -> (&u8, &[u8], &u8)
    requires { 1 < length bytes.now }
    ensures { bytes.now ≡ result.0.now ∷ (result.1.now ++ [ result.2.now ]) }
{
    match bytes {
        [first, middle @ .., last] => (first, middle, last),
        _ => (&0, bytes, &0),
    }
}

#[total]
pub fn pair(bytes: &[u8]) -> (u8, u8)
    requires { length bytes.now ≡ 2 }
    ensures { bytes.now ≡ [ result.0, result.1 ] }
{
    match *bytes {
        [first, second] => (first, second),
        _ => (0, 0),
    }
}

#[total]
pub fn third(bytes: &[u8]) -> u8 {
    match bytes {
        [_, rest @ ..] if bytes.len() > 2 => rest[1],
        _ => 0,
    }
}

/// The bindings are the elements that were tested, though they are split off later.
#[total]
pub fn adjust(bytes: &mut [u8]) {
    match bytes {
        [low @ 0..=5, _, high @ 3.., .., last @ 1..] => {
            *low += 250;
            *high -= 3;
            *last -= 1;
        }
        [first, .., last] if *first < *last => *last -= *first,
        _ => {}
    }
}

#[total]
pub fn only_reads(bytes: &mut [u8]) -> u16
    ensures { bytes.new ≡ bytes.old }
{
    match bytes {
        [first, second, ..] => *first as u16 + *second as u16,
        _ => 0,
    }
}

#[total]
pub fn outer_sum(digits: &[Digit]) -> u8 {
    match digits {
        [first, .., Digit { value }] => first.value + *value,
        _ => 0,
    }
}

#[total]
pub fn clear_first(digits: &mut [&mut Digit]) {
    if let [Digit { value }, ..] = digits {
        *value = 0;
    }
}
