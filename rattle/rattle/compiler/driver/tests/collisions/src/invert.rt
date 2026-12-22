// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds a name that has a chosen id, in a few milliseconds.
//!
//! The hash takes in a byte by adding a small number, which depends on its state, and then multiplying
//! by `PRIME`. So eight bytes add a sum of small multiples of its powers, and rounding in a lattice finds
//! the multiples for any sum. About one sum in 100,000 needs only bytes that a name can have.

use base::ItemId;

const BASIS: u64 = 0xcbf2_9ce4_8422_2325;

const PRIME: u64 = 0x100_0000_01b3;

const PRIME_INVERSE: u64 = 0xce96_5057_aff6_957b;

/// Fractions have 32 bits after the point.
const HALF: i64 = 1 << 31;

/// A reduced basis of the multiples whose sum is 0, with how much of each row a sum of 1 takes, out of 2^64.
const LATTICE: [([i64; 8], u64); 8] = [
    (
        [131, -138, -113, 44, -58, 28, 54, -16],
        0xff88_bd2f_1fca_d7c9,
    ),
    (
        [-70, -10, 73, -40, -31, 19, -225, -122],
        0xff93_35d2_43b8_3c9b,
    ),
    ([92, -69, 104, 146, 34, 28, 184, -27], 0xffff_806e_ed01_030c),
    (
        [6, -27, -59, 182, -64, -121, -81, -160],
        0xffc5_9904_1763_0d70,
    ),
    (
        [-137, -72, 22, -194, 171, -63, 21, -54],
        0xffe0_41bd_e136_0a33,
    ),
    ([69, -24, -137, 68, 230, 121, 64, 5], 0xffe2_7bff_1832_16cc),
    (
        [178, -62, -63, -12, 84, 19, -152, 210],
        0x0081_0cb0_6824_4ea2,
    ),
    ([167, 140, 41, -89, 125, 25, 5, -122], 0xff9a_edc3_a2ab_caee),
];

/// What to put between `before` and `after`, to make a path with this id.
pub fn for_id(before: &str, after: &str, id: ItemId) -> String {
    extension(
        before,
        backward(id.to_bits(), &bytes_of(&format!("{after}::"))),
    )
}

/// What to put after `before`, so that the two endings give one id. For some there is nothing.
pub fn for_endings(before: &str, one: &str, other: &str) -> Option<String> {
    let (one, other) = (bytes_of(one), bytes_of(other));

    // The low bits of a hash depend only on those of its state, so this finds the state a bit at a time.
    let mut states = vec![0u64];
    for position in 0..64u32 {
        let (bit, mut longer) = (1u64.wrapping_shl(position), Vec::new());
        for low in states.iter().take(1024) {
            for state in [*low, *low | bit] {
                if (forward(state, &one) ^ forward(state, &other)) & bit == 0 {
                    longer.push(state);
                }
            }
        }
        states = longer;
    }
    Some(extension(before, *states.first()?))
}

fn extension(before: &str, end: u64) -> String {
    let (start, mut attempt) = (forward(BASIS, &bytes_of(before)), 0u64);
    loop {
        let letters = letters_of(attempt);
        if let Some(rest) = bridge(forward(start, &letters), end) {
            return letters
                .iter()
                .chain(rest.iter())
                .map(|it| *it as char)
                .collect();
        }
        attempt = attempt.wrapping_add(1);
    }
}

fn bytes_of(path: &str) -> Vec<u8> {
    let short = path.replace("::", ":");
    short
        .bytes()
        .map(|it| if it == b':' { 0xff } else { it })
        .collect()
}

fn forward(state: u64, bytes: &[u8]) -> u64 {
    bytes
        .iter()
        .fold(state, |state, it| (state ^ *it as u64).wrapping_mul(PRIME))
}

fn backward(state: u64, bytes: &[u8]) -> u64 {
    bytes.iter().rev().fold(state, |state, it| {
        state.wrapping_mul(PRIME_INVERSE) ^ *it as u64
    })
}

fn letters_of(mut number: u64) -> [u8; 6] {
    let mut letters = [0u8; 6];
    for letter in letters.iter_mut() {
        *letter = b'a'.wrapping_add((number % 16) as u8);
        number /= 16;
    }
    letters
}

/// Eight bytes of a name that take the hash from `state` to `end`.
fn bridge(mut state: u64, end: u64) -> Option<[u8; 8]> {
    let sum = end
        .wrapping_sub(forward(state, &[0; 8]))
        .wrapping_mul(PRIME_INVERSE);

    let mut bytes = [0u8; 8];
    for index in 0..8 {
        let low = (state % 256) as i64;
        let byte = u8::try_from(low ^ low.wrapping_add(multiple(sum, index))).ok()?;
        if !byte.is_ascii_alphanumeric() {
            return None;
        }
        bytes[index] = byte;
        state = forward(state, &[byte]);
    }
    Some(bytes)
}

fn multiple(sum: u64, index: usize) -> i64 {
    // It starts at a half, so that the last shift rounds.
    let mut total = HALF;
    for (row, share) in LATTICE.iter() {
        let shifted = sum.wrapping_mul(*share).wrapping_add(1 << 63) / 0x1_0000_0000;
        let fraction = (shifted as i64).wrapping_sub(HALF);
        total = total.wrapping_add(fraction.wrapping_mul(row[index % 8]));
    }
    total >> 32
}
