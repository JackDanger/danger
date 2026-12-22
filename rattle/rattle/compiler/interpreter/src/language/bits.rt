// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moving the bits of a number. Place 0 is the lowest. See `Bits.antt`.

pub(crate) fn bit_at(bits: u128, place: u32) -> bool {
    bits.unbounded_shr(place) & 1 == 1
}

/// How many of the places below this one are set.
fn rank(mask: u128, place: u32) -> u32 {
    (mask & !u128::MAX.unbounded_shl(place)).count_ones()
}

/// The low bits, spread over the places where the mask is set.
pub(crate) fn deposited(bits: u128, mask: u128) -> u128 {
    let mut spread = 0;
    for place in 0..128u32 {
        if bit_at(mask, place) && bit_at(bits, rank(mask, place)) {
            spread |= 1 << place;
        }
    }
    spread
}

/// The bits where the mask is set, packed into the low places.
pub(crate) fn extracted(bits: u128, mask: u128) -> u128 {
    let mut packed = 0;
    for place in 0..128u32 {
        if bit_at(mask & bits, place) {
            packed |= 1u128.unbounded_shl(rank(mask, place));
        }
    }
    packed
}

/// A product whose additions are exclusive ors: its low bits, and those from `width` up.
pub(crate) fn carryless_product(width: u32, a: u128, b: u128) -> (u128, u128) {
    let (mut low, mut high) = (0, 0);
    for place in 0..width {
        if bit_at(b, place) {
            low ^= a.unbounded_shl(place);
            high ^= a.unbounded_shr(width - place);
        }
    }
    (low, high)
}

/// Shifts `high` and `low` to the right as one number, by at most the width of one. The caller
/// keeps only that many bits.
pub(crate) fn funnel_right(width: u32, high: u128, low: u128, amount: u32) -> u128
    requires { amount ≤ width }
{
    high.unbounded_shl(width - amount) | low.unbounded_shr(amount)
}

pub(crate) fn funnel_left(width: u32, high: u128, low: u128, amount: u32) -> u128
    requires { amount ≤ width }
{
    funnel_right(width, high, low, width - amount)
}
