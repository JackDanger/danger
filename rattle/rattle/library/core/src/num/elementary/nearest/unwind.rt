// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compares multiples of two series, however near they are.
//!
//! The limbs hold the difference of the first k terms, over `t^k / k!`. That divisor falls to 0, so they overflow
//! at last, with the sign of the whole difference.

use super::limbs::{add, complement, scale};
use super::marks::digits_and_twos;
use super::series::Series;
use crate::intrinsics::{max, min};

/// A series times a mark.
type Side = (Series, u64);

/// Digits, and the power of two that they are multiplied by.
type Weight = (u64, u64);

pub(super) fn exceeds(t: u64, left: Side, right: Side) -> bool
    requires marks { specs.series.AreMarks t left.1 right.1 }
    requires apart { specs.series.IsApart 16400 (specs.series.excess t left right) }
    ensures { specs.series.HasSign result (specs.series.excess t left right) }
{
    if let Some(it) = compare::<7>(t, left, right) {
        return it;
    }
    if let Some(it) = compare::<24>(t, left, right) {
        return it;
    }
    if let Some(it) = compare::<48>(t, left, right) {
        return it;
    }
    exceeds_at_last::<16400>(t, left, right)
}

fn compare<const LIMBS: usize>(t: u64, left: Side, right: Side) -> Option<bool>
    requires { specs.series.AreMarks t left.1 right.1 × (LIMBS ≤ 250000) }
    ensures { specs.series.MayHaveSign result (specs.series.excess t left right) }
{
    if surely_exceeds(&mut [0; LIMBS], t, left, right) {
        return Some(true);
    }
    if surely_exceeds(&mut [0; LIMBS], t, right, left) {
        return Some(false);
    }
    None
}

/// The sides are so far apart that this many limbs decide. No argument is known to get here.
#[inline(never)]
pub(super) fn exceeds_at_last<const LIMBS: usize>(t: u64, left: Side, right: Side) -> bool
    requires count { (68 ≤ LIMBS) × (LIMBS ≤ 250000) }
    requires marks { specs.series.AreMarks t left.1 right.1 }
    requires apart { specs.series.IsApart LIMBS (specs.series.excess t left right) }
    ensures { specs.series.HasSign result (specs.series.excess t left right) }
{
    surely_exceeds(&mut [0; LIMBS], t, left, right)
}

/// Each step rounds down, so it may miss an excess that is too small for the limbs. They start as 0.
fn surely_exceeds(limbs: &mut [u64], t: u64, left: Side, right: Side) -> bool
    requires marks { specs.series.AreMarks t left.1 right.1 }
    requires room { specs.limbs.AreZeros limbs.old × (length limbs.old ≤ 250000) }
    ensures { specs.series.IsSure result (length limbs.old) (specs.series.excess t left right) }
{
    let Some((gain, loss)) = weights(limbs.len(), t, left.1, right.1) else {
        return false;
    };
    let (digits, twos) = digits_and_twos(t);

    let (mut is_negative, mut k) = (false, 0);
    while k < 0x100_0000 {
        is_negative = add_term(limbs, is_negative, left.0, k, false, gain);
        is_negative = add_term(limbs, is_negative, right.0, k, true, loss);
        k += 1;
        add(limbs, is_negative as u64, 0);
        if !scale(limbs, 1075 - twos, k, digits) {
            return !is_negative;
        }
    }
    false
}

/// The two marks' digits, and how far up the limbs they go. The greater leaves room for a factor of e^t, and
/// another of the digits of `t`.
fn weights(limbs: usize, t: u64, left: u64, right: u64) -> Option<(Weight, Weight)>
    requires { specs.series.AreMarks t left right × (limbs ≤ 250000) }
    ensures { specs.series.Weighs result limbs t left right }
{
    let ((gain, up), (loss, down)) = (digits_and_twos(left), digits_and_twos(right));
    let growth: u64 = 1 << digits_and_twos(t).1.saturating_sub(1022);
    let highest = max(up, down) + 3 * growth + 110;
    let bits = limbs as u64 * 64;
    if bits + min(up, down) < highest {
        return None;
    }
    Some(((gain, bits + up - highest), (loss, bits + down - highest)))
}

/// Adds the weight with the sign of that term, or its opposite, and returns whether the sum is negative.
/// The limbs of a negative number hold its size less 1.
fn add_term(
    limbs: &mut [u64],
    is_negative: bool,
    series: Series,
    k: u64,
    is_opposite: bool,
    weight: Weight,
) -> bool
    requires { specs.series.HasRoom limbs.old weight }
    ensures { specs.series.Adds limbs.old is_negative series k is_opposite weight limbs.new result }
{
    let (digits, twos) = weight;
    if !series.has(k) {
        return is_negative;
    }
    if (series.subtracts(k) != is_opposite) == is_negative {
        add(limbs, digits, twos);
        return is_negative;
    }

    complement(limbs);
    if add(limbs, digits, twos) > 0 {
        return !is_negative;
    }
    complement(limbs);
    is_negative
}
