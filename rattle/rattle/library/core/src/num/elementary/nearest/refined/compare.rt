// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a function's value is above a mark, or `None` if N limbs are too few to tell. Arguments are marks too.
//!
//! None of these needs a table, or a constant that grows with N.

use super::fraction::{Fraction, mul_add};
use super::scaled::Scaled;
use crate::intrinsics::truncating_cast;
use crate::marker::Model;
use crate::num::elementary::nearest::marks::digits_and_twos;
use crate::num::elementary::quarter_turns::{self, turns_of};

/// `base^exponent`. Where the exponent is p / q, it compares `base^p` with `value^q`.
pub(super) fn power<const N: usize>(
    base: u64,
    is_negative: bool,
    exponent: u64,
    value: u64,
) -> Option<bool>
    requires count { specs.fractions.IsCount N }
    requires marks {
        specs.marks.IsPositive base × specs.comparisons.IsModerate exponent × specs.marks.IsPositive value
    }
    ensures { specs.comparisons.Orders N (specs.comparisons.power base is_negative exponent) value result }
{
    let (p, q) = ratio(exponent);
    let left = Scaled::<N>::of_mark(base).power(p);
    let right = Scaled::<N>::of_mark(value).power(q);
    let lost = (p + q).ilog2() as u64 + 8;
    if is_negative {
        let one = Scaled {
            fraction: Fraction::zero().lack(),
            halvings: 1024 * (p + q),
        };
        return one.exceeds(left.times(right), lost);
    }
    let left = Scaled {
        fraction: left.fraction,
        halvings: left.halvings + 1024 * q,
    };
    left.exceeds(
        Scaled {
            fraction: right.fraction,
            halvings: right.halvings + 1024 * p,
        },
        lost,
    )
}

/// The mark in lowest terms.
pub(super) fn ratio(mark: u64) -> (u128, u128)
    requires { specs.comparisons.IsModerate mark }
    ensures { specs.comparisons.IsRatio mark result.0 result.1 }
{
    let (odd, twos) = odd_and_twos(mark);
    if twos < 1075 {
        return (odd as u128, 1 << 1075 - twos);
    }
    (odd as u128 * (1 << twos - 1075), 1)
}

/// The mark is at `odd * 2^(twos - 1075)`.
#[inline]
pub(super) fn odd_and_twos(mark: u64) -> (u64, u128)
    requires { specs.marks.IsPositive mark }
    ensures { specs.comparisons.IsOddPart mark result.0 result.1 }
{
    let (digits, twos) = digits_and_twos(mark);
    let zeros = digits.trailing_zeros();
    (digits >> zeros, twos as u128 + zeros as u128)
}

/// `sinh(t)` or `cosh(t)`. With w as `e^-t`, it compares `(1 - w^2) / 2` or `(1 + w^2) / 2` with `value * w`.
pub(super) fn hyperbolic<const N: usize>(is_cosh: bool, t: u64, value: u64) -> Option<bool>
    requires count { specs.fractions.IsCount N }
    requires marks { specs.comparisons.IsModerate t × specs.marks.IsPositive value }
    ensures { specs.comparisons.Orders N (specs.comparisons.hyperbolic is_cosh t) value result }
{
    let (small, doublings) = shrunk::<N>(t);
    let decay = Scaled {
        fraction: series(false, small),
        halvings: 0,
    }
    .power(1 << doublings);
    let square = decay
        .fraction
        .times(decay.fraction)
        .halved(2 * decay.halvings);
    let half = square.lack().halved(1);

    let left = if is_cosh { half.lack() } else { half };
    Scaled {
        fraction: left,
        halvings: 1024,
    }
    .exceeds(Scaled::of_mark(value).times(decay), doublings + 8)
}

#[derive(Clone, Copy)]
pub(super) enum Circular {
    Sin,
    Cos,
    Tan,
}

impl Model for Circular {
    ghost Value = { specs.comparisons.Circular };
    ghost Sin = { specs.comparisons.sine };
    ghost Cos = { specs.comparisons.cosine };
    ghost Tan = { specs.comparisons.tangent };
}

/// The size of `sin(t)`, `cos(t)` or `tan(t)`. It compares their squares, which have no sign.
pub(super) fn circular<const N: usize>(function: Circular, t: u64, value: u64) -> Option<bool>
    requires count { specs.fractions.IsCount N }
    requires marks { specs.comparisons.IsAngle t × specs.marks.IsPositive value }
    ensures { specs.comparisons.Orders N (specs.comparisons.circular function t) value result }
{
    let (small, doublings) = shrunk_angle::<N>(t);
    let sine = squared_sine(small, doublings);
    let cosine = sine.lack();

    let value = Scaled::<N>::of_mark(value);
    let square = value.fraction.times(value.fraction);
    let (left, right) = match function {
        Circular::Sin => (sine, square),
        Circular::Cos => (cosine, square),
        Circular::Tan => (sine, square.times(cosine)),
    };
    let left = Scaled {
        fraction: left,
        halvings: 2048,
    };
    left.exceeds(
        Scaled {
            fraction: right,
            halvings: 2 * value.halvings,
        },
        2 * doublings + 7,
    )
}

/// The square of `sin(small * 2^doublings)`.
fn squared_sine<const N: usize>(small: Fraction<N>, doublings: u64) -> Fraction<N>
    requires { specs.fractions.IsCount N × specs.comparisons.IsSmall N small.limbs }
    ensures { specs.comparisons.IsSquaredSine N small.limbs doublings result.limbs }
{
    let cosine = series(true, small);
    let (mut square, mut done) = (cosine.times(cosine).lack(), 0);
    while done < doublings {
        square = square.times(square.lack()).multiple(4).0;
        done += 1;
    }
    square
}

/// `cos(small)` or `e^-small`.
fn series<const N: usize>(is_cosine: bool, small: Fraction<N>) -> Fraction<N>
    requires { specs.fractions.IsCount N × specs.comparisons.IsSmall N small.limbs }
    ensures { specs.comparisons.IsSeries N is_cosine small.limbs result.limbs }
{
    let (mut sum, mut k) = (Fraction::zero(), 4 * N as u64);
    while k > 0 {
        sum = sum.times(small).over(k);
        k -= 1;
        if !is_cosine || k % 2 == 0 {
            sum = sum.lack();
        }
    }
    sum
}

/// A number of at most 2^-16, and how many doublings make it the mark.
fn shrunk<const N: usize>(mark: u64) -> (Fraction<N>, u64)
    requires { specs.fractions.IsCount N × specs.marks.IsPositive mark }
    ensures { specs.comparisons.IsShrunk N mark 0 result.0.limbs result.1 }
{
    let it = Scaled::<N>::of_mark(mark);
    let doublings = 1040u128.saturating_sub(it.halvings);
    (
        it.fraction.halved(it.halvings + doublings - 1024),
        doublings as u64,
    )
}

/// The same but for whole turns. Each doubling costs two places, so few limbs need those turns taken off first.
fn shrunk_angle<const N: usize>(mark: u64) -> (Fraction<N>, u64)
    requires { specs.fractions.IsCount N × specs.comparisons.IsAngle mark }
    ensures { specs.comparisons.IsShrunkAngle N mark result.0.limbs result.1 }
{
    if N == 4 && mark >= LARGE {
        // The factor is a turn over 2^28. So many doublings allow for the places that the part lacks.
        let factor = four_words::<N>(
            0x64_87ed_5110,
            0xb461_1a62_6331_45c0,
            0x6e0e_6894_8127_0445,
            0x33e6_3a01_05df_531d,
        );
        return (part_of_turn::<N>(mark).times(factor), 28);
    }
    if N > 2 || mark < EIGHT {
        return shrunk::<N>(mark);
    }

    // The factor is a turn over 2^19.
    let part = turns_of(mark / 2);
    let part = two_words::<N>((part >> 64) as u64, truncating_cast(part));
    (
        part.times(two_words::<N>(0xc90f_daa2_2168, 0xc234_c4c6_628b_80dc)),
        19,
    )
}

const EIGHT: u64 = 0x8040_0000_0000_0000;

/// 2^12
const LARGE: u64 = 0x8160_0000_0000_0000;

/// What is left of the angle after whole turns, to 200 places.
#[inline(never)]
fn part_of_turn<const N: usize>(mark: u64) -> Fraction<N>
    requires { (N ≡ 4) × specs.comparisons.IsLarge mark }
    ensures { specs.comparisons.IsPartOfTurn N mark result.limbs }
{
    let (digits, twos) = digits_and_twos(mark);
    let (factor, start) = (digits / 2, twos - 1012);
    let (d, carry) = times_digits(factor, start + 192, 0);
    let (c, carry) = times_digits(factor, start + 128, carry);
    let (b, carry) = times_digits(factor, start + 64, carry);
    let (a, _) = times_digits(factor, start, carry);
    four_words::<N>(a, b, c, d)
}

/// They are the 64 digits of 2 / pi from that position.
fn times_digits(factor: u64, position: u64, carry: u64) -> (u64, u64)
    requires { position < 1280 }
    ensures { result.0 + result.1 * 2 ^ 64 ≡ factor * (specs.turns_model.digits position % 2 ^ 64) + carry }
{
    let digits = truncating_cast(quarter_turns::digits(position));
    mul_add(factor, digits, 0, carry)
}

#[inline]
fn four_words<const N: usize>(a: u64, b: u64, c: u64, d: u64) -> Fraction<N>
    requires { N ≡ 4 }
    ensures { specs.comparisons.AreFourWords N a b c d result.limbs }
{
    two_words::<N>(a, b).plus(c, 192).plus(d, 256)
}

#[inline]
fn two_words<const N: usize>(high: u64, low: u64) -> Fraction<N>
    requires { specs.fractions.IsCount N }
    ensures { specs.comparisons.AreWords N high low result.limbs }
{
    Fraction::zero().plus(high, 64).plus(low, 128)
}
