// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The nearest roots. Their powers are compared exactly, in a few products.

use super::estimate::{self, TIGHT};
use super::marks::{INFINITE, SHORT, SIGN, digits_and_twos};
use crate::intrinsics::{choose_bits, max, min, truncating_cast};
use crate::marker::Model;
use crate::num::elementary::double::from_bits;
use crate::num::elementary::narrow::narrow;

/// The marks of 2^-90 and 2^300.
const SHORTEST: u64 = 0x74a0_0000_0000_0000;
const LONGEST: u64 = 0xa560_0000_0000_0000;

/// The cube root of a mark, or the diagonal of a longer and a shorter one.
#[derive(Clone, Copy)]
enum Root {
    Cube(u64),
    Diagonal(u64, u64),
}

impl Model for Root {
    ghost Value = { specs.roots.Root };
    ghost Cube = { specs.roots.of_cube };
    ghost Diagonal = { specs.roots.of_squares };
}

#[inline]
pub(super) fn cbrt(x: f64) -> f64
    ensures { specs.elementary.Nearest64 (specs.elementary.cbrt x) result }
{
    let (bits, guess) = (x.to_bits(), x.cbrt());
    let mark = bits % SIGN * 2;
    if mark == 0 || mark >= INFINITE {
        return guess;
    }
    let size = f64::from_bits(search(Root::Cube(mark), guess.to_bits() % SIGN));
    if bits >= SIGN { -size } else { size }
}

#[inline]
pub(super) fn hypot(x: f64, y: f64) -> f64
    ensures { specs.elementary.Nearest64 (specs.elementary.hypot x y) result }
{
    let (long, short) = sides(x, y);
    if long >= SHORTEST && long <= LONGEST {
        let sum = estimate::hypot(from_bits(long / 2), from_bits(short / 2));
        if estimate::is_clear(sum, TIGHT) {
            return choose_bits(sum.high);
        }
    }
    any_hypot(x, y)
}

/// The longer side's mark, and the shorter's.
#[inline]
fn sides(x: f64, y: f64) -> (u64, u64)
    ensures { result ≡ specs.roots.sides x y }
{
    let (first, second) = (x.to_bits() % SIGN * 2, y.to_bits() % SIGN * 2);
    (max(first, second), min(first, second))
}

#[inline(never)]
fn any_hypot(x: f64, y: f64) -> f64
    ensures { specs.elementary.Nearest64 (specs.elementary.hypot x y) result }
{
    let ((long, short), guess) = (sides(x, y), x.hypot(y));
    if long >= INFINITE {
        return guess;
    }
    f64::from_bits(search(Root::Diagonal(long, short), guess.to_bits()))
}

/// The nearest `f64` may be a tie between two of `f32`, so it first takes a step toward the root.
#[inline(never)]
pub(in crate::num::elementary) fn narrow_hypot(x: f64, y: f64) -> f32
    requires { specs.roots.IsNarrow x × specs.roots.IsNarrow y }
    ensures { specs.elementary.Nearest32 (specs.elementary.hypot x y) result }
{
    let (long, short) = sides(x, y);
    if long >= INFINITE {
        return narrow(x.hypot(y));
    }
    let mark = hypot(x, y).to_bits() % SIGN * 2;
    if mark % SHORT != 0 {
        return narrow(f64::from_bits(mark / 2));
    }
    if exceeds_square(long, short, mark, 0) {
        return narrow(f64::from_bits(mark / 2 + 1));
    }
    if exceeds_square(long, short, mark, 1) {
        return narrow(f64::from_bits(mark / 2));
    }
    narrow(f64::from_bits((mark / 2).saturating_sub(1)))
}

/// The bits of the float nearest to the root. A poor guess only costs time.
#[inline(always)]
fn search(root: Root, guess: u64) -> u64
    requires { specs.roots.IsOrdered root }
    ensures { specs.roots.IsFound root result }
{
    let mut bits = min(guess, INFINITE / 2);
    while bits < INFINITE / 2 && rounds_above(root, bits) {
        bits += 1;
    }
    while bits > 0 && !rounds_above(root, bits - 1) {
        bits -= 1;
    }
    bits
}

#[inline(always)]
fn rounds_above(root: Root, bits: u64) -> bool
    requires { specs.roots.IsOrdered root × (bits < 0x7ff0000000000000) }
    ensures { result ≡ specs.roots.rounds_above root bits }
{
    match root {
        Root::Cube(mark) => exceeds_cube(mark, bits),
        Root::Diagonal(long, short) => exceeds_square(long, short, bits * 2 + 1, bits % 2),
    }
}

/// Whether the mark is above the cube of the tie after this float. That cube has too many digits to equal it.
#[inline(always)]
fn exceeds_cube(mark: u64, bits: u64) -> bool
    requires { bits < 0x7ff0000000000000 }
    ensures { result ≡ specs.roots.exceeds_cube mark bits }
{
    let ((size, up), (tie, down)) = (digits_and_twos(mark), digits_and_twos(bits * 2 + 1));
    if up + 2150 < 3 * down + 104 {
        return false;
    }
    high_cube(tie) >> min(up + 2150 - (3 * down + 104), 63) < size
}

/// Whether the sum of the squares is above the mark's square. With a slack of 1, it may be equal too.
#[inline(always)]
fn exceeds_square(long: u64, short: u64, mark: u64, slack: u64) -> bool
    requires { (short ≤ long) × (slack ≤ 1) }
    ensures { result ≡ specs.roots.exceeds_square long short mark slack }
{
    let ((x, x_twos), (y, y_twos)) = (digits_and_twos(long), digits_and_twos(short));
    let (tie, twos) = digits_and_twos(mark);
    if twos < x_twos || twos > x_twos + 1 {
        return twos < x_twos;
    }

    // Both sides are over the square of the longer one's unit.
    let rest = halved(product(y, y) + slack as u128, 2 * (x_twos - y_twos));
    let tie = if twos > x_twos { tie * 2 } else { tie };
    product(tie, tie) < product(x, x) + rest
}

#[inline(always)]
fn product(x: u64, y: u64) -> u128
    requires { y ≤ 2 ^ 55 }
    ensures { (result ≡ x * y) × (result ≤ x * 2 ^ 55) }
{
    x as u128 * y as u128
}

#[inline(always)]
fn high_cube(x: u64) -> u64
    requires { x ≤ 2 ^ 55 }
    ensures { result ≡ x * x * x / 2 ^ 104 }
{
    let square = product(x, x);
    let (high, low) = (
        product((square >> 64) as u64, x),
        product(truncating_cast(square), x),
    );
    ((high + (low >> 64)) >> 40) as u64
}

/// It rounds up.
#[inline(always)]
fn halved(x: u128, times: u64) -> u128
    requires { x < 2 ^ 127 }
    ensures { (result ≡ specs.roots.halved x times) × (result ≤ x) }
{
    if x == 0 {
        return 0;
    }
    (x - 1 >> min(times, 127)) + 1
}
