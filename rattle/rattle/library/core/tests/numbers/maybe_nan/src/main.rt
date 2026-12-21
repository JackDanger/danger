// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic code takes a `MaybeNan`, and its casts have no precondition.

#![total]

use core::num::MaybeNan;
use core::num::casts::FloatCast;
use core::ops::{Add, Div, Mul, Neg, Rem, RemAssign, Sub};

#[derive(Clone, Copy, Default, PartialEq, PartialOrd)]
struct Score(MaybeNan<f64>, MaybeNan<f32>);

fn share(part: u64, whole: u64) -> MaybeNan<f64>
    ensures { result ≡ specs.share part whole }
{
    let (part, whole): (MaybeNan<f64>, MaybeNan<f64>) = (part.cast(), whole.cast());
    part.div(whole)
}

fn operators_hold(nan: MaybeNan<f64>) -> bool {
    let (mut a, b): (MaybeNan<f32>, MaybeNan<f32>) = (7.5, 2.0);
    let hold = (a.add(b) == 9.5)
        & (a.sub(b) == 5.5)
        & (a.mul(b) == 15.0)
        & (a.div(b) == 3.75)
        & (a.rem(b) == 1.5)
        & (a.neg() == -7.5)
        & (nan.neg().add(1.0) != nan);
    a.rem_assign(b);
    hold & (a == 1.5)
}

fn comparisons_hold(nan: MaybeNan<f64>) -> bool {
    let zero = Score::default();
    zero.eq(&Score(-0.0, 0.0))
        & zero.lt(&Score(0.0, 0.5))
        & Score(nan, 0.0).ne(&Score(nan, 0.0))
        & nan.partial_cmp(&1.0).is_none()
}

fn casts_hold(nan: MaybeNan<f64>) -> bool {
    let number: MaybeNan<f64> = -300.75;
    let (narrow, largest): (MaybeNan<f32>, MaybeNan<f32>) = (number.cast(), u128::MAX.cast());
    let (byte, signed, wide, word): (u8, i8, i128, usize) = (
        number.cast(),
        number.cast(),
        narrow.cast(),
        nan.cast(),
    );
    let top: u128 = largest.cast();
    (byte == 0)
        & (signed == -128)
        & (wide == -300)
        & (word == 0)
        & (top == u128::MAX)
        & (MaybeNan::<f64>::from(narrow) == number)
        & (MaybeNan::<f32>::from(0.5f32) == 0.5)
        & (share(1, 4) == 0.25)
        & (share(u64::MAX, 1) == 18446744073709551616.0)
}

fn main() -> u8 {
    let nan = share(0, 0);
    if operators_hold(nan) & comparisons_hold(nan) & casts_hold(nan) {
        0
    } else {
        1
    }
}
