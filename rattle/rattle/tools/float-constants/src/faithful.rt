// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The polynomials of the `_faithful` methods of vectors.

use crate::fit::{narrow_fit, weighted_fit};
use crate::fixed::{Wide, exact};
use crate::functions::{exp, exp2, ln, sin, sqrt};
use crate::listing::{file, narrow_numbers, numbers};

pub fn print() {
    file("faithful/fitted.rt");
    let (zero, one) = (exact(0.0), exact(1.0));

    let radius = exact(0.3466);
    print_both(
        "exp_curve",
        |r| exp(r) - one - r,
        |_| one,
        -radius,
        radius,
        [2, 6, 11],
    );

    // The first coefficient comes out as ln(2), which the caller has.
    let half = exact(0.5);
    let growth = |r: Wide| exp2(r) - one;
    narrow_numbers(
        "exp2_curve",
        &narrow_fit(growth, |_| one, -half, half, &powers(1, 6))[1..],
    );
    numbers(
        "exp2_curve",
        &weighted_fit(growth, |_| one, -half, half, &powers(1, 11))[1..],
    );

    let later = |square: Wide| {
        let s = sqrt(square);
        ln((one + s) / (one - s)) / (s + s) - one
    };
    print_both(
        "atanh_curve",
        later,
        |_| one,
        zero,
        exact(0.02944),
        [1, 3, 7],
    );
    let tail = |square: Wide| exact(3.0) * later(square) - square;
    print_both("atanh_tail", tail, |_| one, zero, exact(0.02944), [2, 4, 8]);

    // The roundings lose more near a quarter turn, so the fit has to be closer there.
    let bend = |square: Wide| sin(sqrt(square)) / sqrt(square) - one + square.over(8);
    print_both(
        "sine_curve",
        bend,
        |square| exact(3.0) - square,
        zero,
        exact(2.48),
        [1, 4, 8],
    );

    let shortfall = |square: Wide| {
        let r = sqrt(square);
        (exp(r + r) - one) / (exp(r + r) + one) / r - one
    };
    print_both(
        "tanh_curve",
        shortfall,
        |_| one,
        zero,
        exact(0.03004),
        [1, 3, 6],
    );
}

fn powers(first: usize, last: usize) -> Vec<usize> {
    (first..=last).collect()
}

/// The degrees are the lowest, the highest for `f32`, and the highest for `f64`.
fn print_both(
    name: &str,
    function: impl Fn(Wide) -> Wide + Copy,
    unit: impl Fn(Wide) -> Wide + Copy,
    low: Wide,
    high: Wide,
    degrees: [usize; 3],
) {
    let [first, narrow, wide] = degrees;
    narrow_numbers(
        name,
        &narrow_fit(function, unit, low, high, &powers(first, narrow)),
    );
    numbers(
        name,
        &weighted_fit(function, unit, low, high, &powers(first, wide)),
    );
}
