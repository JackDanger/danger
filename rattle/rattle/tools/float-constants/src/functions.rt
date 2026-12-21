// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The elementary functions, slowly and from their series. None calls one of core's.

use crate::fixed::{Fixed, Wide, exact};

/// How often an argument is halved before a series that converges slowly.
const HALVINGS: usize = 4;

/// By Machin's formula.
pub fn precise_pi<const N: usize>() -> Fixed<N> {
    let (first, second) = (Fixed::<N>::new(1.0).over(5), Fixed::<N>::new(1.0).over(239));
    odd_series(first, -first * first) * Fixed::<N>::new(16.0)
        - odd_series(second, -second * second) * Fixed::<N>::new(4.0)
}

pub fn pi() -> Wide {
    precise_pi()
}

pub fn ln_2() -> Wide {
    ln(exact(2.0))
}

pub fn two_to(exponent: i32) -> Wide {
    exact(f64::powi(2.0, exponent))
}

pub fn power(x: Wide, exponent: usize) -> Wide {
    let mut product = exact(1.0);
    for _ in 0..exponent {
        product = product * x;
    }
    product
}

/// The nearest number with that many binary places, and the float nearest to what that leaves.
pub fn to_places(x: Wide, places: i32) -> [f64; 2] {
    let high = (x * two_to(places) + exact(0.5)).floor() * two_to(-places);
    [high.nearest(), (x - high).nearest()]
}

/// Whether a float is within a part in 2^bits of `x`.
pub fn is_nearly_float(x: Wide, bits: i32) -> bool {
    !x.abs()
        .is_below((x - exact(x.nearest())).abs() * two_to(bits))
}

/// `x` is above 0.
pub fn sqrt(x: Wide) -> Wide {
    let mut root = exact(x.nearest().sqrt());
    for _ in 0..3 {
        root = (root + x / root).over(2);
    }
    root
}

pub fn cbrt(x: Wide) -> Wide {
    exp(ln(x).over(3))
}

pub fn exp(x: Wide) -> Wide {
    let (even, odd) = factorial_series(x * x);
    even + x * odd
}

pub fn exp2(x: Wide) -> Wide {
    exp(x * ln_2())
}

pub fn ln(mut x: Wide) -> Wide {
    for _ in 0..HALVINGS {
        x = sqrt(x);
    }
    let tanh = (x - exact(1.0)) / (x + exact(1.0));
    odd_series(tanh, tanh * tanh) * power(exact(2.0), HALVINGS + 1)
}

pub fn sin(x: Wide) -> Wide {
    x * factorial_series(-x * x).1
}

pub fn cos(x: Wide) -> Wide {
    factorial_series(-x * x).0
}

pub fn tan(x: Wide) -> Wide {
    sin(x) / cos(x)
}

pub fn atan(mut x: Wide) -> Wide {
    let one = exact(1.0);
    for _ in 0..HALVINGS {
        x = x / (one + sqrt(one + x * x));
    }
    odd_series(x, -x * x) * power(exact(2.0), HALVINGS)
}

/// `x` is below 1 in size.
pub fn asin(x: Wide) -> Wide {
    atan(x / sqrt(exact(1.0) - x * x))
}

/// The sums of `s^n / (2n)!` and of `s^n / (2n + 1)!`.
fn factorial_series(s: Wide) -> (Wide, Wide) {
    let (mut even, mut odd) = (exact(0.0), exact(0.0));
    let (mut term, mut next) = (exact(1.0), 1);
    while !term.is_zero() {
        even = even + term;
        term = term.over(next);
        odd = odd + term;
        term = (term * s).over(next + 1);
        next += 2;
    }
    (even, odd)
}

/// The sum of `x * s^n / (2n + 1)`, which is atanh(x) if s is x^2, and atan(x) if it is -x^2.
fn odd_series<const N: usize>(x: Fixed<N>, s: Fixed<N>) -> Fixed<N> {
    let (mut sum, mut term, mut divisor) = (x, x * s, 3);
    while !term.is_zero() {
        sum = sum + term.over(divisor);
        term = term * s;
        divisor += 2;
    }
    sum
}
