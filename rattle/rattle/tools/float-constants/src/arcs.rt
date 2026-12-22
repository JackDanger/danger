// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The constants of the inverses of sine, cosine and tangent.

use crate::factors::Monic;
use crate::fit::{Equation, least_squares, nodes, weighted_fit};
use crate::fixed::{Wide, exact, ratio};
use crate::functions::{asin, atan, is_nearly_float, pi, power, sqrt, two_to};
use crate::listing::{file, heading, numbers, row};

/// The degree of both sides of the quotient that stands for atan(x).
const DEGREE: usize = 9;

pub fn print() {
    let (zero, one) = (exact(0.0), exact(1.0));
    let over_sine = |square: Wide| asin(sqrt(square)) / sqrt(square);

    file("arc.rt");
    let powers: Vec<usize> = (1..=13).collect();
    let sine = weighted_fit(|z| over_sine(z) - one, |_| one, zero, ratio(1, 4), &powers);
    numbers(
        "an angle over its sine, less 1, by that sine's square",
        &sine[..3],
    );
    let (quadratic, rest) = Monic::new(&sine[3..]).quadratic_near(0.625, 0.375);
    numbers("its last terms' quadratic", &quadratic);
    numbers("their other factor", &rest.times(sine[12]));

    let over_slope = |square: Wide| atan(sqrt(square)) / sqrt(square);
    let slope = weighted_fit(
        |z| over_slope(z) - one,
        |_| one,
        zero,
        ratio(1, 200),
        &powers[..5],
    );
    numbers(
        "a small angle over its slope, less 1, by that slope's square",
        &slope,
    );

    file("nearest/sines.rt");
    let powers: Vec<usize> = (1..=14).collect();
    numbers(
        "an angle over its sine, less 1, by that sine's square",
        &weighted_fit(|z| over_sine(z) - one, |_| one, zero, ratio(1, 4), &powers),
    );

    file("tables/arc.rt");
    heading("ROWS");
    let cut = |k: usize| ratio((8 + k % 8) << (k / 8), 8) - one;
    for k in 0..32 {
        row(&arctangents(cut(k), cut(k + 1)));
    }

    file("tables/angles.rt");
    heading("ANGLES");
    for j in 0..128 {
        row(&atan(ratio(j, 128 - j)).pair());
    }
    row(&pi().over(2).pair());

    file("narrow/arc.rt");
    let quarter_turn = exact(pi().over(2).nearest());
    let over_root = |c: Wide| over_sine((one - c).over(2)) * sqrt(exact(2.0)) / quarter_turn;
    let powers: Vec<usize> = (0..=11).collect();
    numbers(
        "an angle over the root of 1 less its cosine, in quarter turns",
        &weighted_fit(|c| over_root(c), |_| one, zero, one, &powers),
    );
    numbers(
        "the same, negated, from 1 / 2 on",
        &weighted_fit(|c| -over_root(c), |_| one, ratio(1, 2), one, &powers[..9]),
    );

    let small = weighted_fit(asin, asin, zero, ratio(1, 2), &[1, 3, 5, 7, 9, 11, 13, 15]);
    let (quadratic, rest) = Monic::new(&small).quadratic_near(1.0, 1.5);
    let (root, rest) = rest.least_root();
    numbers("a small arcsine", &[small[7]]);
    numbers("its root", &[root.nearest()]);
    numbers("its quadratic", &quadratic);
    numbers("its quartic", &rest.adapted());

    let quotient: Vec<f64> = quotient().iter().map(|it| it.nearest()).collect();
    let (top, under) = quotient.split_at(DEGREE);
    let starts = [[0.93, 0.08], [0.66, 0.52], [0.32, 0.87], [0.07, 0.98]];
    numbers(
        "the arctangent's numerator over x, as two quartics",
        &quartics(&Monic::new(top), starts),
    );

    let mut whole = vec![1.0];
    whole.extend_from_slice(under);
    let (root, rest) = Monic::new(&whole).least_root();
    let lead = exact(under[DEGREE - 1]) / exact(top[DEGREE - 1]);
    let starts = [[0.92, 0.29], [0.57, 0.77], [0.24, 0.98], [0.05, 1.0]];
    numbers(
        "its denominator's line",
        &[lead.nearest(), (-root * lead).nearest()],
    );
    numbers("its quartics", &quartics(&rest, starts));
}

/// Two quartics whose product is the polynomial. Each start is near one of its four quadratic factors.
fn quartics(polynomial: &Monic, starts: [[f64; 2]; 4]) -> Vec<f64> {
    let mut found = Vec::new();
    for others in starts.chunks(2) {
        let (_, rest) = polynomial.quadratic_near(others[0][0], others[0][1]);
        let (_, quartic) = rest.quadratic_near(others[1][0], others[1][1]);
        found.extend_from_slice(&quartic.adapted());
    }
    found
}

/// A mark, and a polynomial in the distance from it.
fn arctangents(low: Wide, high: Wide) -> Vec<f64> {
    let one = exact(1.0);
    let derivative = |x: Wide| one / (one + x * x);
    let mut mark = if low.is_zero() {
        low
    } else {
        (low + high).over(2)
    };
    while !(is_nearly_float(derivative(mark), 60) && is_nearly_float(atan(mark), 60)) {
        mark = mark + two_to(-24);
    }

    let (start, slope) = (atan(mark), derivative(mark).nearest());
    let tail = |distance: Wide| atan(mark + distance) - start - exact(slope) * distance;
    let powers: Vec<usize> = (2..=11).collect();

    let mut values = vec![mark.nearest(), start.nearest(), slope];
    values.extend(weighted_fit(tail, Wide::abs, low - mark, high - mark, &powers));
    values
}

/// The coefficients of p and then of q, where `p(x) / (1 + q(x))` is near atan(x) from 0 to infinity. Each round
/// makes `p / atan - q` near 1, relative to the last round's denominator.
fn quotient() -> Vec<Wide> {
    let one = exact(1.0);
    let mut found: Vec<Wide> = Vec::new();
    for round in 0..6 {
        let mut equations = Vec::new();
        for node in nodes(-one, one) {
            let x = (one + node) / (one - node);
            let under = match round {
                0 => power(one + x, DEGREE),
                _ => one
                    + found[DEGREE..]
                        .iter()
                        .rev()
                        .fold(exact(0.0), |sum, &it| (sum + it) * x),
            };

            let mut factors = Vec::new();
            for unit in [atan(x) * under, -under] {
                factors.extend((1..=DEGREE).map(|k| power(x, k) / unit));
            }
            equations.push(Equation::new(factors, one / under));
        }
        found = least_squares(&equations);
    }
    found
}
