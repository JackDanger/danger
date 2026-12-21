// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Polynomials with floats as coefficients, whose largest error is nearly the least possible.

use crate::fixed::{Wide, exact, ratio};
use crate::functions::{cos, pi, power, two_to};

const NODES: usize = 64;

/// How often the nodes' shares are adjusted.
const ROUNDS: usize = 24;

/// Chebyshev's nodes.
pub fn nodes(low: Wide, high: Wide) -> Vec<Wide> {
    let (middle, radius, pi) = ((low + high).over(2), (high - low).over(2), pi());
    let mut nodes = Vec::new();
    for at in 0..NODES {
        nodes.push(middle + radius * cos(pi * ratio(2 * at + 1, 2 * NODES)));
    }
    nodes
}

/// The coefficients of these powers, with a small absolute error from `-radius` to `radius`.
pub fn fit(function: impl Fn(Wide) -> Wide, radius: Wide, powers: &[usize]) -> Vec<f64> {
    weighted_fit(function, |_| exact(1.0), -radius, radius, powers)
}

/// The coefficients of these powers, with an error that is a small part of `unit`.
pub fn weighted_fit(
    function: impl Fn(Wide) -> Wide,
    unit: impl Fn(Wide) -> Wide,
    low: Wide,
    high: Wide,
    powers: &[usize],
) -> Vec<f64> {
    rounded_fit(function, unit, low, high, powers, |it| it)
}

/// The same, with coefficients that are `f32`s.
pub fn narrow_fit(
    function: impl Fn(Wide) -> Wide,
    unit: impl Fn(Wide) -> Wide,
    low: Wide,
    high: Wide,
    powers: &[usize],
) -> Vec<f64> {
    rounded_fit(function, unit, low, high, powers, |it| it as f32 as f64)
}

fn rounded_fit(
    function: impl Fn(Wide) -> Wide,
    unit: impl Fn(Wide) -> Wide,
    low: Wide,
    high: Wide,
    powers: &[usize],
    round: impl Fn(f64) -> f64,
) -> Vec<f64> {
    // The unknowns are the coefficients of the powers of x / size, which keeps the numbers in range.
    let size = low.abs().max(high.abs());
    let mut equations = Vec::new();
    for x in nodes(low, high) {
        let (weight, scaled) = (exact(1.0) / unit(x), x / size);
        let mut factors = Vec::new();
        for &exponent in powers {
            factors.push(weight * power(scaled, exponent));
        }
        equations.push(Equation::new(factors, weight * function(x)));
    }
    for _ in 0..ROUNDS {
        adjust_shares(&mut equations);
    }

    // Each coefficient is rounded in turn, and the later ones make up for that.
    let mut coefficients = Vec::new();
    for &exponent in powers {
        let scale = power(size, exponent);
        let coefficient = round((least_squares(&equations)[0] / scale).nearest());
        for it in equations.iter_mut() {
            it.target = it.target - exact(coefficient) * scale * it.factors.remove(0);
        }
        coefficients.push(coefficient);
    }
    coefficients
}

/// It asks that the unknowns, each times its factor, add up to the target.
pub struct Equation {
    factors: Vec<Wide>,
    target: Wide,
    /// What the square of its error counts for.
    share: Wide,
}

impl Equation {
    pub fn new(factors: Vec<Wide>, target: Wide) -> Equation {
        Equation {
            factors,
            target,
            share: exact(1.0),
        }
    }

    fn error(&self, unknowns: &[Wide]) -> Wide {
        let mut error = -self.target;
        for at in 0..unknowns.len() {
            error = error + self.factors[at] * unknowns[at];
        }
        error
    }

    /// Adds a multiple of another, but not to the factors before `first`.
    fn add_multiple(&mut self, multiple: Wide, other: &Equation, first: usize) {
        for at in first..self.factors.len() {
            self.factors[at] = self.factors[at] + multiple * other.factors[at];
        }
        self.target = self.target + multiple * other.target;
    }
}

/// Lawson's rule multiplies each share by its equation's error, which evens the errors out.
fn adjust_shares(equations: &mut [Equation]) {
    let unknowns = least_squares(equations);
    let mut most = exact(0.0);
    for it in equations.iter_mut() {
        it.share = it.share * it.error(&unknowns).abs();
        most = most.max(it.share);
    }

    let (scale, least) = (exact(1.0) / most, two_to(-30));
    for it in equations.iter_mut() {
        it.share = it.share * scale + least;
    }
}

/// It solves the normal equations. They are symmetric, so only the diagonal and what is above it are kept.
pub fn least_squares(equations: &[Equation]) -> Vec<Wide> {
    let count = equations[0].factors.len();
    let mut triangle: Vec<Equation> = Vec::new();
    for at in 0..count {
        let mut row = Equation::new(vec![exact(0.0); count], exact(0.0));
        for it in equations {
            row.add_multiple(it.share * it.factors[at], it, at);
        }
        for pivot in 0..at {
            let above = &triangle[pivot];
            row.add_multiple(-above.factors[at] / above.factors[pivot], above, at);
        }
        triangle.push(row);
    }

    let mut unknowns = vec![exact(0.0); count];
    for at in (0..count).rev() {
        unknowns[at] = -triangle[at].error(&unknowns) / triangle[at].factors[at];
    }
    unknowns
}
