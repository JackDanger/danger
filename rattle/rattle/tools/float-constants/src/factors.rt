// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The factors of a polynomial.

use crate::fixed::{Wide, exact};

/// A polynomial whose last coefficient is 1.
pub struct Monic {
    /// The other coefficients, from the constant on.
    others: Vec<Wide>,
}

impl Monic {
    /// It divides them all by the last.
    pub fn new(coefficients: &[f64]) -> Monic {
        let degree = coefficients.len() - 1;
        let mut others = Vec::new();
        for at in 0..degree {
            others.push(exact(coefficients[at]) / exact(coefficients[degree]));
        }
        Monic { others }
    }

    /// The quotient by `x - point`, and the remainder, which is the value at the point.
    fn divided(&self, point: Wide) -> (Monic, Wide) {
        let degree = self.others.len() - 1;
        let (mut others, mut value) = (vec![exact(0.0); degree], point + self.others[degree]);
        for at in (0..degree).rev() {
            others[at] = value;
            value = value * point + self.others[at];
        }
        (Monic { others }, value)
    }

    /// The root that Newton's method reaches from 0, and the other factor.
    pub fn least_root(&self) -> (Wide, Monic) {
        let mut root = exact(0.0);
        for _ in 0..40 {
            let (quotient, value) = self.divided(root);
            root = root - value / quotient.divided(root).1;
        }
        (root, self.divided(root).0)
    }

    /// The quotient by `x^2 + p * x + q`, and the remainder's two coefficients.
    fn divided_by_quadratic(&self, p: Wide, q: Wide) -> (Monic, Wide, Wide) {
        let degree = self.others.len() - 2;
        let mut others = vec![exact(0.0); degree];
        let (mut linear, mut constant) = (self.others[degree + 1] - p, self.others[degree] - q);
        for at in (0..degree).rev() {
            others[at] = linear;
            linear = constant - p * others[at];
            constant = self.others[at] - q * others[at];
        }
        (Monic { others }, constant, linear)
    }

    /// The a and b of the factor `(x + a)^2 + b` that Bairstow's method reaches from these, and the other factor.
    pub fn quadratic_near(&self, a: f64, b: f64) -> ([f64; 2], Monic) {
        let (mut p, mut q) = (exact(a) + exact(a), exact(a) * exact(a) + exact(b));
        for _ in 0..40 {
            let (quotient, constant, linear) = self.divided_by_quadratic(p, q);
            let (_, low, high) = quotient.divided_by_quadratic(p, q);
            let moved = low - p * high;
            let determinant = moved * low + q * high * high;
            p = p + (linear * low - constant * high) / determinant;
            q = q + (constant * moved + linear * q * high) / determinant;
        }

        let a = p.over(2);
        (
            [a.nearest(), (q - a * a).nearest()],
            self.divided_by_quadratic(p, q).0,
        )
    }

    /// All the coefficients of the multiple that has this last one.
    pub fn times(&self, last: f64) -> Vec<f64> {
        let mut coefficients = Vec::new();
        for at in 0..self.others.len() {
            coefficients.push((self.others[at] * exact(last)).nearest());
        }
        coefficients.push(last);
        coefficients
    }

    /// The coefficients but for the last, in powers of `x + a`.
    pub fn moved(&self, a: Wide) -> Vec<Wide> {
        let (mut rest, first) = self.divided(-a);
        let mut moved = vec![first];
        while !rest.others.is_empty() {
            let (quotient, next) = rest.divided(-a);
            moved.push(next);
            rest = quotient;
        }
        moved
    }

    /// The a, b, c and d that make a quartic `(y^2 + b)^2 + y * c + d`, where y is `x + a`.
    pub fn adapted(&self) -> [f64; 4] {
        let a = self.others[3].over(4);
        let moved = self.moved(a);
        let b = moved[2].over(2);
        [a, b, moved[1], moved[0] - b * b].map(|it| it.nearest())
    }
}
