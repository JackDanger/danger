// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The constants of the functions of a vector of `f32`s.

use crate::factors::Monic;
use crate::fit::{narrow_fit, weighted_fit};
use crate::fixed::{Wide, exact, ratio};
use crate::functions::{exp, ln, pi, sin, sqrt};
use crate::listing::{file, narrow_numbers, numbers};

pub fn print() {
    file("lanes/pairs.rt");
    print_exponential();
    print_logarithm();

    file("lanes/waves.rt");
    print_sine();
}

fn narrow(value: f32) -> Wide {
    exact(value as f64)
}

fn print_exponential() {
    // A search of a lattice chose these six, so that the divisor can make up for their being floats.
    let (start, step) = (narrow(0.7042072), narrow(2.2848337));
    let cubic = |line: Wide| {
        let moved = line - narrow(0.39717132);
        line * (moved * moved + narrow(0.6156954))
    };
    let roots = |line: Wide| {
        let side = (line - start) * (line - start) - narrow(0.011550507);
        side * side - narrow(6.932439e-5)
    };

    let rest = |line: Wide| exp((line - start) * step).over(2) + exact(3.2e-11) - cubic(line);
    let radius = exact(0.15169);
    let divisor = narrow_fit(
        |line| roots(line) / rest(line),
        |line| exact(1.0) / rest(line),
        start - radius,
        start + radius,
        &[0, 1, 2, 3],
    );
    narrow_numbers("the divisor", &divisor);
}

fn print_logarithm() {
    let (one, lead) = (exact(1.0), ratio(525, 256) / ln(exact(2.0)));
    let first = narrow(lead.nearest() as f32);

    // The later terms have a root where the square is minus this.
    let (lack, slope) = (lead - first, lead.over(3) - one);
    let offset = narrow((lack / (slope - lead.over(5) * lack / slope)).nearest() as f32);
    narrow_numbers(
        "the first term and the offset",
        &[first.nearest(), offset.nearest()],
    );

    let later = |moved: Wide| {
        let s = sqrt(moved - offset);
        lead * ln((one + s) / (one - s)) / (s + s) - first - s * s
    };
    narrow_numbers(
        "the later terms",
        &narrow_fit(
            later,
            |_| one,
            offset,
            offset + exact(0.02944),
            &[1, 2, 3, 4],
        ),
    );
}

fn print_sine() {
    let pi = pi();
    numbers("half turns in a radian", &(exact(1.0) / pi).pair());

    let wave = |r: Wide| -sin(pi * r);
    let fitted = weighted_fit(wave, wave, exact(0.0), exact(0.50001), &[1, 3, 5, 7, 9, 11]);
    let (lead, quintic) = (exact(fitted[5]), Monic::new(&fitted));

    // Around the right point, all but the constant term is a multiple of a square plus a constant.
    let (mut low, mut high) = (exact(-4.0), exact(-3.0));
    for _ in 0..80 {
        let middle = (low + high).over(2);
        if (square_in(&quintic.moved(middle)).2 * square_in(&quintic.moved(low)).2).nearest()
            > 0.0
        {
            low = middle;
        } else {
            high = middle;
        }
    }

    let (terms, root) = (quintic.moved(low), sqrt(lead));
    let (a, b, _) = square_in(&terms);
    let all = [
        low,
        root,
        root * a,
        root * b,
        lead * (terms[1] - b * b),
        lead * terms[0],
    ];
    numbers("the sine", &all.map(|it| it.nearest()));
}

/// The `a` and `b` for which `x * (x^2 + a * x + b)^2` starts as this quintic does, and how far their next terms differ.
fn square_in(terms: &[Wide]) -> (Wide, Wide, Wide) {
    let a = terms[4].over(2);
    let b = (terms[3] - a * a).over(2);
    (a, b, terms[2] - (a + a) * b)
}
