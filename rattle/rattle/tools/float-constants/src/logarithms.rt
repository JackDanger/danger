// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The constants of the logarithms.

use crate::fixed::{Wide, exact, ratio};
use crate::functions::{ln, ln_2, to_places, two_to};
use crate::listing::{file, heading, numbers, row};

pub fn print() {
    print_wide();
    print_narrow();
}

fn print_wide() {
    let (one, ln_2) = (exact(1.0), ln_2());
    file("log.rt");

    // The terms from r^2. The one in r^6 makes up for most of that in r^8.
    let sixth = ratio(1, 6) + ratio(9, 2_800_000);
    print_series(&[
        -ratio(1, 2),
        ratio(1, 3),
        -ratio(1, 4),
        ratio(1, 5),
        -sixth,
        ratio(1, 7),
    ]);
    numbers("ln(2)", &to_places(ln_2, 42));
    numbers("log2(e)", &(one / ln_2).pair());
    numbers("log10(e)", &(one / ln(exact(10.0))).pair());

    file("tables/log.rt");
    let cut = |j: u64| f64::from_bits(0x3fe6_b000_0000_0000 + (j << 45));
    let reciprocals: Vec<f64> = (0..128)
        .map(|j| short_reciprocal(cut(j), cut(j + 1)))
        .collect();
    heading("PARTS");
    row(&reciprocals);
    for unit in [exact(1.0), ln_2] {
        for &it in &reciprocals {
            row(&to_places(-ln(exact(it)) / unit, 42));
        }
    }
}

fn print_series(terms: &[Wide]) {
    for (name, unit) in [("ln(1 + r)", exact(1.0)), ("log2(1 + r)", ln_2())] {
        let rounded: Vec<f64> = terms.iter().map(|&it| (it / unit).nearest()).collect();
        numbers(name, &rounded);
    }
}

/// That of the part's middle, to as many places as keep its product with a float of the part, less 1, a float.
fn short_reciprocal(low: f64, high: f64) -> f64 {
    let (one, last_place) = (exact(1.0), exact(low.next_up() - low));
    let mut places = 9;
    loop {
        let reciprocal = to_places(one / exact(low.midpoint(high)), places)[0];
        let rest = |x: f64| (exact(x) * exact(reciprocal) - one).abs();
        if !(last_place * two_to(53 - places)).is_below(rest(low).max(rest(high))) {
            return reciprocal;
        }
        places -= 1;
    }
}

fn print_narrow() {
    let (one, ln_2) = (exact(1.0), ln_2());
    file("narrow/log.rt");

    // The third term makes up for most of the fifth.
    print_series(&[
        one,
        -ratio(1, 2),
        ratio(1, 3) + ratio(1, 6 << 16),
        -ratio(1, 4),
    ]);

    file("tables/narrow_log.rt");
    heading("TABLES");
    let (mut reciprocals, mut logarithms) = (Vec::new(), Vec::new());
    for j in 0..=128 {
        let reciprocal = (one / (one + ratio(j, 128))).nearest();
        reciprocals.push(f64::from_bits(reciprocal.to_bits() + (512 << 52)));
        logarithms.push((ln(one / exact(reciprocal)) / ln_2).nearest());
    }
    row(&reciprocals);
    row(&logarithms);
}
