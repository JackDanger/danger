// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The constants of the powers and roots.

use crate::fit::{fit, weighted_fit};
use crate::fixed::{Wide, exact, ratio};
use crate::functions::{cbrt, exp2, is_nearly_float, ln, ln_2, power, to_places};
use crate::listing::{file, heading, numbers, row};

pub fn print() {
    print_powers();
    print_narrow();
    print_roots();
}

fn print_powers() {
    let (one, ln_2) = (exact(1.0), ln_2());
    file("power.rt");
    let tail = |r: Wide| (ln(one + r) - r + (r * r).over(2)) / power(r, 3);
    numbers(
        "ln(1 + r), from r^3",
        &fit(tail, ratio(53, 10_000), &[0, 1, 2, 3, 4, 5]),
    );
    numbers("a step", &to_places(ln_2.over(128), 42));
}

fn print_narrow() {
    let (one, ln_2) = (exact(1.0), ln_2());
    file("narrow/power.rt");
    let slope = |r: Wide| ln(one + r) / (r * ln_2);
    numbers(
        "log2(1 + r) / r",
        &fit(slope, ratio(10, 2559), &[0, 1, 2, 3, 4]),
    );

    let cubic = fit(|s| exp2(s), ratio(1, 117), &[0, 1, 2, 3]);
    let last = exact(cubic[3]);
    let scaled = |at: usize| (exact(cubic[at]) / last).nearest();
    numbers(
        "2^s, over its last coefficient",
        &[scaled(0), scaled(1), scaled(2)],
    );

    file("tables/narrow_power.rt");
    heading("POWERS");
    for j in 0..64 {
        let start = (last * exp2(ratio(j, 64))).nearest();
        println!("    {:#018x},", start.to_bits() - ((j as u64) << 46));
    }
}

fn print_roots() {
    let one = exact(1.0);
    file("narrow/cube.rt");
    numbers(
        "ROOTS",
        &[cbrt(exact(2.0)).nearest(), cbrt(exact(4.0)).nearest()],
    );
    let powers = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
    numbers(
        "of_significand",
        &weighted_fit(cbrt, cbrt, one, exact(2.0), &powers),
    );

    file("roots.rt");
    let growth = |gap: Wide| cbrt(one + gap) - one;
    numbers(
        "normal_cbrt",
        &fit(growth, ratio(1, 64), &[1, 2, 3, 4, 5, 6, 7]),
    );

    file("tables/cube.rt");
    heading("CUBE_ROOTS");
    for j in 0..96 {
        let scale = power(exact(2.0), j / 32);
        let inverse_cube = |root: f64| scale / power(exact(root), 3);
        let mut root = cbrt(scale * (one + ratio(2 * (j % 32) + 1, 64))).nearest();
        while !is_nearly_float(inverse_cube(root), 61) {
            root = root.next_up();
        }
        row(&[root, inverse_cube(root).nearest()]);
    }
}
