// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The constants of the exponentials.

use crate::fit::fit;
use crate::fixed::{exact, ratio};
use crate::functions::{exp, exp2, ln, ln_2, two_to};
use crate::listing::{file, heading, numbers};

pub fn print() {
    print_wide();
    print_octave();
    print_single();
}

fn print_wide() {
    let (one, ln_2) = (exact(1.0), ln_2());
    let step = ln_2.over(128);
    file("exp.rt");
    numbers("PER_STEP", &[(one / step).nearest()]);
    numbers("STEP_BACK", &(-step).pair());

    let natural = fit(|r| exp(r) - one - r, step.over(2), &[2, 3, 4, 5]);
    numbers("SECOND to FIFTH", &natural);
    let binary = fit(|r| exp2(r) - one - r * ln_2, ratio(1, 256), &[2, 3, 4, 5]);
    numbers("exp2_near", &binary);

    file("tables/exp.rt");
    heading("POWERS");
    for j in 0..128 {
        let exponent = ln_2 * ratio(j, 128);
        let start = exp(exponent).nearest();
        let offset = (exponent - ln(exact(start))).nearest();
        println!("    [{:#018x}, {:#018x}],", start.to_bits() - ((j as u64) << 45), offset.to_bits());
    }
}

fn print_octave() {
    let (ln_2, center) = (ln_2(), ratio(23, 16));
    let (log2_e, square) = (exact(1.0) / ln_2, ln_2 * ln_2);
    file("narrow/exp.rt");
    numbers("exp", &[log2_e.nearest()]);

    file("narrow/octave.rt");
    numbers(
        "raised",
        &[
            (exact(3.0) / square).nearest(),
            (exact(8.0) / square / ln_2).nearest(),
        ],
    );

    let last = exact(((square * square).over(24) * exp2(log2_e - center)).nearest());
    let (mut factors, mut lifts) = (Vec::new(), Vec::new());
    for j in 0..32 {
        factors.push((last * exp2(ratio(j, 32) + ratio(1, 64))).nearest());
        lifts.push((two_to(29) + exact(126.0) + center - ratio(j, 32)).nearest());
    }
    numbers("factors", &factors);
    numbers("lifts", &lifts);
}

fn print_single() {
    let (ln_2, margin) = (ln_2(), exact(11.0) * two_to(-35));
    file("tables/narrow_exp.rt");
    heading("POWERS");
    for j in 0..512 {
        let power = exp(ln_2 * ratio(j, 512));
        let start = power.nearest() as f32;
        let offset = (power / exact(start as f64) - exact(1.0) + margin).nearest() as f32;
        println!("    [{:#010x}, {:#010x}],", start.to_bits() - ((j as u32) << 14), offset.to_bits());
    }
}
