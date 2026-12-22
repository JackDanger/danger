// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The constants from which a vector of `f32`s makes estimates in `f64`.

use crate::fit::{fit, weighted_fit};
use crate::fixed::{Wide, exact};
use crate::functions::{asin, exp, ln, sqrt};
use crate::listing::{file, numbers};

pub fn print() {
    let one = exact(1.0);

    file("lanes/estimates/exp.rt");
    let growth = |r: Wide| (exp(r) - one) / r;
    numbers(
        "parts",
        &fit(growth, exact(0.347), &[0, 1, 2, 3, 4, 5, 6, 7]),
    );

    file("lanes/estimates/log.rt");
    let ratio = |square: Wide| {
        let s = sqrt(square);
        ln((one + s) / (one - s)) / s
    };
    numbers(
        "ln_of",
        &weighted_fit(ratio, |_| one, exact(0.0), exact(0.03), &[0, 1, 2, 3, 4, 5]),
    );

    file("lanes/estimates/angles.rt");
    let ratio = |square: Wide| asin(sqrt(square)) / sqrt(square);
    numbers(
        "over_sine",
        &weighted_fit(
            ratio,
            |_| one,
            exact(0.0),
            exact(0.25),
            &[0, 1, 2, 3, 4, 5, 6, 7, 8],
        ),
    );
}
