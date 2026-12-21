// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! In the dialect, the arithmetic of a static or a scalar constant may give a NaN.

#![dialect(Rust)]

const INFINITE: f32 = 1.0 / 0.0;
const DIFFERENCE: f32 = INFINITE - INFINITE;
static PAIR: [f64; 2] = [0.0 / 0.0, 1.0 / 4.0];
static ASSIGNED: f64 = {
    let mut zero = 0.0;
    zero *= f64::INFINITY;
    zero
};

fn main() {
    assert!(DIFFERENCE.is_nan() && ASSIGNED.is_nan());
    assert!(PAIR[0].is_nan() && PAIR[1] == 0.25);
}
