// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant or a static may hold the NaN that has no bits.

use std::num::MaybeNan;

const NAN: MaybeNan<f64> = MaybeNan::new(f64::NAN);

static PAIR: (MaybeNan<f64>, u8) = (NAN, 1);

static SOME: [Option<MaybeNan<f64>>; 2] = [None, Some(NAN)];

fn main() -> u8 {
    let in_an_option = matches!(SOME[1], Some(it) if it.is_nan());
    NAN.is_nan() as u8 | (PAIR.0.is_nan() as u8) << 1 | (!in_an_option as u8) << 2
}
