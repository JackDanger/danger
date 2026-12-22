// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic code reads a constant that another crate holds.

use bounds::{Limit, Small};

#[inline(never)]
fn above<T: Limit>(by: u8) -> u8 {
    T::MOST.wrapping_add(by)
}

fn main() -> u8 {
    above::<Small>(2)
}
