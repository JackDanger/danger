// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A look-up doesn't pass over a trait for want of an impl that core leaves out.

#![dialect(Rust)]

use core::ops::{Shl, Shr};

trait Fallback {
    fn by_shift(&self) {}
    fn by_borrowed(&self) {}
}

impl<X> Fallback for X {}

trait ByShift: Drop {
    fn by_shift(self) {}
}

trait ByBorrowed: Drop {
    fn by_borrowed(self) {}
}

impl<X: Shl<i8>> ByShift for X {}
impl<X: Shr<&'static u32>> ByBorrowed for X {}

fn look_ups() {
    1u64.by_shift();
    1u8.by_borrowed();
}

// Only `u16` has this shift, but that mustn't decide the number.
fn open_number() {
    Shl::shl(1, 1u16);
}
