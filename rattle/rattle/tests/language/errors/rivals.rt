// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The receiver's type has two readings, and only one of them has inherent methods.

trait Measured {
    fn measure(&self) -> usize;
}

impl<T> Measured for T {
    fn measure(&self) -> usize {
        core::mem::size_of::<T>()
    }
}

trait Pair {
    type Source: Iterator<Item = Self::Element>;
    type Element;

    fn peek(&self) -> &<Self::Source as Iterator>::Item;
}

fn of_two_readings<P: Pair<Source = core::ops::Range<u8>>>(pair: &P) -> usize {
    pair.peek().measure()
}
