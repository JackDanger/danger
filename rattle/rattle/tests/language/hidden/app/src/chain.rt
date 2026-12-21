// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One function opens 256 `dyn`s, each of which comes from the one before.

trait Counter {
    fn next(self: Box<Self>) -> Box<dyn Counter + Drop>;

    fn count(&self) -> u32;
}

impl Counter for u32 {
    fn next(self: Box<Self>) -> Box<dyn Counter + Drop> {
        Box::new((*self).wrapping_add(1))
    }

    fn count(&self) -> u32 {
        *self
    }
}

macro_rules! four_times {
    ($($step:tt)*) => { $($step)* $($step)* $($step)* $($step)* };
}

pub fn count() -> u32 {
    let mut counter: Box<dyn Counter + Drop> = Box::new(0u32);
    four_times! { four_times! { four_times! { four_times! { counter = counter.next(); } } } }
    counter.count()
}
