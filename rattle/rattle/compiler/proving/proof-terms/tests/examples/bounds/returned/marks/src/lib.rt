// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A returned `impl Trait` whose real type marks a generic method.

// A range marks `count` and `last`, and their trait doesn't.
fn digits() -> impl Iterator<Item = u8> + Drop {
    0..10
}

pub fn digits_again() -> impl Iterator<Item = u8> + Drop {
    digits()
}

pub trait Finish {
    #[total]
    fn finish(self)
    where
        Self: Drop,
    {
    }

    fn discard<T: Drop>(&self, value: T);
}

impl Finish for u8 {
    #[total]
    fn discard<T: Drop>(&self, _value: T) {}
}

fn hidden() -> impl Finish + Drop {
    1u8
}

pub fn hidden_twice() -> impl Finish + Drop {
    hidden()
}

pub fn given<T: Finish + Drop>(it: T) -> impl Finish + Drop {
    it
}

pub fn used() {
    hidden_twice().discard(true);
    given(1u8).finish();
}
