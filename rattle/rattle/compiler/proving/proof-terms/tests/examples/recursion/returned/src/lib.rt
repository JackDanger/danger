// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions that return an `impl Trait`, and call each other.

#![dialect(Rust)]

pub trait Number {
    fn get(&self) -> u32;
}

impl Number for u32 {
    fn get(&self) -> u32 {
        *self
    }
}

struct Wrapper<T>(T);

impl<T: Number> Number for Wrapper<T> {
    fn get(&self) -> u32 {
        self.0.get()
    }
}

pub fn is_even(n: u32) -> impl Number {
    if n == 0 { 1u32 } else { is_odd(n - 1).get() }
}

pub fn is_odd(n: u32) -> impl Number {
    if n == 0 { 0u32 } else { wrapped(n - 1).get() }
}

/// Only this one hides a type that has another of them in it.
fn wrapped(n: u32) -> impl Number {
    Wrapper(is_even(n))
}

/// These can't be proved, which doesn't stop the rest.
pub mod futures {
    pub async fn first() {
        let _later = second();
    }

    pub async fn second() {
        let _later = first();
    }
}
