// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` in the type of a trait's constant.

// Limit: Meeting a bound by an impl with a constant whose type names a `dyn` that has ghost parameters or starred clauses.
// Error: a constant whose type names a `dyn`
pub mod starred {
    pub trait Job {
        fn run(&self)
            requires* { specs.ftrue };
    }

    pub trait Vacant<T> {
        const NONE: Option<T>;
    }

    impl Vacant<&'static dyn Job> for u8 {
        const NONE: Option<&'static dyn Job> = None;
    }

    fn takes_vacant<V: Vacant<&'static dyn Job>>() {}

    pub fn case() {
        takes_vacant::<u8>();
    }
}
