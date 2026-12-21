// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A limited function's bound has a method with a spec, which it doesn't call. So no call has `-effects`.

pub trait Source {
    fn first() -> u8;

    fn loud() -> u8
        spec { λ run. partial (λ _. any_effects) (λ _. ⊤) run (λ _ _. ⊤) };
}

pub struct One;

impl Source for One {
    fn first() -> u8 {
        1
    }

    fn loud() -> u8 {
        2
    }
}

pub fn through_bound<S: Source>() -> u8 {
    S::first()
}

pub fn at_impl() -> u8 {
    through_bound::<One>()
}
