// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A mark doesn't assume a method that has a spec, so each call of it has a goal.

pub trait Scale<level l> logic l {
    fn scale(by: u8) -> u8
        spec { λ run. partial (λ _ by. panics_only_if (Lift {0, l} (by ≡ 0))) (λ _ _. Unit {l}) run (λ _ _ _. Unit {l}) };

    #[never_panics]
    fn halve() -> u8 {
        Self::scale(2)
    }
}

#[never_panics]
pub fn third<S: Scale>() -> u8 {
    S::scale(3)
}
