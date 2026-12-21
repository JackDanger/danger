// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Default bodies that are proved at their trait's default members.

pub trait Exact {
    ghost len_gives: { Self → ℕ → Type 0 } = { λ _ _. ⊤ };

    fn hint(&self) -> usize;

    fn len(&self) -> usize
        ensures { len_gives self.now result }
    {
        self.hint()
    }
}

pub trait Weigh<T> {
    ghost weight: { Self → ℕ };
    ghost shown: { Self → ℕ } = { weight };

    fn weigh(&self) -> u8
        ensures { result ≡ weight self.now };

    fn show(&self, _other: &T) -> u8
        ensures is_shown { result ≡ shown self.now }
        ensures is_small { result < 256 }
    {
        self.weigh()
    }

    /// This holds for any members, so every impl may inherit it.
    fn again(&self) -> u8
        ensures { result ≡ weight self.now }
    {
        self.weigh()
    }
}
