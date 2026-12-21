// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A set of numbers below 32, as the bits of a word.

use core::marker::Model;

ghost { from Rattle.lanes.specs.Iterator use members_left, steps };
ghost { from Rattle.lanes.specs.Sets use IsEmpty, Yields };
ghost { from native.Bits use test_bit };
ghost { from native.Bool use eqb, ltb };

#[derive(Clone, Copy)]
pub struct Set(pub(crate) u32);

impl Model for Set {
    ghost Value = { ℕ → Bool };
    ghost Set = { λ bits. test_bit bits };
}

impl Set {
    #[inline(always)]
    pub fn none() -> Set
        ensures { result ≡ λ _. false }
    {
        Set(0)
    }

    #[inline(always)]
    pub fn all() -> Set
        ensures { result ≡ λ k. ltb k 32 }
    {
        Set(u32::MAX)
    }

    #[inline(always)]
    pub fn of(number: usize) -> Set
        requires { number < 32 }
        ensures { result ≡ λ k. eqb k number }
    {
        Set(1 << number)
    }

    #[inline(always)]
    pub fn len(self) -> usize
        ensures { result ≤ 32 }
    {
        self.0.count_ones() as usize
    }

    #[inline(always)]
    pub fn is_empty(self) -> bool
        ensures { cond result (IsEmpty self) (¬ IsEmpty self) }
    {
        self.0 == 0
    }

    #[inline(always)]
    pub fn last(self) -> usize
        ensures { result < 32 }
    {
        31usize.saturating_sub(self.0.leading_zeros() as usize)
    }

    #[inline(always)]
    pub fn insert_if(&mut self, wanted: bool, number: usize)
        requires { number < 32 }
        ensures { self.new ≡ λ k. self.old k || (wanted && eqb k number) }
    {
        self.0 |= (wanted as u32) << number;
    }

    /// Takes out this number if it is there, or else any other.
    #[inline(always)]
    pub(crate) fn draw(&mut self, number: usize) -> Option<usize>
        requires { number < 32 }
        ensures { Yields self.old result self.new }
    {
        if (self.0 >> number) % 2 == 0 {
            return self.next();
        }
        self.0 ^= 1 << number;
        Some(number)
    }
}

impl Iterator for Set {
    type Item = usize;
    ghost next_gives = { steps };
    ghost remaining = { members_left };

    #[inline(always)]
    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 {
            return None;
        }
        let first = self.0.trailing_zeros();
        self.0 &= self.0 - 1;
        Some(first as usize)
    }
}
