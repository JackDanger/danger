// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type's `facts` reach the goals of its own crate, beside those of its fields.

use core::marker::Model;

#[derive(Clone, Copy)]
pub struct Digit {
    count: u8,
    carried: u8,
}

impl Model for Digit {
    ghost Value = { ℕ };
    ghost Digit = { λ count _. count % 10 };
    ghost facts = { λ digit. digit < 10 };
}

impl Digit {
    pub fn unread(&self)
        ensures { self.now < 10 }
    {}

    pub fn opened(&self) -> u16
        ensures { self.now < 10 }
    {
        self.count as u16 + 1
    }

    pub fn reset(&mut self) {
        self.count = self.carried;
    }
}

#[derive(Drop)]
pub struct Dial {
    low: Digit,
    turns: u8,
}

impl Model for Dial {
    ghost Value = { ℕ };
    ghost Dial = { λ low turns. (low + turns) % 100 };
    ghost facts = { λ reading. reading < 100 };
}

impl Dial {
    pub fn reset(&mut self) -> Digit
        ensures before { self.old < 100 }
        ensures low { result < 10 }
    {
        self.low.reset();
        self.low
    }

    pub fn carried(self) -> u8
        ensures { self < 100 }
    {
        self.low.carried
    }
}
