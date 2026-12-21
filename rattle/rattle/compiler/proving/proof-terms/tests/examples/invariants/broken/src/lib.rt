// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A struct whose value hides its fields may have a broken invariant at a join or a loop's head.

use core::marker::Model;

#[derive(Drop)]
pub struct Twins {
    left: u8,
    right: u8,
    spare: u8,
    ghost same: { left ≡ right },
}

impl Model for Twins {
    ghost Value = { ℕ };
    ghost Twins = { λ left _ _. left };
}

impl Twins {
    pub fn reset(&mut self)
        ensures { self.new ≡ 0 }
    {
        self.left = 0;
        self.right = 0;
    }

    /// One way in changes all of it.
    pub fn reset_or_raise(&mut self, resets: bool) {
        if resets {
            self.reset();
        } else {
            self.left = 1;
        }
        self.right = self.left;
    }

    /// The loop breaks it.
    pub fn drain(&mut self)
        ensures { self.new ≡ 0 }
    {
        while self.left > 0 {
            self.left -= 1;
        }
        self.right = 0;
    }

    /// The loop mends it, which takes an invariant about a field that the model forgets.
    pub fn fill(&mut self)
        ensures { self.new ≡ 200 }
    {
        self.left = 200;
        self.right = 0;
        while self.right < self.left {
            self.right += 1;
        }
    }

    /// A turn changes all of it, and then breaks it.
    pub fn retry(&mut self, mut tries: u8) {
        while tries > 0 {
            tries -= 1;
            self.right = self.left;
            self.reset();
            if tries == 7 {
                continue;
            }
            self.left = tries;
        }
        self.right = self.left;
    }
}

#[derive(Drop)]
pub struct Chain {
    low: u8,
    high: u8,
    next: Option<Box<Chain>>,
    ghost ordered: { low ≤ high },
}

impl Model for Chain {
    ghost Value = { ℕ };
    ghost Chain = { λ low _ _. low };
    ghost any = { 0 };
}

pub fn widen(chain: &mut Chain, is_wide: bool) {
    chain.low = 9;
    if is_wide {
        chain.low = 3;
    }
    while chain.high < chain.low {
        chain.high += 1;
    }
}
