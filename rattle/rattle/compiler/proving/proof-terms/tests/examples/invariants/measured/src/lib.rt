// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop's measure reads a struct whose invariant may be broken at the head.

use core::marker::Model;

pub struct Reader<T> {
    source: T,
    items: Vec<u8>,
    position: usize,
    ghost is_inside: { position ≤ length items },
}

impl<T> Reader<T> {
    /// A `T` may hold a `&mut`, and the goal that the measure doesn't read one has a default answer.
    #[total]
    pub fn skip_all(&mut self) {
        while self.position < self.items.len() {
            self.position += 1;
        }
    }
}

#[derive(Drop)]
pub struct Twins {
    left: u8,
    right: u8,
    ghost same: { left ≡ right },
}

impl Model for Twins {
    ghost Value = { ℕ };
    ghost Twins = { λ left _. left };
}

impl Twins {
    /// It measures a field that the model forgets.
    #[total]
    pub fn drain(&mut self) {
        while self.right > 0 {
            self.right -= 1;
        }
        self.left = 0;
    }
}

#[total]
pub fn drained(mut twins: Twins) -> Twins {
    while twins.left > 0 {
        twins.left -= 1;
    }
    twins.right = 0;
    twins
}

pub struct Visit<'a> {
    twins: &'a mut Twins,
    marks: [u8; 2],
}

impl Visit<'_> {
    /// The struct is behind two references.
    #[total]
    pub fn drain(&mut self) {
        while self.twins.right > 0 {
            self.twins.right -= 1;
            self.marks[0] = 1;
        }
        self.twins.left = 0;
    }
}
