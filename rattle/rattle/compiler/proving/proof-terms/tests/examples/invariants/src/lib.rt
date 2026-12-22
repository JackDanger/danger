// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ghost fields on the other types whose values aren't records of their fields.

#![total]

pub mod ranges;

use core::marker::Model;

/// Its value forgets the length that its invariant is about.
pub struct Stack {
    buffer: [u8; 8],
    len: usize,
    ghost fits: { len ≤ 8 },
}

impl Model for Stack {
    ghost Value = { List ℕ };
    ghost Stack = { λ buffer len. take len buffer };
}

impl Stack {
    pub fn push(&mut self, item: u8) {
        if self.len < 8 {
            self.buffer[self.len] = item;
            self.len += 1;
        }
    }

    #[partial]
    pub fn trim(&mut self) {
        while 0 < self.len && self.buffer[self.len - 1] == 0 {
            self.len -= 1;
        }
    }

    pub fn top(&self) -> u8 {
        if self.len == 0 { 0 } else { self.buffer[self.len - 1] }
    }
}

pub enum Shape {
    Point,
    Span { low: u8, high: u8, ghost ordered: { low ≤ high } },
}

impl Shape {
    pub fn new(low: u8, high: u8) -> Shape {
        if low < high { Shape::Span { low, high } } else { Shape::Point }
    }

    pub fn width(&self) -> u8 {
        match self {
            Shape::Point => 0,
            Shape::Span { low, high } => *high - *low,
        }
    }

    pub fn extend(&mut self) {
        if let Shape::Span { low, .. } = self {
            *low = 0;
        }
    }
}

pub enum Countdown {
    Done,
    At { count: u8, rest: Box<Countdown>, ghost positive: { 0 < count } },
}

pub fn before(it: &Countdown) -> u8 {
    match it {
        Countdown::Done => 0,
        Countdown::At { count, .. } => *count - 1,
    }
}

/// It has no invariant of its own, and its value forgets the field that has one.
pub struct Holder {
    is_marked: bool,
    stack: Stack,
}

impl Model for Holder {
    ghost Value = { Bool };
    ghost Holder = { λ is_marked _. is_marked };
}

#[partial]
pub fn clear(it: &mut Holder, mut marks: bool) {
    it.stack.len = 9;
    if marks {
        it.is_marked = true;
    }

    while marks {
        it.stack.len = 10;
        marks = false;
    }
    it.stack.len = 0;
}

pub enum Only {
    One { count: u8, ghost positive: { 0 < count } },
}

pub fn less(it: &Only) -> u8 {
    let Only::One { count } = it;
    *count - 1
}
