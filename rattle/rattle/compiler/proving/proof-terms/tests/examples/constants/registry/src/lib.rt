// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Hidden types that another crate's static can start with.

use std::collections::VecDeque;

#[derive(Drop)]
pub struct Queue<T> {
    name: String,
    waiting: VecDeque<T>,
    limit: u8,
}

impl<T> Queue<T> {
    pub const fn new(limit: u8) -> Self {
        Queue {
            name: String::new(),
            waiting: VecDeque::new(),
            limit,
        }
    }

    pub fn limit(&self) -> u8 {
        self.limit
    }
}

#[derive(Drop)]
pub struct Percent {
    value: u8,

    ghost fits: { value ≤ 100 },
}

impl Percent {
    pub const fn zero() -> Self {
        Percent { value: 0 }
    }

    pub fn rest(&self) -> u8 {
        100 - self.value
    }
}
