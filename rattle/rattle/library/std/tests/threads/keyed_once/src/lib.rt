// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two threads race to fill one cell, and each gets a value that suits its key.

use std::sync::{KeyedOnce, Suits};
use std::thread;

#[derive(Clone, Copy)]
pub struct Above(pub u64);

impl Suits<u32> for Above {
    ghost suits = { λ key it. key < it.field-0 };
}

#[derive(Drop)]
pub struct Floor {
    pub height: u32,
    above: KeyedOnce<u32, Above>,
    ghost is_its_own: { above ≡ height },
}

impl Floor {
    pub fn new(height: u32) -> Floor
        ensures { result.height ≡ height }
    {
        Floor { height, above: KeyedOnce::new(&height) }
    }

    /// What the cell holds, or else the caller's own.
    pub fn raised_by(&self, step: u32) -> u64
        requires { 0 < step }
        ensures { self.now.height < result }
    {
        match self.above.set(Above(self.height as u64 + step as u64)) {
            Ok(stored) => stored.0,
            Err(spare) => match self.above.get() {
                Some(first) => first.0,
                None => spare.0,
            },
        }
    }
}

pub fn race(floor: &Floor) -> (u64, u64)
    ensures first { floor.now.height < result.0 }
    ensures second { floor.now.height < result.1 }
{
    thread::join(
        move || ensures { floor.now.height < result } { floor.raised_by(1) },
        move || ensures { floor.now.height < result } { floor.raised_by(2) },
    )
}
