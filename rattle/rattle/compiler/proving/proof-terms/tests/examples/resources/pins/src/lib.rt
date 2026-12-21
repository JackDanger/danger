// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pinned variables, `&pin mut`, and receivers in place.

use core::marker::Unpin;

pub trait Tick {
    ghost rate: { Self → ℕ };

    fn tick(&pin mut self)
        ensures { rate self.new ≡ rate self.old };
}

/// `clock` is pinned before the loop, and is dropped in place.
pub fn tick_often<T: Tick + Drop>(mut times: u32, mut clock: T)
    ensures { (last : T) × (T-Tick.rate last ≡ T-Tick.rate clock) × T-Drop.dropped last }
{
    while times > 0 {
        T::tick(&pin mut clock);
        times -= 1;
    }
}

pub struct Timer {
    pub left: u8,
}

impl Unpin for Timer {}

impl Drop for Timer {
    fn drop(&mut self) {
        while self.left > 0 {
            self.left -= 1;
        }
    }
}

pub fn reset(timer: &pin mut Timer)
    ensures { timer.new.left ≡ 3 }
{
    timer.left = 3;
}

pub fn after_reset() -> u8
    ensures { result ≡ 3 }
{
    let mut timer = Timer { left: 0 };
    reset(&pin mut timer);
    timer.left
}

#[derive(Drop)]
pub struct Both<T> {
    pub first: T,
    pub second: T,
}
