// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A total function's `dyn` promises that its methods end.

#![total]

use core::marker::Unconditional;

pub trait Gauge {
    fn read(&self) -> u8;
    fn set(&mut self, to: &u8);
}

#[derive(Drop)]
pub struct Dial {
    value: u8,
    /// Its decoder needs a target.
    offset: isize,
}

impl Gauge for Dial {
    fn read(&self) -> u8
        spec { λ run. limited_to (λ _ _. no_effects) this-clauses run }
    {
        self.value
    }

    fn set(&mut self, to: &u8)
        spec { λ run. limited_to (λ _ _ _. no_effects) this-clauses run }
    {
        self.value = *to;
    }
}

pub fn reset(dial: &mut Dial) {
    let gauge: &mut dyn Gauge = dial;
    gauge.set(&0);
}

pub fn read(dial: &Dial) -> u8 {
    let gauge: &dyn Gauge = dial;
    gauge.read()
}

fn same(number: u8) -> u8 {
    number
}

pub fn by_name() -> u8 {
    let function = same;
    let hidden: &(dyn Fn(u8) -> u8 + Unconditional) = &function;
    hidden(0)
}
