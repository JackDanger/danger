// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Upcasts of references, to a `dyn` without `Drop`. `tests/dialect/upcasts` has boxes.

pub trait Counter {
    fn count(&self) -> u8;

    fn reset(&mut self);
}

pub trait Stepper: Counter {
    fn step(&mut self);
}

/// A `dyn` of this can be opened.
pub trait Reader: Counter {
    fn read(&self) -> u8;

    final fn twice(&self) -> (u8, u8) {
        (self.read(), self.count())
    }
}

pub trait Seeker: Stepper + Reader {}

pub trait Halves {
    fn half(&self) -> u8;

    final fn both(&self) -> (u8, u8) {
        (self.half(), self.half())
    }
}

pub trait Quarters: Halves {}

impl Counter for u8 {
    fn count(&self) -> u8 {
        *self
    }

    fn reset(&mut self) {
        *self = 0;
    }
}

impl Stepper for u8 {
    fn step(&mut self) {
        *self = 1;
    }
}

#[total]
#[never_panics]
pub fn only_counts<'a>(stepper: &'a dyn Stepper) -> &'a dyn Counter {
    stepper
}

pub fn sheds<'a>(counter: &'a (dyn Counter + Sync)) -> &'a dyn Counter {
    counter
}

pub fn behind_a_reference(stepper: &&dyn Stepper) -> u8 {
    let counter: &dyn Counter = *stepper;
    counter.count()
}

pub fn of_a_local() -> u8 {
    let mut byte: u8 = 3;
    let stepper: &mut dyn Stepper = &mut byte;
    let counter: &mut dyn Counter = stepper;
    counter.reset();
    byte
}

pub fn keeps_supertraits<'a>(seeker: &'a dyn Seeker) -> &'a dyn Reader {
    seeker
}

pub fn keeps_promises<'a>(quarters: &'a dyn Quarters) -> &'a dyn Halves {
    quarters
}
