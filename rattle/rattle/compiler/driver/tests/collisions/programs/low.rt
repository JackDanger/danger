// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A dependency, with items that its interface shows and others that it hides.

#![dialect(Rust)]

pub trait Shape {
    type Unit;

    const SIDES: u8;

    fn area(&self) -> Self::Unit;

    fn corners(&self) -> u8 {
        Self::SIDES
    }
}

pub struct Square(pub u8);

impl Square {
    pub fn edge(&self) -> u8 {
        self.secret()
    }

    fn secret(&self) -> u8 {
        self.0
    }
}

impl Shape for Square {
    type Unit = u8;

    const SIDES: u8 = 4;

    fn area(&self) -> u8 {
        self.0 * self.0
    }
}

pub struct Unshared(pub *const u8);

struct Hidden(u64, u8);

static BASE: u8 = 50;

fn helper() -> u8 {
    let add = |it: Hidden| it.1 + BASE;
    add(pass(Hidden(1, 2)))
}

pub fn pass<T>(value: T) -> T {
    relay(value)
}

/// Only the specializer shows this to a dependent.
fn relay<T>(value: T) -> T {
    value
}

pub fn adder(amount: u8) -> impl Fn(u8) -> u8 {
    move |it| it + amount + helper()
}

pub mod nested {
    pub const DEPTH: u8 = 6;
}

#[macro_export]
macro_rules! twice {
    ($it:expr) => {{
        let own = 2;
        own * $it
    }};
}
