// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Constants and statics that hold a struct of one integer. This crate has no proof and no tactic.

#![total]

use core::num::NonZero;

pub const FIVE: NonZero<u32> = NonZero::new(5).unwrap();
pub const BACK: Option<NonZero<i8>> = NonZero::new(-3);
pub const NONE: Option<NonZero<u64>> = NonZero::new(0);
pub const HUGE: NonZero<u128> = NonZero::new(1 << 100).unwrap();

pub static STEPS: [NonZero<usize>; 3] = [
    NonZero::<usize>::MIN,
    NonZero::new(8).unwrap(),
    NonZero::<usize>::MAX,
];

#[derive(Clone, Copy)]
pub struct Port(NonZero<u16>);

impl Port {
    pub const fn new(number: NonZero<u16>) -> Port {
        Port(number)
    }
}

pub struct Service {
    pub port: Port,
    pub retries: Option<NonZero<u8>>,
    pub offset: NonZero<isize>,
}

pub static ECHO: Service = Service {
    port: Port::new(NonZero::new(7).unwrap()),
    retries: NonZero::new(2),
    offset: NonZero::new(-4).unwrap(),
};

pub fn echo() -> &'static Service {
    &ECHO
}

pub trait Blocks {
    const SIZE: NonZero<u32>;
}

impl Blocks for Port {
    const SIZE: NonZero<u32> = NonZero::new(16).unwrap();
}
