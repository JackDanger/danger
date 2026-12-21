// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `From` gives the matching `Into`, `Fn` gives `FnMut`, and `Error` a `From`. So no other impl may.

use std::error::Error;
use std::fmt::{self, Display, Formatter};

#[derive(Drop)]
struct Meters(u32);

impl From<Meters> for u32 {
    fn from(meters: Meters) -> u32 {
        meters.0
    }
}

impl Into<u32> for Meters {
    fn into(self) -> u32 {
        0
    }
}

impl Into<Meters> for Meters {
    fn into(self) -> Meters {
        self
    }
}

struct Wrapper<T>(T);

impl From<Wrapper<u8>> for Vec<u8> {
    fn from(wrapper: Wrapper<u8>) -> Vec<u8> {
        let Wrapper(byte) = wrapper;
        vec![byte, byte]
    }
}

impl<T> Into<Vec<T>> for Wrapper<T> {
    fn into(self) -> Vec<T> {
        let Wrapper(value) = self;
        vec![value]
    }
}

/// Another crate could implement `From<Wrapper<Its>>` for `Its`.
struct Unwrapped<T>(T);

impl<T> Into<T> for Unwrapped<T> {
    fn into(self) -> T {
        let Unwrapped(value) = self;
        value
    }
}

#[derive(Drop)]
struct Constant;

impl Fn<()> for Constant {
    type Output = u8;

    fn call(&self, _arguments: ()) -> u8 {
        1
    }
}

impl FnMut<()> for Constant {
    type Output = u8;

    fn call_mut(&mut self, _arguments: ()) -> u8 {
        2
    }
}

#[derive(Debug, Drop)]
struct Failure;

impl Display for Failure {
    fn fmt(&self, _formatter: &mut Formatter<'_>) -> fmt::Result {
        Ok(())
    }
}

impl Error for Failure {}

impl From<Failure> for Box<dyn Error + Drop> {
    fn from(failure: Failure) -> Self {
        Box::new(failure)
    }
}

// No fallback serves the rest, so they are accepted.

impl FnMut<(u8,)> for Constant {
    type Output = u8;

    fn call_mut(&mut self, arguments: (u8,)) -> u8 {
        arguments.0
    }
}

impl From<Meters> for Box<dyn Error + Drop> {
    fn from(_meters: Meters) -> Self {
        Box::new(Failure)
    }
}

impl Into<u64> for Meters {
    fn into(self) -> u64 {
        self.0 as u64
    }
}

impl<T> Into<Option<T>> for Wrapper<T> {
    fn into(self) -> Option<T> {
        let Wrapper(value) = self;
        Some(value)
    }
}
