// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pointer in an impl's associated type has the default contract, as one in a result does.

pub trait Make {
    type Output;

    fn make(&self) -> Self::Output;
}

impl Make for u8 {
    type Output = fn(u8) -> u8;

    fn make(&self) -> fn(u8) -> u8 {
        |it| it
    }
}

pub struct Hook(fn(u8) -> u8);

impl Make for Hook {
    type Output = fn(u8) -> u8;

    fn make(&self) -> fn(u8) -> u8 {
        self.0
    }
}

pub fn call(hook: &Hook) -> u8 {
    hook.make()(1u8.make()(2))
}
