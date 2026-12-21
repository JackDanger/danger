// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A total method that calls an inherited one isn't recursive, though the call names its own table.

#[derive(Clone, Copy)]
pub struct A;

pub trait T {
    fn base(&self) -> u8;

    #[total]
    fn one(&self) -> u8 {
        self.base()
    }

    #[total]
    fn two(&self) -> u8 {
        self.one()
    }
}

impl T for A {
    #[total]
    fn base(&self) -> u8 {
        3
    }

    #[total]
    fn two(&self) -> u8 {
        self.one()
    }
}

#[total]
pub fn run() -> u8 {
    A.two()
}
