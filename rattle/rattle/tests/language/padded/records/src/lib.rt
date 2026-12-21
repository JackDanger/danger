// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `repr(C)` struct with private fields before, between and after its public ones.

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Record {
    before: u8,
    pub first: u8,
    between: u8,
    pub second: u8,
    after: u8,
}

pub fn record() -> Record {
    Record {
        before: 0,
        first: 1,
        between: 2,
        second: 9,
        after: 4,
    }
}
