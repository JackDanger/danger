// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

pub const ONE: fn() -> u8 = || 1;
pub const TABLE: &[fn() -> u8] = &[|| 2];

pub const fn four() -> fn() -> u8 {
    || 4
}
