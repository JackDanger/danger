// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A static can point to a closure that another crate's constant makes, or have one as a `dyn`.

#![dialect(Rust)]

static ALL: [fn() -> u8; 3] = [makers::ONE, makers::TABLE[0], makers::four()];

static DOUBLE: &(dyn Fn(u8) -> u8 + Sync) = &|it| it * 2;

static FIRST: &(dyn Fn(&[u8]) -> &u8 + Sync) = &|all| &all[0];

fn main() -> u8 {
    DOUBLE(ALL[0]() + ALL[1]() + ALL[2]()) + *FIRST(&[1, 2])
}
