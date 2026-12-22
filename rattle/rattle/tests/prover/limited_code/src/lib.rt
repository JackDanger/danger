// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code inside an item that `specs/Allows.antt` limits.

fn count() -> usize {
    let mut all = Vec::new();
    all.push(1u8);
    all.len()
}

pub fn later() -> impl Future<Output = usize> + Drop {
    async { count() }
}

pub const COUNT: fn() -> usize = || count();
