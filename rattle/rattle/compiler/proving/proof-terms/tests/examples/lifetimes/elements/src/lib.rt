// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `&mut [T]` is shared at a shorter lifetime of its elements.

pub fn shorter<'r, 'a: 'r>(all: &'r mut [&'a u8]) -> &'r [&'r u8] {
    all
}

pub fn either(is_first: bool, first: &mut [&u8], second: &mut [&u8]) -> usize {
    let all: &[&u8] = if is_first { first } else { second };
    all.len()
}

// `T: 'a` shortens each lifetime that stays in the closure.
pub fn captured<'a, T: Drop + 'a>(_other: T, all: &'a mut [&'a mut u8]) {
    let _measure = || {
        all.len();
        all.first_mut();
    };
}
