// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values of over 2 GiB, to and from C.

const LAST: usize = 2_199_999_999;

#[repr(C)]
#[derive(Clone, Copy)]
struct Large([u8; LAST + 1]);

type Ends = extern "C" fn(i32, i32, i32, i32, i32, i32, Large, u64) -> u64;

type WithEnds = extern "C" fn(u8, u8) -> Large;

unsafe extern "C" {
    safe fn ends(_: i32, _: i32, _: i32, _: i32, _: i32, _: i32, it: Large, after: u64) -> u64;
    safe fn with_ends(first: u8, last: u8) -> Large;
}

extern "C" fn our_ends(_: i32, _: i32, _: i32, _: i32, _: i32, _: i32, it: Large, after: u64) -> u64 {
    it.0[0] as u64 + it.0[LAST] as u64 + after
}

extern "C" fn ours_with_ends(first: u8, last: u8) -> Large {
    with_ends(first, last)
}

/// A large result lies above a large argument.
extern "C" fn same(it: Large) -> Large {
    it
}

#[inline(never)]
fn sum(make: WithEnds, add: Ends) -> u64 {
    add(0, 0, 0, 0, 0, 0, make(1, 2), 4)
}

#[inline(never)]
fn last_after(change: extern "C" fn(Large) -> Large) -> u64 {
    change(with_ends(0, 28)).0[LAST] as u64
}

fn main() -> u8 {
    (sum(with_ends, our_ends) + sum(ours_with_ends, ends) + last_after(same)) as u8
}
