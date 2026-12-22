// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// C has to know the layout of what a transparent struct holds.

#![dialect(Rust)]

use std::mem::MaybeUninit;

#[repr(transparent)]
struct Pair((u8, u32));

#[repr(C)]
struct Own(Pair);

#[repr(C)]
struct Hidden(MaybeUninit<String>);

extern "C" fn own(_: Own) {}

extern "C" fn hidden(_: Hidden) {}

fn main() {}
