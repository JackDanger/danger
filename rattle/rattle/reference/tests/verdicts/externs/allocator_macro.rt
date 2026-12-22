// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: nothing visible has this name

macro_rules! global_allocator {
    (#[global_allocator] static $name:ident: $type:ty = $value:expr;) => { fn written() -> u8 { 0 } };
}

#[global_allocator]
static HEAP: std::alloc::Heap = std::alloc::Heap;

fn main() -> u8 { written() }
