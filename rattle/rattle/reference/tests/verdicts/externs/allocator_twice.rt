// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: it is defined twice

#[global_allocator]
static ONE: std::alloc::Heap = std::alloc::Heap;

#[global_allocator]
static TWO: std::alloc::Heap = std::alloc::Heap;

fn main() -> u8 { 0 }
