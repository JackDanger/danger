// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a global allocator is a static

#[global_allocator]
const HEAP: std::alloc::Heap = std::alloc::Heap;

fn main() -> u8 { 0 }
