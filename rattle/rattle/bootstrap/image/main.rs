// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gathers what the compiler calls. Stage 1 writes the two files that this names.

#![no_main]

mod allocator;

// memory.rs replaces musl's memcpy/memset/memmove/memcmp with x86-64 SIMD. On AArch64,
// musl's own aarch64 implementations are optimized, so the build leaves them to it.
#[cfg(target_arch = "x86_64")]
mod memory;

#[path = "antt.shims"]
mod shims;

// This object has `main`, and a table of the shims.
#[link(name = "rattle.imports", kind = "static", modifiers = "+verbatim")]
unsafe extern "C" {}

#[global_allocator]
static ALLOCATOR: allocator::Allocator = allocator::Allocator;
