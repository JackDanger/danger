// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives stage 0 the image's allocator and memory functions.

#[path = "../allocator.rs"]
mod allocator;

#[path = "../memory.rs"]
mod memory;

pub use allocator::Allocator as MiMalloc;
