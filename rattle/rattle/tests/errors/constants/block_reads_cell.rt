// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::sync::atomic::AtomicU32;

static COUNT: AtomicU32 = AtomicU32::new(1);

struct Uncopied(u32);

const fn first_count() -> Uncopied {
    Uncopied(unsafe { *(&raw const COUNT as *const u32) })
}

static COPIED: Uncopied = first_count();

static RUNS_AGAIN: fn() -> Uncopied = || const { first_count() };
