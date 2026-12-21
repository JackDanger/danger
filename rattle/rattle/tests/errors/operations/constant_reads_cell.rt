// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::sync::atomic::AtomicU32;

static COUNT: AtomicU32 = AtomicU32::new(1);

const fn first_count() -> u32 {
    unsafe { *(&raw const COUNT as *const u32) }
}

static COPIED: u32 = first_count();
const ADDRESS: &AtomicU32 = &COUNT;

const SCALAR: u32 = first_count();
const AFTER_A_STATIC: (u32, u32) = (COPIED, first_count());

static MIXED: ((), u32, AtomicU32) = ((), 2, AtomicU32::new(1));
const AFTER_NO_BYTES: ((), u32) = (MIXED.0, MIXED.1);

struct Count(u32);

static BORROWED: &u32 = &first_count();
static IN_A_BLOCK: fn() -> Count = || const { Count(MIXED.1) };
static IN_A_LENGTH: &[u8] = &[0; MIXED.1 as usize];
