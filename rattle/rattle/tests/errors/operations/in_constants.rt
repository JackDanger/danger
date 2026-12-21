// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::operations::{addr, atomic_load, field_offset, size_of, transmute};

struct Pair(u8, u8);

static BYTE: u8 = 0;

const SIZE: usize = unsafe { size_of::<Pair>() } + core::mem::offset_of!(Pair, 1);
const SIGNED: i8 = unsafe { transmute(255u8) };

const ADDRESS: usize = unsafe { addr(&raw const BYTE) };
const LOADED: u8 = unsafe { atomic_load(&raw const BYTE) };
const NO_FIELD: usize = unsafe { field_offset(&BYTE as *const u8) };
const LOADED_FIELD: usize = unsafe { field_offset((*(0 as *const (*const u8,))).0) };
