// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Only function pointers are `FnPtr`, and they have no lawful comparison.

use std::ptr::fn_addr;

fn bad_number() -> usize { fn_addr(1usize) }
fn bad_closure() -> usize { fn_addr(|| 1u8) }
fn bad_reference(f: &fn()) -> usize { fn_addr(f) }
fn bad_comparison(f: fn(&u8)) -> bool { f == f }

fn nothing() {}
const NOTHING: fn() = nothing;
fn bad_pattern(f: fn()) -> bool { matches!(f, NOTHING) }

fn borrowing(f: unsafe fn(&u8) -> &u8) -> usize { fn_addr(f) }
