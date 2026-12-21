// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: an assumption has a rival for a goal with unknowns

use core::mem::size_of;

struct C<T: Copy>(T);
fn size<T: Copy>(_: T) -> usize { size_of::<T>() }
fn g<'b, T: 'b + Copy>(_t: T, _p: *const C<&'b T>) {}
fn k<'a>(b: bool) -> usize where &'a u64: Copy { let n = 0; if b { g(n, loop {}); } size(n) }
fn main() -> u8 { k(false) as u8 }
