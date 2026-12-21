// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A function is refused exactly if its name starts with `bad`.

use core::cell::UnsafeCell;

#[derive(Drop)]
struct Pair<T>(u8, T);

const NUMBERS: Pair<u8> = Pair(1, 2);
const WITH_CELL: Pair<UnsafeCell<u8>> = Pair(1, UnsafeCell::new(2));
const KEPT: &[Pair<u8>] = &[pair(3)];

const fn pair(second: u8) -> Pair<u8> { Pair(1, second) }

fn whole() -> &'static Pair<u8> { &NUMBERS }
fn field() -> &'static u8 { &NUMBERS.1 }
fn bad_cell() -> &'static Pair<UnsafeCell<u8>> { &WITH_CELL }

fn nothing_to_change() -> &'static mut [u8] { &mut [] }
fn bad_something_to_change() -> &'static mut [u8] { &mut [1] }
