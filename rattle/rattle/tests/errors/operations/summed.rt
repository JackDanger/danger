// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::operations;

fn of_bools(flag: &mut bool) -> bool {
    unsafe { operations::fetch_add(&raw mut *flag, true) }
}

fn of_pointers(place: &mut *mut u8, amount: *mut u8) -> *mut u8 {
    unsafe { operations::fetch_add(&raw mut *place, amount) }
}

fn main() {}
