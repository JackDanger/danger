// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

use std::ptr;

fn main() {
    let mut value = 5u32;
    unsafe { ptr::write_volatile(&mut value, 9) };
    let read = unsafe { ptr::read_volatile(&value) };
    let target = &raw mut value;
    unsafe { target.write_volatile(read + 1) };
    let again = unsafe { (&raw const value).read_volatile() };
    let all = [1u16, 2, 3];
    let middle = unsafe { all.as_ptr().add(1).read_volatile() };
    println!("{read} {again} {middle}");
}
