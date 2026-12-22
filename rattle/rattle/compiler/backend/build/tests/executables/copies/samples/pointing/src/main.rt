// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each pointer has to lead to the code for its own type, whichever crate or thread takes it first.

use codes::{Code, added, added_for_u8, for_u8, for_u16, for_u32, shifted, through};
use std::{ptr, thread};

#[derive(Drop)]
struct Next<T>(T);

impl<T: Code> Code for Next<T> {
    fn code() -> u8 {
        T::code() ^ 1
    }
}

#[inline(never)]
fn own_u8() -> fn(u8) -> u8 {
    shifted::<u8>
}

#[inline(never)]
fn own_u16() -> fn(u8) -> u8 {
    shifted::<u16>
}

#[inline(never)]
fn own_u32() -> fn(u8) -> u8 {
    shifted::<u32>
}

#[inline(never)]
fn own_added<T: Code>() -> fn(u8) -> u8 {
    added::<T>
}

fn show(name: &str, first: fn(u8) -> u8, second: fn(u8) -> u8) {
    let is_same = ptr::fn_addr_eq(first, second);
    println!("{name}: {is_same} {} {}", through(first, 1), through(second, 2));
}

fn main() -> u8 {
    show("theirs first", for_u8(), own_u8());
    show("ours first", own_u16(), for_u16());
    show("other types", own_u8(), own_u16());
    show("nested", shifted::<Next<u16>>, shifted::<Next<Next<u16>>>);
    show("generic first", own_added::<u8>(), added_for_u8());

    let other = thread::spawn(|| for_u32());
    let ours = own_u32();
    show("at once", ours, other.join());
    0
}
