// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A raw pointer that is made from a borrowed constant outlasts its statement and its function.

#![dialect(Rust)]

use std::hint::black_box;
use std::ptr::{self, NonNull};
use std::time::Duration;

const BYTES: [u8; 3] = [1, 2, 3];
const LONG: [u8; 9] = [9; 9];
const NONE: usize = 0;
const PAIR: (u8, u16) = (4, 5);

/// A temporary's address would depend on the depth of the stack.
fn read<T: Copy>(make: fn() -> *const T) -> T {
    let pointer = black_box(make)();
    assert!(pointer == deeper(make));
    unsafe { *pointer }
}

#[inline(never)]
fn deeper<T>(make: fn() -> *const T) -> *const T {
    black_box(&[make; 64])[0]()
}

fn chosen() -> *const u8 {
    let pointer = (if black_box(true) { &PAIR.0 } else { &BYTES[0] }) as *const u8;
    black_box(pointer)
}

fn main() {
    println!("{:?}", read::<(u8, u16)>(|| &PAIR));
    println!("{}", read(|| &PAIR.1 as *const u16));
    println!("{}", read(|| BYTES.as_ptr()));
    println!("{}", read(|| BYTES[1..].as_ptr()));
    println!("{}", read(|| ptr::from_ref(&BYTES[black_box(2)])));
    println!("{}", read(|| ptr::from_ref(BYTES.iter().nth(2).unwrap())));
    println!("{:?}", read(|| ptr::from_ref(&Some(BYTES[1]))));
    println!("{:?}", read(|| NonNull::from(&Some(PAIR)).as_ptr().cast_const()));
    println!("{:?}", read(|| [&LONG].as_ptr()));
    println!("{}", read(|| ptr::from_ref(&Duration::MAX)).as_secs());
    println!("{}", read(chosen));

    // What may fault isn't computed while compiling.
    if NONE > 0 {
        read(|| ptr::from_ref(&(1 / NONE)));
        read(|| ptr::from_ref(&(NONE - 1)));
    }
}
