// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types that hold a `MaybeUninit`, and functions that fill and read one.

use core::mem::MaybeUninit;

pub struct Buffer([MaybeUninit<u8>; 4]);

pub fn blank() -> Buffer {
    Buffer([MaybeUninit::uninit(); 4])
}

pub fn copied<T: Copy>(room: &MaybeUninit<T>) -> MaybeUninit<T>
    ensures { result ≡ room.now }
{
    *room
}

pub fn copy_of_an_empty_one() -> MaybeUninit<u8> {
    copied(&MaybeUninit::uninit())
}

pub fn round_trip(value: u8) -> u8
    ensures { result ≡ value }
{
    let mut room = MaybeUninit::uninit();
    room.write(value);
    let copy = room;
    unsafe { copy.assume_init() }
}

pub fn through_a_reference(value: u8) -> u8
    ensures { result ≡ value }
{
    let room = MaybeUninit::new(value);
    let shared = &room;
    let copy = *shared;
    unsafe { *copy.assume_init_ref() }
}

pub fn replaced<T: Drop>(first: T, second: T) -> T
    ensures { result ≡ second }
{
    let mut room = MaybeUninit::new(first);
    unsafe {
        room.assume_init_drop();
        room.write(second);
        room.assume_init()
    }
}
