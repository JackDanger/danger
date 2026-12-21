// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic functions that both crates point to.

pub trait Code {
    fn code() -> u8;
}

impl Code for u8 {
    fn code() -> u8 {
        1
    }
}

impl Code for u16 {
    fn code() -> u8 {
        2
    }
}

impl Code for u32 {
    fn code() -> u8 {
        4
    }
}

pub fn shifted<T: Code>(by: u8) -> u8 {
    T::code() << (by & 7)
}

#[inline(never)]
pub fn through(function: fn(u8) -> u8, by: u8) -> u8 {
    function(by)
}

#[inline(never)]
pub fn for_u8() -> fn(u8) -> u8 {
    shifted::<u8>
}

#[inline(never)]
pub fn for_u16() -> fn(u8) -> u8 {
    shifted::<u16>
}

#[inline(never)]
pub fn for_u32() -> fn(u8) -> u8 {
    shifted::<u32>
}

pub fn added<T: Code>(more: u8) -> u8 {
    T::code().wrapping_add(more)
}

#[inline(never)]
pub fn added_for_u8() -> fn(u8) -> u8 {
    added::<u8>
}
