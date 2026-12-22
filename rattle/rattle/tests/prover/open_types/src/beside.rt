// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The other bounds on such a bound's subject.

pub trait Base<'a>: Copy {
    type Item;

    fn get(&self, byte: &'a u8) -> Self::Item;
}

pub trait Sub<'a>: Base<'a> {
    type Open;
}

impl<'a> Base<'a> for u8 {
    type Item = &'a u8;

    fn get(&self, byte: &'a u8) -> &'a u8 {
        byte
    }
}

impl<'a> Sub<'a> for u8 {
    type Open = &'a u16;
}

fn marker_after_it<T: for<'a> Base<'a> + Copy + Send>(it: T) -> (T, T) {
    (it, it)
}

fn fixes_a_supertraits<T: for<'a> Sub<'a, Item = &'a u8>>(it: &T, byte: &u8) -> u8 {
    *it.get(byte)
}

pub fn callers(byte: u8) -> u8 {
    fixes_a_supertraits(&marker_after_it(1u8).0, &byte)
}
