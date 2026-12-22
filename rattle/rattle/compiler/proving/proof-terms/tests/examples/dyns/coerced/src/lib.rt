// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that a `dyn` can hide.

pub mod lending;

pub trait Size {
    fn size(&self) -> u8;
}

pub fn of_any(it: &dyn Size) -> u8 {
    it.size()
}

pub fn of_lasting<'a, T: Size + 'a>(it: &'a T) -> u8 {
    it.size()
}

/// `T` outlives any lifetime within the call.
pub fn of_generic<const N: usize, T: Size + Send>(it: &T) -> u8 {
    of_any(it) ^ of_lasting(it)
}

pub trait One {
    fn get(&self) -> u8
        ensures { result ≡ 1 };
}

/// Its value depends on the target.
pub struct Offset(isize);

impl One for Offset {
    fn get(&self) -> u8 {
        1
    }
}

pub fn get_any(it: &dyn One) -> u8 {
    it.get()
}

pub fn get_offset(it: &Offset) -> u8 {
    get_any(it)
}
