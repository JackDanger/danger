// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A clause sees a signed const parameter as an integer, and a `bool` one as a `Bool`.

use std::marker::Model;

pub fn offset<const UP: i32>() -> i32
    ensures { result ≡ UP }
{
    prove! { UP ≡ UP +ℤ pos 0 };
    UP
}

pub fn below_zero() -> i32
    ensures { result +ℤ pos 3 ≡ pos 0 }
{
    offset::<-3>()
}

pub fn is_on<const ON: bool>() -> bool
    ensures { result ≡ ON }
{
    ON
}

pub fn is_off() -> bool
    ensures { result ≡ false }
{
    is_on::<false>()
}

pub fn ignores<const WORDS: isize>(value: u8) -> u8
    ensures { result ≡ value }
{
    value
}

#[derive(Drop)]
pub struct AtLeast<const LOW: i8> {
    value: i8,
    ghost is_above: { LOW ≤ℤ value },
}

impl<const LOW: i8> AtLeast<LOW> {
    pub fn lowest() -> Self {
        AtLeast { value: LOW }
    }

    pub fn get(&self) -> i8
        ensures { LOW ≤ℤ result }
    {
        self.value
    }
}

pub trait Shifted {
    ghost shift: { ℤ };

    fn shift(&self) -> i8
        ensures { result ≡ shift };
}

impl<const LOW: i8> Shifted for AtLeast<LOW> {
    ghost shift = { LOW };

    fn shift(&self) -> i8 {
        LOW
    }
}

pub fn through_a_closure<const UP: i16>() -> i16
    ensures { result ≡ UP }
{
    let read = || -> i16
        ensures { result ≡ UP }
    { UP };
    read()
}

pub struct Moved<const BY: i8> {
    start: i8,
}

/// A variant's function binds the name itself.
impl<const BY: i8> Model for Moved<BY> {
    ghost Value = { ℤ };

    ghost given: { ℤ } = { BY };

    ghost Moved = { λ start BY. start +ℤ BY };
}

impl<const BY: i8> Moved<BY> {
    pub fn new() -> Self
        ensures { result ≡ pos 0 +ℤ BY }
    {
        Moved { start: 0 }
    }
}
