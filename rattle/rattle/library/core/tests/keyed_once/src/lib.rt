// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A number's double is worked out once, through a `&`, and is known to be that number's.

#![total]

use core::sync::{KeyedOnce, Suits};

#[derive(Clone, Copy)]
pub struct Double(pub u64);

impl Suits<u32> for Double {
    ghost suits = { λ key it. it.field-0 ≡ 2 * key };
}

#[derive(Drop)]
pub struct Number {
    pub value: u32,
    double: KeyedOnce<u32, Double>,
    ghost is_its_own: { double ≡ value },
}

impl Number {
    pub fn new(value: u32) -> Number
        ensures { result.value ≡ value }
    {
        Number { value, double: KeyedOnce::new(&value) }
    }

    #[never_panics]
    pub fn double(&self) -> u64
        ensures { result ≡ 2 * self.now.value }
    {
        match self.double.get() {
            Some(known) => known.0,
            None => match self.double.set(Double(2 * self.value as u64)) {
                Ok(stored) => stored.0,
                Err(spare) => spare.0,
            },
        }
    }
}

/// A key may borrow.
#[derive(Clone, Copy)]
pub struct Length(pub usize);

impl<'a> Suits<&'a [u8]> for Length {
    ghost suits = { λ key it. it.field-0 ≡ length key.now };
}

#[derive(Drop)]
pub struct Measured<'a> {
    pub bytes: &'a [u8],
    length: KeyedOnce<&'a [u8], Length>,
    ghost is_its_own: { length.now ≡ bytes.now },
}

impl<'a> Measured<'a> {
    pub fn new(bytes: &'a [u8]) -> Measured<'a>
        ensures { result.bytes.now ≡ bytes.now }
    {
        Measured { bytes, length: KeyedOnce::new(&bytes) }
    }

    pub fn length(&self) -> usize
        ensures { result ≡ length self.now.bytes.now }
    {
        match self.length.set(Length(self.bytes.len())) {
            Ok(stored) => stored.0,
            Err(spare) => spare.0,
        }
    }

    pub fn known_length(&self) -> Option<usize>
        ensures { (it : ℕ) → result ≡ Some it → it ≡ length self.now.bytes.now }
    {
        match self.length.get() {
            Some(known) => Some(known.0),
            None => None,
        }
    }
}

/// A generic type can hold one too.
#[derive(Drop)]
#[keyed_by(Suits)]
pub struct Pair<K, T: Suits<K>> {
    left: KeyedOnce<K, T>,
    right: KeyedOnce<K, T>,
    ghost agree: { left ≡ right },
}

impl<K, T: Suits<K> + Copy> Pair<K, T> {
    pub fn copy_over(&self) -> bool {
        match self.left.get() {
            Some(known) => self.right.set(*known).is_ok(),
            None => false,
        }
    }
}
