// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A model that depends on a bound: its value is what the bound's member makes of a number.

use core::marker::{Model, PhantomData};

pub trait Unpack {
    ghost meaning: { ℕ → Self };

    fn unpack(bits: u8) -> Self
        ensures { result ≡ meaning bits };
}

impl Unpack for u8 {
    ghost meaning = { λ bits. bits };

    fn unpack(bits: u8) -> u8 {
        bits
    }
}

/// It has the same values as a `u8`, and another meaning.
impl Unpack for u16 {
    ghost meaning = { λ bits. bits / 2 };

    fn unpack(bits: u8) -> u16 {
        (bits / 2) as u16
    }
}

#[keyed_by(Unpack)]
#[derive(Clone, Copy)]
pub struct Packed<T: Unpack> {
    bits: u8,
    kind: PhantomData<T>,
}

impl<T: Unpack> Model for Packed<T> {
    ghost Value = { T };
    ghost given: { ℕ → T } = { T-Unpack.meaning };
    ghost Packed = { λ bits kind meaning. meaning bits };
}

impl<T: Unpack> Packed<T> {
    pub fn new(bits: u8) -> Self
        ensures { result ≡ T-Unpack.meaning bits }
    {
        Packed { bits, kind: PhantomData }
    }

    pub fn get(&self) -> T
        ensures { result ≡ self.now }
    {
        T::unpack(self.bits)
    }

    pub fn set(&mut self, bits: u8)
        ensures { self.new ≡ T-Unpack.meaning bits }
    {
        self.bits = bits;
    }
}

/// A clause sees two numbers.
#[derive(Clone, Copy)]
pub struct Pair {
    pub whole: Packed<u8>,
    pub half: Packed<u16>,
}

pub fn pair(bits: u8) -> Pair
    ensures { (result.whole ≡ bits) × (result.half ≡ bits / 2) }
{
    Pair { whole: Packed::new(bits), half: Packed::new(bits) }
}

impl<T: Drop> Unpack for Option<T> {
    ghost meaning = { λ _. None };

    fn unpack(bits: u8) -> Option<T> {
        None
    }
}

/// Its header and its body have different witnesses for `u8: Drop`.
pub fn same(it: Packed<Option<u8>>) -> Packed<Option<u8>> {
    it
}

/// Its model depends on a constant.
#[derive(Clone, Copy)]
pub struct Above<const BASE: usize> {
    excess: u8,
}

impl<const BASE: usize> Model for Above<BASE> {
    ghost Value = { ℕ };
    ghost given: { ℕ } = { BASE };
    ghost Above = { λ excess base. excess + base };
}

impl<const BASE: usize> Above<BASE> {
    pub fn new(excess: u8) -> Self
        ensures { result ≡ excess + BASE }
    {
        Above { excess }
    }

    pub fn excess(&self) -> u8
        ensures { result + BASE ≡ self.now }
    {
        self.excess
    }
}

pub fn twelve() -> Above<10>
    ensures { result ≡ 12 }
{
    Above::new(2)
}
