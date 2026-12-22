// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Const arguments and lengths of over 32 bits.

fn get<const N: usize>() -> usize {
    N
}

pub fn passed() -> usize {
    get::<5_000_000_000>()
}

pub fn as_slice(array: &[(); 5_000_000_000]) -> &[()] {
    array
}

pub trait Modular {
    fn modulus(&self) -> u64;
}

#[derive(Clone, Copy)]
pub struct Residue<const M: u64>(pub u64);

impl<const M: u64> Modular for Residue<M> {
    fn modulus(&self) -> u64 {
        M
    }
}

type Field = Residue<0xFFFF_FFFF_0000_0001>;

fn modulus_of<T: Modular>(it: &T) -> u64 {
    it.modulus()
}

pub fn in_a_type(value: u64) -> (Field, u64) {
    let it: Field = Residue(value);
    (it, it.0 ^ it.modulus() ^ modulus_of(&it))
}

pub fn in_a_dyn(it: &Field) -> &dyn Modular {
    it
}

pub struct Point<T> {
    pub x: T,
}

pub fn in_a_field(point: &Point<Field>) -> u64 {
    point.x.0
}
