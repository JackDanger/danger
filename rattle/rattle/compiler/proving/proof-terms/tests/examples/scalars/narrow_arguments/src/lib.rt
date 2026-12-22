// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A const parameter that is narrower than a word has its own type's range.

fn get<const N: u32>() -> u32
    ensures { result ≡ N }
{
    N
}

pub fn passed() -> u32
    ensures { result ≡ 4294967295 }
{
    get::<4_294_967_295>()
}

pub fn passed_on<const N: u32>() -> u32
    ensures { result ≡ N }
{
    get::<N>()
}

pub fn in_a_closure<const N: u32>() -> u32 {
    (|| get::<N>())()
}

pub async fn in_a_future<const N: u32>() -> u32 {
    get::<N>()
}

pub fn choose<const IS_FIRST: bool, const A: u8, const B: u16>() -> u16
    ensures { result ≡ elim IS_FIRST [ true ↦ A | false ↦ B ] }
{
    if IS_FIRST { A as u16 } else { B }
}

pub fn chosen() -> u16
    ensures { result ≡ 255 }
{
    choose::<true, 255, 65_535>()
}

pub trait Modular {
    ghost prime: { ℕ };

    fn modulus(&self) -> u32
        ensures { result ≡ prime };

    fn other<const Q: u8>(&self) -> u8
        ensures { result ≡ Q };
}

#[derive(Clone, Copy)]
pub struct Residue<const P: u32>(pub u32);

impl<const P: u32> Modular for Residue<P> {
    ghost prime = { P };

    fn modulus(&self) -> u32 {
        P
    }

    fn other<const Q: u8>(&self) -> u8 {
        Q
    }
}

fn through_a_bound<T: Modular>(it: &T) -> (u32, u8)
    ensures { result ≡ (T-Modular.prime, 3) }
{
    (it.modulus(), it.other::<3>())
}

pub fn in_a_type(it: &Residue<7>) -> (u32, u8)
    ensures { result ≡ (7, 3) }
{
    through_a_bound(it)
}
