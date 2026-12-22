// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An import gives terms to its module.

ghost { from Rattle.imports.specs.Sizes use limit };
ghost { from Rattle.imports.specs.Bounded ℕ (limit + 1) use capacity as eleven };

pub fn closed() -> u8
    ensures { result ≡ eleven }
{
    11
}

pub struct Buffer<T, const N: usize>(T);

impl<T, const N: usize> Buffer<T, N> {
    ghost { from Rattle.imports.specs.Bounded T N use IsShort, capacity };

    pub fn spare(items: &[T]) -> usize
        requires { IsShort items.now }
        ensures { result + length items.now ≡ capacity }
    {
        prove! { capacity ≡ N };
        N - items.len()
    }

    /// A clause's own binder isn't the import's `N`.
    pub fn size() -> usize
        ensures { (N : ℕ) → result ≡ capacity }
    {
        N
    }
}

pub fn four() -> usize
    ensures { result ≡ 4 }
{
    Buffer::<u8, 5>::spare(&[1])
}

pub trait Pair {
    ghost { use Rattle.imports.specs.Bounded Self 2 as two };

    fn join(all: &[Self])
        requires { two.IsShort all.now };

    final fn most() -> u8
        ensures { result ≡ two.capacity }
    {
        2
    }
}

pub struct Fixed<const n: u8>;

impl<const n: u8> Fixed<n> {
    ghost { from Rattle.imports.specs.Bounded ℕ n use capacity };

    pub fn later() -> impl Fn() -> u8 {
        || -> u8 ensures { result ≡ capacity } { n }
    }
}

/// The parameter isn't the `limit` of the import's terms.
pub fn hiding(limit: u8) -> u8
    ensures { result ≡ eleven }
{
    11
}
