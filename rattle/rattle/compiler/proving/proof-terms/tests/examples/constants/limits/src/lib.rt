// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's constants are members of its bounds. `bounded` uses these impls, and adds its own.

pub trait Bounded {
    const MAX: Self;
    const NAME: &'static str;
    const BITS: u32 = 8;

    ghost is_bytes: { BITS % 8 ≡ 0 };

    fn top() -> Self
        ensures { result ≡ MAX }
    {
        Self::MAX
    }
}

impl Bounded for u8 {
    const MAX: u8 = 255;
    const NAME: &'static str = "u8";

    ghost is_bytes = { refl };
}

impl Bounded for isize {
    const MAX: isize = -1;
    const NAME: &'static str = "negative";
    const BITS: u32 = 64;

    ghost is_bytes = { refl };
}

#[total]
#[never_panics]
pub fn highest<T: Bounded>() -> T
    ensures { result ≡ T-Bounded.MAX }
{
    T::MAX
}

pub fn name<T: Bounded>() -> &'static str {
    T::NAME
}

pub trait Vacant<T> {
    const NONE: Option<T>;
}

impl Vacant<fn(&u8) -> &u8> for u8 {
    const NONE: Option<fn(&u8) -> &u8> = None;
}

fn takes_vacant<T, V: Vacant<T>>() {}

/// Only the trait's argument gives its constant a function pointer.
pub fn passes_vacant() {
    takes_vacant::<fn(&u8) -> &u8, u8>();
}

pub trait Counted {
    const COUNT: usize;
}

pub struct Wrapper<T>(pub T);

impl<T: Counted> Counted for Wrapper<T> {
    const COUNT: usize = T::COUNT;
}

impl<T: Bounded> Wrapper<T> {
    pub const BITS: u32 = T::BITS;
    pub const NAME: &'static str = T::NAME;
}

impl<const N: usize> Counted for [u8; N] {
    const COUNT: usize = N;
}

pub fn count<T: Counted>() -> usize
    ensures { result ≡ T-Counted.COUNT }
{
    T::COUNT
}
