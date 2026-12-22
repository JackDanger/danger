// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A family's bounds are numbered apart from those of the trait around it.

trait Measured {}

impl Measured for u8 {}

impl<T> Measured for [T; 42] {}

trait Size {
    fn size(&self) -> usize;
}

impl<T: Measured> Size for T {
    fn size(&self) -> usize {
        core::mem::size_of::<T>()
    }
}

trait First {}

impl<T> First for T {}

trait Second {}

impl<T> Second for T {}

trait Above {}

impl Above for u8 {}

trait ByType: Above {
    type Made<T>: First + Second + Size + Drop;

    fn make<T: Copy>(value: T) -> Self::Made<T>;
}

impl ByType for u8 {
    type Made<T> = [u8; 42];

    fn make<T: Copy>(_value: T) -> [u8; 42] {
        [1; 42]
    }
}

trait ByMethod: Above {
    fn make<T: Copy>(value: T) -> impl First + Second + Size + Drop;
}

impl ByMethod for u8 {
    fn make<T: Copy>(value: T) -> impl First + Second + Size + Drop {
        [value; 42]
    }
}

fn by_type<M: ByType>() -> impl Size + Drop {
    M::make(1u8)
}

fn by_method<M: ByMethod>() -> impl Size + Drop {
    M::make(1u8)
}

fn size_of<T: Size>(value: &T) -> usize {
    value.size()
}

fn main() -> u8 {
    let (first, second) = (by_type::<u8>(), by_method::<u8>());
    if size_of(&first) == 42 && size_of(&second) == 42 { 0 } else { 1 }
}
