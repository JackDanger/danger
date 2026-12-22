// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A family of types, and generic code that is compiled and proved before any impl of it.

#![dialect(Rust)]

pub trait Depth {
    fn depth(&self) -> u8;
}

pub trait Store {
    type Of<T: Depth>: Depth;

    fn put<T: Depth>(value: T) -> Self::Of<T>;

    fn peek<T: Depth>(stored: &Self::Of<T>) -> &T;

    fn map<A: Depth, B: Depth, F: Fn(A) -> B>(stored: Self::Of<A>, f: F) -> Self::Of<B>;

    fn newer<T>(old: T, new: T) -> T
        ensures { result ≡ new };
}

impl Depth for u8 {
    fn depth(&self) -> u8 {
        0
    }
}

impl<T: Depth> Depth for &T {
    fn depth(&self) -> u8 {
        T::depth(*self)
    }
}

pub fn put_twice<S: Store, T: Depth>(value: T) -> S::Of<S::Of<T>> {
    S::put(S::put(value))
}

pub fn through<S: Store>(value: u8) -> u8 {
    let (nested, lent) = (put_twice::<S, u8>(value), S::put(&value));
    if nested.depth() < lent.depth() {
        return **S::peek(&lent);
    }
    let flat = S::map(nested, |inner| *S::peek(&inner));
    *S::peek(&flat)
}

pub fn replace<S: Store>(old: u8, new: u8) -> u8
    ensures { result ≡ new }
{
    S::newer(through::<S>(old), new)
}
