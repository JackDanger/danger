// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two copies of `pass` never run. The type of one is half of the other's, which is too large. There is
//! enough else for threads to take them apart, and it has types of its own.

use levels::{Left, Level14, Level15, Right};

trait Names {
    type Large;
}

impl<T> Names for Left<T> {
    type Large = Left<Level14<Left<T>>>;
}

impl<T> Names for Right<T> {
    type Large = Left<Level15<T>>;
}

fn pass<T: Names>(it: T::Large) -> T::Large {
    it
}

#[inline(never)]
fn take(_pointer: *const u8) {}

fn point<T: Names>() {
    if core::mem::size_of::<T>() == 9 {
        let function: fn(T::Large) -> T::Large = pass::<T>;
        take(&raw const function as *const u8);
    }
}

#[derive(Clone, Copy)]
struct Pair<T>(T, u8);

#[inline(never)]
fn second<T: Copy>(pair: Pair<T>) -> u8 {
    pair.1
}

macro_rules! with_lengths {
    ($($name:ident $length:literal)*) => {
        $(
            #[inline(never)]
            pub fn $name(byte: u8) -> u8 {
                crate::second(crate::Pair([byte; $length], byte))
            }
        )*
    };
}

macro_rules! modules {
    ($($name:ident)*) => {
        $(
            mod $name {
                with_lengths!(a 1 b 2 c 3 d 4 e 5 f 6 g 7 h 8 i 9 j 10 k 11 l 12 m 13 n 14 o 15 p 16);
            }
        )*
    };
}

mod half {
    #[inline(never)]
    pub fn run() {
        crate::point::<levels::Left<u8>>();
    }
}

modules!(a b c d e f g h i);

mod whole {
    #[inline(never)]
    pub fn run() {
        crate::point::<levels::Right<u8>>();
    }
}

fn main() -> u8 {
    half::run();
    whole::run();
    let byte = a::a(a::b(a::c(a::d(a::e(a::f(a::g(a::h(7))))))));
    a::i(a::j(a::k(a::l(a::m(a::n(a::o(a::p(byte))))))))
}
