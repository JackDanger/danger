// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A name meets the bound that keeps two impls apart, so one type gets both.

trait Key {}

trait Show {
    ghost shown: { ℕ };

    fn show() -> u8
        ensures { result ≡ shown };
}

struct Point;

impl Key for u8 {}

impl Key for Point as Named {}

impl<T: Key> Show for T {
    ghost shown = { 1 };

    fn show() -> u8 {
        1
    }
}

impl Show for Point {
    ghost shown = { 2 };

    fn show() -> u8 {
        2
    }
}

fn by_key<T: Key>() -> u8
    ensures { result ≡ 1 }
{
    <T as Show>::show()
}

fn main() -> u8
    ensures { result ≡ 121 }
{
    u8::show() * 100 + Point::show() * 10 + by_key::<Named>()
}
