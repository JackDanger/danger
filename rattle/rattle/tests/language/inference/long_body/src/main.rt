// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Enough stuck goals that they sleep, and enough variables that they are indexed.

#![dialect(Rust)]

trait Widen {
    type Wide;

    fn widen(self) -> Self::Wide;
}

impl Widen for u8 {
    type Wide = u16;

    fn widen(self) -> u16 {
        self as u16
    }
}

impl Widen for bool {
    type Wide = u32;

    fn widen(self) -> u32 {
        self as u32
    }
}

fn widened<W: Widen>(value: Option<W>) -> Option<W::Wide> {
    value.map(W::widen)
}

fn apply<X>(value: X, function: impl Fn(X) -> u32) -> u32 {
    function(value)
}

macro_rules! six_times {
    ($($code:tt)*) => { $($code)* $($code)* $($code)* $($code)* $($code)* $($code)* };
}

fn main() {
    let name = "first";
    six_times! { six_times! { let filler = 0; print!("{}", filler); } }
    println!(" {}", name);

    let name = "second";
    {
        let name = "inner";
        println!("{}", name);
    }
    let other = "other";
    println!("{} {}", name, other);

    // Only `u8` is left once this has to be a number.
    let mut narrow = None;
    let wide = widened(narrow);
    narrow = Some(1);
    println!("{:?}", wide.map(|it| it.count_zeros()));
    println!("{:?}", widened(narrow).map(|it| it.count_zeros()));

    // The closure's bound sleeps while the first argument is checked.
    println!("{}", apply(u8::from(true), |it| it.count_zeros()));
}
