// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// A generic impl forwards a constant that is a slice, text or a `dyn` pointer.

use std::fmt::Debug;

trait Described {
    const NUMBERS: &'static [u16];
    const NAME: &'static str;
    const SHOWN: &'static dyn Debug;
}

struct Plain;

struct Wrapped<T>(T);

impl Described for Plain {
    const NUMBERS: &'static [u16] = &[1, 2, 3];
    const NAME: &'static str = "plain";
    const SHOWN: &'static dyn Debug = &7u8;
}

impl<T: Described> Described for Wrapped<T> {
    const NUMBERS: &'static [u16] = T::NUMBERS;
    const NAME: &'static str = T::NAME;
    const SHOWN: &'static dyn Debug = T::SHOWN;
}

const LENGTH: usize = <Wrapped<Wrapped<Plain>>>::NUMBERS.len();

fn show<T: Described>() {
    println!("{:?} {} {:?}", T::NUMBERS, T::NAME, T::SHOWN);
}

fn main() {
    show::<Plain>();
    show::<Wrapped<Wrapped<Plain>>>();
    println!("{} {LENGTH}", Wrapped::<Plain>::NAME);
}
