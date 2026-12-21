// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A path that starts with `::` starts at a dependency, even if a module has that name.

use ::core::mem::size_of;

mod core {
    pub mod mem {
        pub fn size_of<T>() -> usize {
            8
        }
    }
}

#[derive(Clone, ::core::marker::Copy)]
struct Wrapper(::core::option::Option<u8>);

macro_rules! size {
    ($type:ty) => { ::core::mem::size_of::<$type>() };
}

fn twice<T: ::core::marker::Copy>(value: T) -> (T, T) {
    (value, value)
}

fn main() -> u8 {
    let sizes = core::mem::size_of::<u8>() + size_of::<u32>() + size!(::core::ops::Range<u8>);
    match twice(Wrapper(Some(1))).0.0 {
        ::core::option::Option::Some(one) => sizes as u8 + one,
        ::core::option::Option::None => 0,
    }
}
