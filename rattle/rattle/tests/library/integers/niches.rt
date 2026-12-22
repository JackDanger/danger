// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `Option` of a `NonZero` uses 0 as its tag.

use std::any::Any;
use std::collections::HashMap;
use std::mem::size_of;
use std::num::{NonZero, NonZeroI8, NonZeroI64, NonZeroU8, NonZeroU32, NonZeroU128, NonZeroUsize};

#[derive(Clone, Copy, Debug, PartialEq)]
struct Handle {
    index: NonZeroU32,
    age: u32,
}

const SEVEN: Option<NonZeroU8> = NonZero::new(7);
static LAST: NonZeroI8 = NonZeroI8::MIN;

#[inline(never)]
fn sizes<T>() -> (usize, usize) {
    (size_of::<T>(), size_of::<Option<T>>())
}

#[inline(never)]
fn or<T: Copy, Wrapped: Into<T>>(it: Option<Wrapped>, other: T) -> T {
    match it {
        Some(value) => value.into(),
        None => other,
    }
}

fn name(it: Option<NonZeroU8>) -> &'static str {
    match it {
        SEVEN => "seven",
        Some(NonZeroU8::MAX) => "most",
        _ => "other",
    }
}

fn main() {
    println!("{:?} {:?}", sizes::<NonZero<u8>>(), sizes::<NonZero<i16>>());
    println!("{:?} {:?}", sizes::<NonZero<u32>>(), sizes::<NonZero<isize>>());
    println!("{} {} {}", size_of::<Option<NonZeroUsize>>(), size_of::<Option<Handle>>(), size_of::<NonZeroU128>());
    print!("{} {} ", or(NonZero::new(0u8), 9u8), or(NonZero::new(-1i64), 9i64));
    println!("{}", or(NonZero::new(1u128 << 100), 9u128));
    println!("{:?} {} {:?}", SEVEN, LAST, NonZeroI64::MAX.checked_mul(NonZeroI64::MAX));
    println!("{:x} {:?}", NonZero::new(-2).unwrap(), NonZero::new(3));
    println!("{} {} {}", name(NonZero::new(7)), name(NonZero::new(255)), name(None));
    let any: &dyn Any = &LAST;
    println!("{:?} {:?}", any.downcast_ref::<NonZeroI8>(), any.downcast_ref::<NonZeroU8>());

    let handles: Vec<Option<Handle>> =
        (0..3).map(|index| NonZero::new(index).map(|index| Handle { index, age: 0 })).collect();
    println!("{:?}", handles);
    let mut names = HashMap::new();
    names.insert(NonZeroU8::MAX, "last");
    println!("{:?} {}", names.get(&NonZeroU8::new(255).unwrap()), NonZeroU8::MIN | NonZeroU8::new(6).unwrap());
}
