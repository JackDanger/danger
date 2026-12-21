// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `[x; N]` for elements of many sizes, at lengths around each way of filling.

#![dialect(Rust)]

use std::hint::black_box;

/// The array lies between two guards, which have to keep their values.
struct Guarded<T, const N: usize> {
    before: u64,
    array: [T; N],
    after: u64,
}

fn open<T: Copy + PartialEq, const N: usize>(value: T) -> usize {
    let guarded = Guarded {
        before: black_box(1),
        array: [value; N],
        after: black_box(2),
    };
    let equal = guarded.array.iter().filter(|it| **it == value).count();
    equal + (guarded.before + guarded.after - 3) as usize
}

macro_rules! lengths {
    ($name:literal, $value:expr, $($length:literal),+) => {
        print!("{}:", $name);
        $(
            let variable = black_box($value);
            let (constant, copied) = ([$value; $length], [variable; $length]);
            let equal = constant.iter().chain(&copied).filter(|it| **it == variable).count();
            print!(" {}", equal + open::<_, $length>(variable));
        )+
        println!();
    };
}

macro_rules! usual {
    ($name:literal, $value:expr) => {
        lengths!($name, $value, 0, 1, 2, 3, 7, 15, 16, 17, 31, 33, 100, 257, 4096);
    };
}

fn main() {
    usual!("zero byte", 0u8);
    usual!("byte", 0xabu8);
    usual!("negative byte", -3i8);
    usual!("bool", true);
    usual!("u16", 0x1234u16);
    usual!("zero i16", 0i16);
    usual!("u32", 7u32);
    usual!("zero u64", 0u64);
    usual!("i64", -1i64);
    usual!("zero float", 0.0f64);
    usual!("float", 1.5f32);
    usual!("u128", u128::MAX - 5);
    usual!("zero u128", 0u128);
    usual!("three bytes", [1u8, 2, 3]);
    usual!("pair", (1u8, 2u64));
    usual!("option", Some(9u32));
    usual!("unit", ());
    lengths!("large", [5u8; 200], 0, 1, 2, 3, 16, 17);
}
