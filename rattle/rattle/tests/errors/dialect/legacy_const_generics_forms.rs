// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

#[rustc_legacy_const_generics(0)]
fn early<const N: i32>(value: i32) -> i32 {
    value + N
}

#[rustc_legacy_const_generics(1, 2)]
fn few<const N: i32>(value: i32) -> i32 {
    value + N
}

#[rustc_legacy_const_generics(1)]
fn typed<T, const N: i32>(value: T) -> T {
    value
}

#[rustc_legacy_const_generics(one)]
fn malformed<const N: i32>(value: i32) -> i32 {
    value + N
}

struct Counter;

impl Counter {
    #[rustc_legacy_const_generics(1)]
    fn step<const N: i32>(&self, value: i32) -> i32 {
        value + N
    }
}

fn main() {}
