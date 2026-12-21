// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call through a descriptor gives each kind of argument and result to the function.

fn mixed(
    a: u8,
    x: f64,
    small: (u16, u16),
    wide: (u64, u32),
    _nothing: (),
    y: f32,
    large: (u64, u64, u64),
    last: i8,
) -> bool {
    let has_scalars = a == 1 && x == 2.5 && y == 7.5 && last == -11;
    has_scalars && small.1 == 4 && wide.0 == 5 && wide.1 == 6 && large.2 == 10
}

fn halve(x: f64) -> f64 {
    if x == 3.0 { 1.5 } else { 0.0 }
}

fn swap(both: (u64, u64)) -> (u64, u64) {
    (both.1, both.0)
}

fn second<T: Copy>(_first: T, second: T) -> T {
    second
}

fn apply<A, B>(function: fn(A) -> B, argument: A) -> B {
    function(argument)
}

pub fn pass() -> bool {
    let many: fn(u8, f64, (u16, u16), (u64, u32), (), f32, (u64, u64, u64), i8) -> bool = mixed;
    let of_scalars: fn(i16, i16) -> i16 = second::<i16>;
    let of_pairs: fn((u8, u64), (u8, u64)) -> (u8, u64) = second::<(u8, u64)>;

    many(1, 2.5, (3, 4), (5, 6), (), 7.5, (8, 9, 10), -11)
        && of_scalars(1, -2) == -2
        && of_pairs((1, 2), (3, 4)).1 == 4
        && apply(halve, 3.0) == 1.5
        && apply(swap, (1, 2)).1 == 1
}
