// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

const WEEKDAY: i32 = (-10i32).rem_euclid(7);

macro_rules! show_each {
    ($($T:ident)*) => {$(
        for a in [$T::MIN, -7, 0, 6, $T::MAX] {
            for b in [$T::MIN, -3, -1, 0, 3, $T::MAX] {
                print!("{:?} {:?}; ", a.checked_div_euclid(b), a.checked_rem_euclid(b));
            }
            println!();
        }
    )*};
}

fn main() {
    println!("{WEEKDAY}");
    show_each!(i8 i32 i64 i128);
}
