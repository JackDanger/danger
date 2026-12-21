// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

const AREA: u16 = unsafe { 255u16.unchecked_mul(257) };

macro_rules! show_each {
    ($($T:ident)*) => {$(
        let (least, most) = ($T::MIN, $T::MAX);
        unsafe {
            println!("{} {} {}", (most - 1).unchecked_add(1), (least + 1).unchecked_sub(1), (most / 3).unchecked_mul(3));
            println!("{} {}", most.unchecked_shl($T::BITS - 1), least.unchecked_shr($T::BITS - 1));
        }
    )*};
}

fn main() {
    println!("{AREA}");
    show_each!(u8 u32 u64 u128 usize i8 i32 i64 i128 isize);
    println!("{} {}", unsafe { i8::MAX.unchecked_neg() }, unsafe { (i128::MIN + 1).unchecked_neg() });
}
