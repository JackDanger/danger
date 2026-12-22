// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Its 80,000 functions take over 2 GiB even at O3, so many reach `mix` and `STEP` through stubs.

static STEP: u64 = 1;
static TO_STEP: &'static u64 = &STEP;

pub struct Words(u128, u128, u128, u128);

/// Each call takes a lot of code to pass these.
#[inline(never)]
fn mix(
    sum: u64,
    step: &u64,
    a: u128,
    b: u128,
    c: u128,
    d: u128,
    e: u128,
    f: u128,
    g: u128,
    h: u128,
    i: u128,
    j: u128,
    k: u128,
    l: u128,
) -> u64 {
    let all = a ^ b ^ c ^ d ^ e ^ f ^ g ^ h ^ i ^ j ^ k ^ l;
    sum + *step + (all % 256) as u64
}

macro_rules! ten_times {
    ($($it:tt)*) => {
        $($it)* $($it)* $($it)* $($it)* $($it)* $($it)* $($it)* $($it)* $($it)* $($it)*
    };
}

macro_rules! one {
    () => {
        #[inline(never)]
        pub fn run(mut sum: u64, w: &crate::Words) -> u64 {
            ten_times! { ten_times! {
                sum = crate::mix(
                    sum, &crate::STEP, w.0, w.1, w.2, w.3, w.0, w.1, w.2, w.3, w.0, w.1, w.2, w.3,
                );
            } }
            sum
        }
    };
}

macro_rules! modules {
    ($inner:ident: $($name:ident)*) => {
        $(mod $name { $inner!(); })*

        #[inline(never)]
        pub fn run(mut sum: u64, w: &crate::Words) -> u64 {
            $(sum = $name::run(sum, w);)*
            sum
        }
    };
}

macro_rules! ten {
    () => { modules!(one: a b c d e f g h i j); };
}

macro_rules! hundred {
    () => { modules!(ten: a b c d e f g h i j); };
}

macro_rules! thousand {
    () => { modules!(hundred: a b c d e f g h i j); };
}

macro_rules! ten_thousand {
    () => { modules!(thousand: a b c d e f g h i j); };
}

modules!(ten_thousand: a b c d e f g h);

fn main() -> u8 {
    // The code lies between the read-only statics and those that hold a pointer.
    let code_size = &TO_STEP as *const &u64 as usize - &STEP as *const u64 as usize;
    if code_size < 1 << 31 {
        return 1;
    }
    if run(0, &Words(1, 2, 4, 8)) != 16 * 100 * 80_000 {
        return 2;
    }
    42
}
