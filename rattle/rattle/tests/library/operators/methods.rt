// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Methods of numbers, `bool` and `char`, at the ends of their ranges.

#![dialect(Rust)]

macro_rules! integer {
    ($name:ident: $T:ident) => {
        fn $name(a: $T, b: $T) {
            println!("{:?} {:?} {:?}", a.overflowing_add(b), a.overflowing_sub(b), a.overflowing_mul(b));
            println!("{} {} {} {:?}", a.abs_diff(b), a.div_euclid(b), a.rem_euclid(b), a.checked_neg());
            println!("{:?} {:?} {:?}", b.checked_pow(0), b.checked_pow(7), b.checked_pow(127));
            if a > 0 {
                println!("{} {} {}", a.isqrt(), a.ilog2(), a.ilog10());
            }
        }
    };
}

integer!(of_u8: u8);
integer!(of_i8: i8);
integer!(of_usize: usize);
integer!(of_u128: u128);
integer!(of_i128: i128);

fn integers() {
    of_u8(255, 2);
    of_u8(0, 3);
    of_i8(-128, -2);
    of_i8(-128, 3);
    of_i8(100, -7);
    of_usize(usize::MAX, 10);
    of_u128(u128::MAX, 2);
    of_i128(i128::MIN + 1, -2);
    println!("{} {} {}", 3u128.pow(80), (-3i128).pow(79), i128::MIN.abs_diff(i128::MAX));
    println!("{} {} {}", 200u8.div_ceil(7), 65u16.next_power_of_two(), (-5i128).abs());
    println!("{:?} {} {}", i16::MIN.checked_abs(), 0i32.is_positive(), (-1i64).is_negative());
}

fn bytes() {
    println!("{:?} {:?}", 0x0102_0304u32.to_be_bytes(), (-2i16).to_le_bytes());
    println!("{:x} {:x}", 0x0102_0304_0506_0708u64.swap_bytes(), 0x12u8.swap_bytes());
    println!("{} {} {}", u16::from_be_bytes([1, 2]), i32::from_be_bytes([255, 0, 0, 1]), i64::BITS);
}

fn in_radix(text: &str) {
    println!("{:?} {:?}", u8::from_str_radix(text, 16), i8::from_str_radix(text, 16));
}

fn float(value: f64) {
    let short = value as f32;
    println!("{} {} {} {}", value.is_finite(), value.is_infinite(), value.is_sign_negative(), short.is_sign_positive());
    println!("{:?} {:?} {:?} {:?}", value.signum(), value.fract(), value.recip(), 2f64.copysign(value));
    println!("{:?} {:?} {:?} {:?}", value.to_degrees(), value.to_radians(), short.to_degrees(), short.to_radians());
    println!("{:?} {:?}", value.total_cmp(&0.0), short.total_cmp(&-1.0));
    println!("{:?} {:?}", short.clamp(-1.0, 1.0), short.powi(2));
}

fn character(mut it: char) {
    println!("{} {} {} {}", it.is_ascii_hexdigit(), it.is_ascii_graphic(), it.is_control(), it.eq_ignore_ascii_case(&'F'));
    it.make_ascii_uppercase();
    println!("{}", u32::from(it));
}

fn main() {
    integers();
    bytes();
    for text in ["", "-", "+7f", "80", "-80", "-81", "100", "1g", "+-1", "100g"] {
        in_radix(text);
    }
    for value in [-0.0, 0.0, -2.75, 90.5, f64::NEG_INFINITY] {
        float(value);
    }
    for it in ['f', 'G', ' ', '\u{85}', 'é'] {
        character(it);
    }
    println!("{:?} {:?} {}", true.then(|| 1), false.then(|| 1), std::f64::consts::TAU);
}
