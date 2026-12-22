// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparisons through the traits agree with the operators, at the edges of each type.

use std::cmp::Ordering;

fn tests<T: PartialOrd>(a: &T, b: &T) -> u32 {
    (a < b) as u32 | ((a <= b) as u32) << 1 | ((a > b) as u32) << 2 | ((a >= b) as u32) << 3
}

fn branches<T: PartialOrd>(a: &T, b: &T) -> u32 {
    let mut found = 0;
    if a < b {
        found += 1;
    }
    if a >= b {
        found += 20;
    } else if a > b {
        found += 300;
    }
    found
}

fn name<T: PartialOrd>(a: &T, b: &T) -> char {
    match a.partial_cmp(b) {
        Some(Ordering::Less) => '<',
        Some(Ordering::Equal) => '=',
        Some(Ordering::Greater) => '>',
        None => '?',
    }
}

fn rank<T: Ord>(a: &T, b: &T) -> i64 {
    a.cmp(b) as i64 * 3 + (a.cmp(b) == Ordering::Equal) as i64 * 10
}

fn partial<T: PartialOrd>(label: &str, values: &[T]) {
    print!("{label}:");
    for a in values {
        print!(" ");
        for b in values {
            print!("{}{:x}{},", name(a, b), tests(a, b), branches(a, b));
        }
    }
    println!();
}

fn total<T: Ord + Copy>(label: &str, values: &[T]) {
    partial(label, values);
    print!("{label} ranks:");
    for a in values {
        for b in values {
            let (least, most) = ((*a).min(*b), (*a).max(*b));
            print!(" {}{}{}", rank(a, b), name(&least, a), name(&most, a));
        }
    }
    println!();
}

fn below<T: PartialOrd + Copy>(a: T, b: T) -> bool {
    a < b
}

fn against_constants(word: u64, small: i8, float: f64) -> String {
    let wide = if word < 1 << 40 { u64::MAX } else { 1 << 33 };
    let sign = if small > -3 { -7i32 } else { 7 };
    format!(
        "{} {} {} {} {} {} {}",
        below(word, 7),
        below(7, word),
        below(small, -1),
        below(float, 8.0),
        below(-0.0, float),
        wide,
        sign
    )
}

fn main() {
    total("bool", &[false, true]);
    total("char", &['\0', 'a', '\u{10FFFF}']);
    total("u8", &[0u8, 1, 127, 128, 255]);
    total("i8", &[i8::MIN, -1, 0, 1, i8::MAX]);
    total("u16", &[0u16, 255, 256, 32768, u16::MAX]);
    total("i16", &[i16::MIN, -256, 0, 255, i16::MAX]);
    total("u32", &[0u32, 1 << 31, u32::MAX]);
    total("i32", &[i32::MIN, -1, 0, i32::MAX]);
    total("u64", &[0u64, 1 << 32, 1 << 63, u64::MAX]);
    total("i64", &[i64::MIN, -1, 0, 1 << 32, i64::MAX]);
    total("u128", &[0u128, 1 << 64, u128::MAX]);
    total("i128", &[i128::MIN, -1, 0, 1 << 64]);
    let (far, nan) = (f32::INFINITY, f32::NAN);
    partial("f32", &[-far, -1.5, -0.0, 0.0, 1e-45, far, nan]);
    let (far, nan) = (f64::INFINITY, f64::NAN);
    partial("f64", &[-far, -1.5, -0.0, 0.0, 5e-324, far, nan]);

    let words = [0, 6, 7, 8, 1 << 40, u64::MAX];
    let smalls = [i8::MIN, -3, -2, -1, 0, i8::MAX];
    let floats = [-1.0, -0.0, 0.0, 8.0, nan, 9.0];
    for i in 0..6 {
        println!("{}", against_constants(words[i], smalls[i], floats[i]));
    }
    println!("{:?}", [4, 5, 9, 10].map(|it| (5..10).contains(&it)));
}
