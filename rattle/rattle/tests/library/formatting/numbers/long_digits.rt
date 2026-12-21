// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::{self, Write};

/// It keeps what it is given, so nothing is lent a `String`.
struct Sink(Vec<u8>);

impl Write for Sink {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0.extend_from_slice(text.as_bytes());
        Ok(())
    }
}

fn around_powers() {
    let mut power: u128 = 1;
    for _ in 0..39 {
        println!("{} {} {} {}", power - 1, power, power + 1, -(power as i128));
        if let Ok(small) = u64::try_from(power) {
            println!("{} {} {:#x} {:o} {:b}", small - 1, small, small, small, small);
        }
        power = power.saturating_mul(10);
    }
    for shift in [63, 64, 65, 90, 127] {
        let number = 1u128 << shift;
        println!("{} {} {:X} {:#o} {:#b}", number - 1, number, number - 1, number, number);
    }
    println!("{} {} {} {}", u64::MAX, i64::MIN, u128::MAX, i128::MIN);
    println!("{:x} {:X} {:o} {:b}", -1i8, i16::MIN, -2i32, -3i128);
}

fn each_pair() {
    let mut text = String::new();
    for number in 0..10_100u32 {
        write!(text, "{number}").unwrap();
    }
    let sum = text.bytes().fold(
        0u64,
        |sum, byte| sum.wrapping_mul(31).wrapping_add(byte as u64),
    );
    println!("{} {sum}", text.len());
}

fn fill() {
    for width in [0, 1, 3, 15, 16, 17, 18, 19, 32, 33, 35, 36, 70] {
        println!("[{:<width$}] [{:*>width$}] [{:é^width$}] [{:0width$}] [{:+0width$}]", "ab", "éa", "c", -42, 7u128);
        let mut sink = Sink(Vec::new());
        write!(sink, "[{:>width$}] [{:-^width$.1}] [{:#0width$x}]", "üü", "xyz", 255).unwrap();
        println!("{}", String::from_utf8(sink.0).unwrap());
    }
    println!("{:#20?}", (1, ["a", "b"]));
    println!("{:\n>#4?}", [1]);
}

fn main() {
    around_powers();
    each_pair();
    fill();
}
