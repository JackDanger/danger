// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::Display;
use std::num::{IntErrorKind, ParseIntError};
use std::str::FromStr;

fn show<T: FromStr<Err = ParseIntError> + Display>(text: &str) {
    match text.parse::<T>() {
        Ok(value) => print!(" {value}"),
        Err(error) => match error.kind() {
            IntErrorKind::Empty => print!(" empty"),
            IntErrorKind::InvalidDigit => print!(" bad"),
            IntErrorKind::PosOverflow => print!(" high"),
            IntErrorKind::NegOverflow => print!(" low"),
            _ => print!(" other"),
        },
    }
}

fn each_type(text: &str) {
    print!("{text:?}:");
    show::<u8>(text);
    show::<i8>(text);
    show::<u16>(text);
    show::<i16>(text);
    show::<u32>(text);
    show::<i32>(text);
    show::<u64>(text);
    show::<i64>(text);
    show::<usize>(text);
    show::<isize>(text);
    println!();
}

fn main() {
    // Each type's ends and their neighbors, alone and before a byte that is no digit.
    for bits in [7, 8, 15, 16, 31, 32, 63, 64] {
        let end = 1u128 << bits;
        for number in [end - 1, end, end + 1] {
            for sign in ["", "+", "-"] {
                each_type(&format!("{sign}{number}"));
            }
            each_type(&format!("{number}x"));
            each_type(&format!("000000000000000000000{number}"));
        }
    }

    // Numbers that would wrap around 64 bits to a small one.
    for text in ["18446744073709551620", "36893488147419103232", "184467440737095516160", "99999999999999999999"] {
        each_type(text);
        each_type(&format!("-{text}"));
        each_type(&format!("{text}x"));
    }

    // Each length.
    for len in 0..24 {
        each_type(&"9".repeat(len));
        each_type(&format!("1{}", "0".repeat(len)));
    }

    // The bytes beside the digits, and signs in the wrong place.
    for text in ["/", ":", "1/", "1:", "99a", "256a", "000256a", "a256", " 1", "1 ", "1_0", "é", "1é", "٣"] {
        each_type(text);
    }
    for text in ["+", "-", "++1", "--1", "+-1", "-+1", "1+", "1-", "+0", "-0", "-00"] {
        each_type(text);
    }
}
