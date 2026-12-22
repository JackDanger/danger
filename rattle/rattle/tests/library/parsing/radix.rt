// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::Display;
use std::num::{IntErrorKind, ParseIntError};

fn show<T: Display>(result: Result<T, ParseIntError>) {
    match result {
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

fn each_type(text: &str, radix: u32) {
    print!("{text:?} in {radix}:");
    show(u8::from_str_radix(text, radix));
    show(i8::from_str_radix(text, radix));
    show(u16::from_str_radix(text, radix));
    show(i16::from_str_radix(text, radix));
    show(u32::from_str_radix(text, radix));
    show(i32::from_str_radix(text, radix));
    show(u64::from_str_radix(text, radix));
    show(i64::from_str_radix(text, radix));
    show(usize::from_str_radix(text, radix));
    show(isize::from_str_radix(text, radix));
    show(u128::from_str_radix(text, radix));
    show(i128::from_str_radix(text, radix));
    println!();
}

fn written(mut number: u128, radix: u32) -> String {
    let mut digits = vec![char::from_digit((number % radix as u128) as u32, radix).unwrap()];
    while number >= radix as u128 {
        number /= radix as u128;
        digits.push(char::from_digit((number % radix as u128) as u32, radix).unwrap());
    }
    digits.iter().rev().collect()
}

/// One letter for each of three ways in which a text may end.
fn outcome<T: PartialEq>(result: Result<T, ParseIntError>, expected: T) -> char {
    match result {
        Ok(value) if value == expected => '=',
        Ok(_) => '?',
        Err(error) if *error.kind() == IntErrorKind::InvalidDigit => 'b',
        Err(error) if *error.kind() == IntErrorKind::PosOverflow => 'h',
        Err(_) => 'l',
    }
}

fn main() {
    // What each byte below 128 is worth, alone and after a digit.
    for radix in [2, 9, 10, 11, 16, 35, 36] {
        print!("{radix}:");
        for byte in 0..128u8 {
            let text = (byte as char).to_string();
            let results = (
                u8::from_str_radix(&text, radix),
                u128::from_str_radix(&format!("1{text}"), radix),
            );
            if let (Ok(alone), Ok(after)) = results {
                print!(" {text}={alone},{after}");
            }
        }
        println!();
    }

    // Each type's ends and their neighbors in each radix, also after zeros and before a byte that is no digit.
    for radix in 2..=36 {
        print!("{radix}:");
        for bits in [7, 8, 15, 16, 31, 32, 58, 63, 64, 127] {
            print!(" ");
            let end = 1u128 << bits;
            for number in [end - 1, end, end + 1] {
                let digits = written(number, radix);
                for text in [
                    digits.to_uppercase(),
                    format!("+{}{digits}", "0".repeat(70)),
                    format!("{digits}_"),
                ] {
                    print!("{}", outcome(u8::from_str_radix(&text, radix), number as u8));
                    print!("{}", outcome(i16::from_str_radix(&text, radix), number as i16));
                    print!("{}", outcome(u32::from_str_radix(&text, radix), number as u32));
                    print!("{}", outcome(u64::from_str_radix(&text, radix), number as u64));
                    print!("{}", outcome(i64::from_str_radix(&text, radix), number as i64));
                    print!("{}", outcome(i128::from_str_radix(&text, radix), number as i128));
                }
                let text = format!("-{digits}");
                print!("{}", outcome(i8::from_str_radix(&text, radix), (number as i8).wrapping_neg()));
                print!("{}", outcome(i32::from_str_radix(&text, radix), (number as i32).wrapping_neg()));
                print!("{}", outcome(i64::from_str_radix(&text, radix), (number as i64).wrapping_neg()));
                print!("{}", outcome(i128::from_str_radix(&text, radix), (number as i128).wrapping_neg()));
            }
        }

        // The greatest number, and the ones that a digit more or a larger last digit write.
        let most = written(u128::MAX, radix);
        let top = char::from_digit(radix - 1, radix).unwrap();
        print!(" ");
        for text in [
            most.clone(),
            format!("{most}0"),
            format!("{}{top}", &most[..most.len() - 1]),
            format!("{most}0_"),
        ] {
            print!("{}", outcome(u128::from_str_radix(&text, radix), u128::MAX));
        }
        println!();
    }

    // Each length.
    for len in 0..42 {
        print!("{len}:");
        show("9".repeat(len).parse::<u128>());
        show(format!("-1{}", "0".repeat(len)).parse::<i128>());
        show(u64::from_str_radix(&"z".repeat(len), 36));
        show(u128::from_str_radix(&"Z".repeat(len), 36));
        println!();
    }

    // Signs in the wrong place, the bytes beside the digits and the letters, and other characters.
    for text in ["", "+", "-", "++1", "--1", "+-1", "1-", "-0"] {
        each_type(text, 36);
    }
    for text in ["/", ":", "@", "[", "`", "{", "1`", " 1", "é", "1é", "ａ"] {
        each_type(text, 36);
    }
    for text in [
        "ff",
        "-80",
        "100g",
        "0x10",
        "100000000",
        "-100000001",
        "ffffffffffffffff",
        "10000000000000000",
    ] {
        each_type(text, 16);
    }
    show("340282366920938463463374607431768211456".parse::<u128>());
    show("-170141183460469231731687303715884105729".parse::<i128>());
    show("170141183460469231731687303715884105728x".parse::<i128>());
    println!();

    // The radix is checked even if there are no digits.
    show(u8::from_str_radix("", std::hint::black_box(37)));
}
