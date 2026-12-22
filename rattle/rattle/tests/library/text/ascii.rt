// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn flags(all: [bool; 11]) -> String {
    all.iter().map(|it| if *it { '1' } else { '0' }).collect()
}

fn byte_classes(byte: u8) -> String {
    flags([
        byte.is_ascii(),
        byte.is_ascii_digit(),
        byte.is_ascii_lowercase(),
        byte.is_ascii_uppercase(),
        byte.is_ascii_alphabetic(),
        byte.is_ascii_alphanumeric(),
        byte.is_ascii_hexdigit(),
        byte.is_ascii_graphic(),
        byte.is_ascii_punctuation(),
        byte.is_ascii_control(),
        byte.is_ascii_whitespace(),
    ])
}

fn char_classes(it: char) -> String {
    flags([
        it.is_ascii(),
        it.is_ascii_digit(),
        it.is_ascii_lowercase(),
        it.is_ascii_uppercase(),
        it.is_ascii_alphabetic(),
        it.is_ascii_alphanumeric(),
        it.is_ascii_hexdigit(),
        it.is_ascii_graphic(),
        it.is_ascii_punctuation(),
        it.is_ascii_control(),
        it.is_ascii_whitespace(),
    ])
}

fn show(it: char) {
    let (lower, upper) = (
        it.to_ascii_lowercase() as u32,
        it.to_ascii_uppercase() as u32,
    );
    print!("{} {lower:x} {upper:x} {}", char_classes(it), it.is_alphanumeric());
    for radix in [2, 10, 11, 16, 36] {
        print!(" {:?}", it.to_digit(radix));
    }
    println!();
}

fn main() {
    for byte in 0..=255u8 {
        let (lower, upper) = (byte.to_ascii_lowercase(), byte.to_ascii_uppercase());
        let same = byte.eq_ignore_ascii_case(&(byte ^ 0x20));
        print!("{byte:x}: {} {lower:x} {upper:x} {same}, ", byte_classes(byte));
        show(byte as char);
    }

    // Their low bytes are those of ASCII's letters and digits.
    for it in [
        '\u{130}',
        '\u{141}',
        '\u{161}',
        '\u{661}',
        '\u{2160}',
        '\u{ff41}',
        '\u{10330}',
        '\u{10ff41}',
    ] {
        print!("{:x}: ", it as u32);
        show(it);
    }
}
