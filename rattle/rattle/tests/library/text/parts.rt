// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::Debug;

/// Takes from the front or the back, as the bits of `order` say.
fn mixed<T: Debug, I: DoubleEndedIterator<Item = T>>(mut items: I, order: u32) -> String {
    let mut shown = String::new();
    for turn in 0..12 {
        let item = if order >> turn & 1 == 0 {
            items.next()
        } else {
            items.next_back()
        };
        shown += &format!("{item:?} ");
    }
    shown
}

fn checksum(sum: &mut u64, text: &str) {
    for byte in text.bytes() {
        *sum = sum.wrapping_mul(0x100_0000_01b3) ^ byte as u64;
    }
}

fn lines() {
    let texts = [
        "",
        "\n",
        "\r",
        "\r\n",
        "a",
        "a\r",
        "a\n",
        "a\r\n\n",
        "a\r\r\n",
        "\n\r",
        "é\n\r\nü\rx",
        "\n\n\na",
    ];
    for text in texts {
        println!("{:?} {:?}", text.lines().collect::<Vec<_>>(), text.lines().rev().collect::<Vec<_>>());
    }

    // Endings at each distance from each other, around the sizes of words and blocks.
    let mut sum = 0;
    for first in 0..70 {
        for second in [0, 1, 7, 8, 9, 31, 32, 33, 64] {
            let text =
                format!("{}\r\n{}\n{}", "é".repeat(first / 2), "x".repeat(second), "y".repeat(first % 11));
            for order in [0, !0, 0b01, 0b10, 0b110] {
                checksum(&mut sum, &mixed(text.lines(), order));
            }
        }
    }
    println!("{sum:016x}");
}

fn by_text(text: &str, pattern: &str) {
    println!("{:?}", text.split(pattern).collect::<Vec<_>>());
    println!("{:?}", text.rsplit(pattern).collect::<Vec<_>>());
    println!("{:?}", text.split_terminator(pattern).collect::<Vec<_>>());
    println!("{:?}", text.rsplit_terminator(pattern).collect::<Vec<_>>());
    println!("{:?}", text.split_inclusive(pattern).collect::<Vec<_>>());
    println!("{:?}", text.match_indices(pattern).collect::<Vec<_>>());
    println!("{:?}", text.rmatch_indices(pattern).collect::<Vec<_>>());
    for count in 0..4 {
        let (front, back) = (text.splitn(count, pattern), text.rsplitn(count, pattern));
        println!("{:?} {:?}", front.collect::<Vec<_>>(), back.collect::<Vec<_>>());
    }
}

fn by_char(text: &str, pattern: char) {
    let mut sum = 0;
    for order in 0..64 {
        checksum(&mut sum, &mixed(text.split(pattern), order));
        checksum(&mut sum, &mixed(text.rsplit(pattern), order));
        checksum(&mut sum, &mixed(text.split_terminator(pattern), order));
        checksum(&mut sum, &mixed(text.split_inclusive(pattern), order));
        checksum(&mut sum, &mixed(text.matches(pattern), order));
        checksum(&mut sum, &mixed(text.match_indices(pattern), order));
    }
    println!("{text:?} {sum:016x}");
}

fn main() {
    lines();
    for (text, pattern) in [
        ("", ""),
        ("", "x"),
        ("aé", ""),
        ("aaa", "aa"),
        ("é,ü,", ","),
        (",,", ","),
    ] {
        by_text(text, pattern);
    }
    for text in [
        "",
        ",",
        "é",
        ",,",
        "a,b",
        "a,é,",
        ",é,,üé",
        "a longer text, which has words, and é,é,",
    ] {
        by_char(text, ',');
        by_char(text, 'é');
    }
}
