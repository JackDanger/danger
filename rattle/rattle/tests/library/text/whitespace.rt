// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn mix(sum: u64, text: &str) -> u64 {
    let first = text.bytes().next().unwrap_or(0);
    sum.wrapping_mul(1_000_003)
        .wrapping_add(text.len() as u64 * 256 + first as u64)
}

/// Folds what each method gives into one number.
fn each_way(mut sum: u64, text: &str) -> u64 {
    for part in [text.trim(), text.trim_start(), text.trim_end()] {
        sum = mix(sum, part);
    }
    sum = text.split_whitespace().fold(sum, mix);
    sum = text.split_whitespace().rev().fold(sum, mix);
    sum = text.split_ascii_whitespace().fold(sum, mix);
    sum = text.split_ascii_whitespace().rev().fold(sum, mix);

    let mut words = text.split_whitespace();
    while let Some(first) = words.next() {
        sum = mix(mix(sum, first), words.next_back().unwrap_or("none"));
    }
    sum
}

fn main() {
    for text in [
        "",
        " ",
        "a",
        " a\tb\u{b}c\u{1f}d ",
        "\u{3000}é\u{a0}\u{2003}ぁ\u{85}",
    ] {
        let words: Vec<&str> = text.split_whitespace().collect();
        let ascii: Vec<&str> = text.split_ascii_whitespace().rev().collect();
        println!("{words:?} {ascii:?} {:?}", text.trim());
    }

    // Every character up to the last whitespace and past it, alone and between letters.
    let mut sum = 0;
    for c in '\0'..'\u{3100}' {
        sum = each_way(sum, c.to_string().as_str());
        sum = each_way(sum, format!("letters{c}and more{c}").as_str());
    }
    println!("every character {sum}");

    // A gap at each position of each kind of word.
    for letter in ["a", "é", "Ж", "ぁ", "漢", "😀", "\u{1}", "\u{2010}"] {
        for gap in [
            " ",
            "\n\n",
            "\u{b}",
            "\u{a0}",
            "\u{1680}",
            "\u{2029}",
            "\u{3000} ",
        ] {
            for before in 0..20 {
                for after in 0..20 {
                    let text = letter.repeat(before) + gap + letter.repeat(after).as_str();
                    sum = each_way(each_way(sum, text.as_str()), (text + gap).as_str());
                }
            }
        }
        println!("{letter:?} {sum}");
    }

    for len in 0..71 {
        sum = each_way(sum, " ".repeat(len).as_str());
        sum = each_way(sum, "x".repeat(len).as_str());
    }
    println!("runs {sum}");
}
