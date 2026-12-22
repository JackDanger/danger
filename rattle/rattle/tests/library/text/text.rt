// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn search(text: &str, pattern: &str) {
    println!("{:?} {:?}", text.find(pattern), text.rfind(pattern));
    println!("{:?} {:?}", text.split_once(pattern), text.rsplit_once(pattern));
    println!("{:?} {:?}", text.trim_start_matches(pattern), text.replace(pattern, "|"));
}

fn split(text: &str) {
    let lines: Vec<&str> = text.lines().collect();
    let words: Vec<&str> = text.split_whitespace().rev().collect();
    println!("{lines:?} {} {:?}", words.join("+"), text.trim_matches(|c: char| !c.is_alphabetic()));
}

fn parse(text: &str) {
    println!("{:?} {:?}", text.parse::<u8>(), text.parse::<i64>());
}

fn decode(bytes: &[u8]) {
    println!("{:?}", std::str::from_utf8(bytes));
}

fn edit(text: &str) {
    let mut owned: String = text.chars().rev().collect();
    owned.insert(0, '>');
    println!("{:?} {}", owned.pop(), owned.remove(1));
    println!("{}", owned + &text.to_lowercase() + &text.to_uppercase());
}

fn main() {
    search("aaaéa", "aa");
    search("aé", "");
    search("", "a");

    split(" one\r\n\ntwo\u{3000}é!\r");

    parse("");
    parse("-0");
    parse("+255");
    parse("256x");
    parse("-9223372036854775808");
    parse("-9223372036854775809");

    decode(b"\xf0\x9f\xa6\x80");
    decode(b"a\xed\xa0\x80");
    decode(b"a\xe2\x82");

    edit("ΟΔΟΣ Σ ßİ");

    // The last of these is inside a character.
    println!("{:?} {:?} {}", "aé".get(1..=2), "aé".get(2..), &"aé"[..1]);
    println!("{}", &"aé"[..2]);
}
