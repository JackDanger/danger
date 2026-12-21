// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 83

const WORDS: &[&str] = &["a\n", "\u{e9}é\x41", "b\
    c"];

fn kind(text: &str) -> u8 {
    match text { "bc" => 1, "" => 2, _ => 3 }
}

fn class(it: char) -> u8 {
    match it { 'a'..='z' => 1, '\'' | '€' => 2, _ => 4 }
}

fn main() -> u8 {
    let bytes = b"\xff\"";
    let letters = class('q') + class('\u{20ac}') + class(65 as char) + ('é' as u32 - 200) as u8;
    WORDS[1].len() as u8 + kind(WORDS[2]) + kind(WORDS[0]) + bytes[1] + letters
}
