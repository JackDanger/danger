// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every `char` is a Unicode scalar value, and making one in safe code leaves no goal.

#[derive(Clone, Copy, Drop)]
pub struct Key {
    pub letter: char,
    pub count: u8,
}

static MARKS: [char; 2] = ['\u{d7ff}', '\u{e000}'];
const LAST: Key = Key { letter: '\u{10ffff}', count: 0 };

#[total]
pub fn is_small(letter: char) -> bool
    ensures { result ≡ true }
{
    letter <= '\u{10ffff}'
}

#[total]
pub fn code(key: &Key) -> u32
    ensures { result ≢ 0xdc00 }
{
    key.letter as u32
}

#[total]
pub fn from_byte(byte: u8) -> char
    ensures { result ≡ byte }
{
    byte as char
}

pub fn next_mark(letter: char) -> Option<char> {
    match letter {
        'a' | 'e' => Some(MARKS[0]),
        '0'..='9' => Some(LAST.letter),
        ' ' => Some(b'_' as char),
        _ => None,
    }
}

pub fn replace(key: &mut Key, letters: &[char]) -> char {
    let old = key.letter;
    key.letter = match letters.get(0) {
        Some(first) => both(*first).1,
        None => '?',
    };
    old
}

fn both<T: Copy + Sync>(it: T) -> (T, T) {
    (it, it)
}

pub fn same(letter: char) -> char {
    letter as char
}
