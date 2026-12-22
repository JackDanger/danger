// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The arithmetic that types' recipes and tables share.

ghost { from Rattle.mir.specs.Items use integer_of };
ghost { from Rattle.recipes.specs.Numbers use AreWords, IsWord, IsWordAt, digits, low_part };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleTables.Metadata use IsWidth };
ghost { from native.List use get_or };
ghost { from std.List use map };

use mir::{Element, List};

pub fn unpack<'a, T: Element<'a> + Drop>(list: List<'a, T>) -> Vec<T>
    ensures { result ≡ list }
{
    let mut all = Vec::new();
    for item in list {
        all.push(item);
    }
    all
}

/// Each in two's complement.
pub fn words_of(discriminants: List<'_, i64>) -> Vec<u64>
    ensures { AreWords (map integer_of discriminants) result }
{
    let numbers = unpack(discriminants);

    let mut words = Vec::new();
    for index in 0..numbers.len() {
        words.push(word_for(&numbers, index));
    }
    words
}

fn word_for(numbers: &Vec<i64>, index: usize) -> u64
    requires { index < length numbers.now }
    ensures { IsWordAt numbers.now index result }
{
    word_of(numbers[index])
}

fn word_of(n: i64) -> u64
    ensures { IsWord (integer_of n) result }
{
    let magnitude = n.unsigned_abs();
    if n < 0 {
        u64::MAX - (magnitude - 1)
    } else {
        magnitude
    }
}

/// A variant that isn't listed has its index as its discriminant.
pub fn word_at(words: &Vec<u64>, variant: usize) -> u64
    ensures { result ≡ get_or words.now variant variant }
{
    if variant < words.len() {
        words[variant]
    } else {
        variant as u64
    }
}

/// Whether a tag or a niche can have this many bytes.
pub fn is_width(size: u64) -> bool
    ensures { result ≡ true → IsWidth size }
{
    size == 0 || size == 1 || size == 2 || size == 4 || size == 8
}

pub fn low_bytes(n: u64, size: u64) -> u64
    requires { IsWidth size }
    ensures { result ≡ low_part n size }
{
    if size == 0 {
        0
    } else if size == 1 {
        n % 0x100
    } else if size == 2 {
        n % 0x1_0000
    } else if size == 4 {
        n % 0x1_0000_0000
    } else {
        n
    }
}

/// `None` unless it is a power of two, and an alignment can be that large.
pub fn log2(n: u64) -> Option<u64>
    ensures { IfSome result λ it. (2 ^ it ≡ n) × it < 63 × n ≤ 2 ^ 62 }
{
    if n > 0x4000_0000_0000_0000 {
        return None;
    }

    let mut power: u64 = 1;
    for exponent in 0..63u64 {
        if power >= n {
            return if power == n { Some(exponent) } else { None };
        }
        power *= 2;
    }
    None
}

/// Four units of 16 bits, from the lowest.
pub fn push_number(units: &mut Vec<u64>, n: u64)
    ensures { units.new ≡ units.old ++ digits n }
{
    let mut more = digits_of(n);
    units.append(&mut more);
}

fn digits_of(n: u64) -> Vec<u64>
    ensures { result ≡ digits n }
{
    vec![
        n % 0x1_0000,
        n / 0x1_0000 % 0x1_0000,
        n / 0x1_0000_0000 % 0x1_0000,
        n / 0x1_0000_0000_0000,
    ]
}
