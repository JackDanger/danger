// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn low_byte(value: u32) -> u8
    ensures { result ≡ value % 256 }
{
    u8::try_from(value % 256).unwrap()
}

fn fits(value: u64) -> bool
    ensures { result ≡ true ↔ value < 2 ^ 31 }
{
    i32::try_from(value).is_ok()
}

fn as_index(value: i64) -> usize
    requires { pos 0 ≤ℤ value × value <ℤ pos 1000 }
    ensures { pos result ≡ value }
{
    value.try_into().unwrap()
}

fn wide_len(items: &[u8]) -> u64
    ensures { result ≡ length items.now }
{
    u64::try_from(items.len()).unwrap()
}

fn narrow(value: i32) -> i8
    ensures { result ≡ value ⊎ result ≡ pos 0 }
{
    i8::try_from(value).unwrap_or(0)
}

fn widened(value: u8) -> i16
    ensures { result ≡ pos value }
{
    i16::try_from(value).unwrap()
}

fn header(bytes: &[u8]) -> [u8; 4]
    requires { 4 ≤ length bytes.now }
    ensures { result ≡ take 4 bytes.now }
{
    bytes.split_at(4).0.try_into().unwrap()
}

fn letter(offset: u32) -> char
    requires { offset < 26 }
    ensures { result ≡ 97 + offset }
{
    char::try_from(97 + offset).unwrap()
}

fn is_one_byte(character: char) -> bool
    ensures { result ≡ true ↔ character < 256 }
{
    u8::try_from(character).is_ok()
}
