// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what the iterators over text promise.
#![total]

pub fn newline() -> (usize, Option<char>, Option<char>, Option<char>)
    ensures { result ≡ (2, Some 0x5c, Some 0x6e, None) }
{
    let mut escape = '\n'.escape_default();
    (escape.len(), escape.next(), escape.next(), escape.next())
}

pub fn escape_len(byte: u8) -> usize
    ensures { 0x80 ≤ byte → result ≡ 4 }
{
    byte.escape_ascii().len()
}

pub fn units_of(character: char, buffer: &mut [u16]) -> usize
    requires { 2 ≤ length buffer.old }
    ensures { 0x1_0000 ≤ character → result ≡ 2 }
{
    character.encode_utf16(buffer).len()
}

pub fn is_empty(text: &str) -> bool
    ensures { length text.now ≡ 0 → result ≡ true }
{
    text.encode_utf16().next().is_none()
}
