// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Passing over whitespace, and over the words between it.
//!
//! A word is passed eight bytes at a time, as far as a byte that may start whitespace. Any other byte is plain.

use super::RefStr;
use crate::intrinsics::{leading_zeros, trailing_zeros};
use crate::slice::words::read_word;

const WORD: usize = 8;

const LOW_BITS: u64 = 0x7f7f_7f7f_7f7f_7f7f;

const HIGH_BITS: u64 = 0x8080_8080_8080_8080;

impl<'a> RefStr<'a> {
    #[inline]
    pub(super) fn after_spaces(self) -> &'a str
        ensures { specs.pattern.TrimsStart specs.char.is_whitespace self.now result.now }
    {
        let mut rest = self;
        loop {
            let (first, after) = rest.split_first_char();
            match first {
                Some(character) if character.is_whitespace() => rest = after,
                _ => return rest,
            }
        }
    }

    #[inline]
    pub(super) fn before_spaces(self) -> &'a str
        ensures { specs.pattern.TrimsEnd specs.char.is_whitespace self.now result.now }
    {
        let mut rest = self;
        loop {
            let (last, before) = rest.split_last_char();
            match last {
                Some(character) if character.is_whitespace() => rest = before,
                _ => return rest,
            }
        }
    }

    /// The first word, and the text after it.
    #[inline(always)]
    pub(super) fn split_first_word(self, only_ascii: bool) -> (Option<&'a str>, &'a str)
        ensures {
            specs.whitespace.YieldsFirstWord (specs.whitespace.is_space only_ascii) self.now result.0 result.1.now
        }
    {
        let text = if only_ascii {
            self.trim_ascii_start()
        } else {
            self.after_spaces()
        };
        let (len, rest) = (text.len(), text.after_word(only_ascii));
        if len == 0 {
            return (None, rest);
        }
        (
            Some(RefStr {
                bytes: text.bytes.split_at(len - rest.bytes.len()).0,
            }),
            rest,
        )
    }

    /// The last word, and the text before it.
    #[inline(always)]
    pub(super) fn split_last_word(self, only_ascii: bool) -> (Option<&'a str>, &'a str)
        ensures {
            specs.whitespace.YieldsLastWord (specs.whitespace.is_space only_ascii) self.now result.0 result.1.now
        }
    {
        let text = if only_ascii {
            self.trim_ascii_end()
        } else {
            self.before_spaces()
        };
        let rest = text.before_word(only_ascii);
        if text.len() == 0 {
            return (None, rest);
        }
        (
            Some(RefStr {
                bytes: text.bytes.split_at(rest.bytes.len()).1,
            }),
            rest,
        )
    }

    #[inline(always)]
    fn after_word(self, only_ascii: bool) -> &'a str
        ensures { specs.pattern.TrimsStart (specs.whitespace.is_in_word only_ascii) self.now result.now }
    {
        let mut rest = self;
        loop {
            rest = rest.after_plain(only_ascii);
            if rest.has_only_blank_first() {
                return rest;
            }
            let (first, after) = rest.split_first_char();
            match first {
                Some(character) if !is_space(character, only_ascii) => rest = after,
                _ => return rest,
            }
        }
    }

    #[inline(always)]
    fn before_word(self, only_ascii: bool) -> &'a str
        ensures { specs.pattern.TrimsEnd (specs.whitespace.is_in_word only_ascii) self.now result.now }
    {
        let mut rest = self;
        loop {
            rest = rest.before_plain(only_ascii);
            let (last, before) = rest.split_last_char();
            match last {
                Some(character) if !is_space(character, only_ascii) => rest = before,
                _ => return rest,
            }
        }
    }

    /// Whether it is empty or starts with a blank, which ends most words and needs no decoding.
    #[inline(always)]
    fn has_only_blank_first(self) -> bool
        ensures {
            result ≡ true → (c : ℕ) (rest : List ℕ) → specs.utf8.IsFirst self.now c rest → c ≡ 32
        }
    {
        self.is_empty() || self.bytes[0] == b' '
    }

    /// Without the characters at its start that begin with a plain byte.
    #[inline(always)]
    fn after_plain(self, only_ascii: bool) -> &'a str
        ensures strips { specs.whitespace.StripsWordStart only_ascii self.now result.now }
        ensures shorter { length result.now ≤ length self.now }
    {
        let bytes = self.bytes;
        RefStr {
            bytes: bytes.split_at(plain_start(bytes, only_ascii)).1,
        }
    }

    /// Without those at its end.
    #[inline(always)]
    fn before_plain(self, only_ascii: bool) -> &'a str
        ensures strips { specs.whitespace.StripsWordEnd only_ascii self.now result.now }
        ensures shorter { length result.now ≤ length self.now }
    {
        let bytes = self.bytes;
        let end = plain_end(bytes, only_ascii);
        if end == 0 {
            return "";
        }
        let after = RefStr {
            bytes: bytes.split_at(end - 1).1,
        }
        .split_first_char()
        .1;
        RefStr {
            bytes: bytes.split_at(bytes.len() - after.len()).0,
        }
    }
}

#[inline(always)]
fn is_space(character: char, only_ascii: bool) -> bool
    ensures { result ≡ specs.whitespace.is_space only_ascii character }
{
    if only_ascii {
        character.is_ascii_whitespace()
    } else {
        character.is_whitespace()
    }
}

#[inline(always)]
fn is_plain(byte: u8, only_ascii: bool) -> bool
    ensures { result ≡ specs.whitespace.is_plain only_ascii byte }
{
    let lead = byte & 0xdf;
    byte > 0x20 && (only_ascii || lead < 0xc1 || lead > 0xc3)
}

/// The position of the first byte that isn't plain, or else the end.
#[inline(always)]
fn plain_start(bytes: &[u8], only_ascii: bool) -> usize
    ensures inside { result ≤ length bytes.now }
    ensures plain { specs.whitespace.ArePlain only_ascii bytes.now 0 result }
    ensures stops { result < length bytes.now → specs.whitespace.IsStop only_ascii bytes.now result }
{
    let (len, mut index) = (bytes.len(), 0);
    while len - index >= WORD {
        let plain = plain_low(bytes, index + WORD, only_ascii);
        if plain < WORD {
            return index + plain;
        }
        index += WORD;
    }
    while index < len && is_plain(bytes[index], only_ascii) {
        index += 1;
    }
    index
}

/// The position after the last byte that isn't plain, or else 0.
#[inline(always)]
fn plain_end(bytes: &[u8], only_ascii: bool) -> usize
    ensures inside { result ≤ length bytes.now }
    ensures plain { specs.whitespace.ArePlain only_ascii bytes.now result (length bytes.now) }
    ensures stops { 0 < result → specs.whitespace.IsStop only_ascii bytes.now (result - 1) }
{
    let mut end = bytes.len();
    while end >= WORD {
        let plain = plain_high(bytes, end, only_ascii);
        if plain < WORD {
            return end - plain;
        }
        end -= WORD;
    }
    while end > 0 && is_plain(bytes[end - 1], only_ascii) {
        end -= 1;
    }
    end
}

/// How many of the eight bytes before `end` come before the first that isn't plain, or all eight.
#[inline(always)]
fn plain_low(bytes: &[u8], end: usize, only_ascii: bool) -> usize
    requires { (8 ≤ end) × (end ≤ length bytes.now) }
    ensures within { result ≤ 8 }
    ensures plain { specs.whitespace.ArePlain only_ascii bytes.now (end - 8) (end - 8 + result) }
    ensures stops { result < 8 → specs.whitespace.IsStop only_ascii bytes.now (end - 8 + result) }
{
    (trailing_zeros(flags(bytes, end, only_ascii)) / 8) as usize
}

/// How many of them come after the last.
#[inline(always)]
fn plain_high(bytes: &[u8], end: usize, only_ascii: bool) -> usize
    requires { (8 ≤ end) × (end ≤ length bytes.now) }
    ensures within { result ≤ 8 }
    ensures plain { specs.whitespace.ArePlain only_ascii bytes.now (end - result) end }
    ensures stops { result < 8 → specs.whitespace.IsStop only_ascii bytes.now (end - result - 1) }
{
    (leading_zeros(flags(bytes, end, only_ascii)) / 8) as usize
}

/// Each byte of the result is 0x80 where one of the eight before `end` isn't plain, and otherwise 0.
#[inline(always)]
fn flags(bytes: &[u8], end: usize, only_ascii: bool) -> u64
    requires { (8 ≤ end) × (end ≤ length bytes.now) }
    ensures { result ≡ specs.whitespace.stop_flags only_ascii bytes.now (end - 8) }
{
    // Adding to a byte's low bits sets its high bit from some value on, and carries into no other byte.
    let word = read_word(bytes, end);
    let above_space = (word & LOW_BITS) + 0x5f5f_5f5f_5f5f_5f5f | word;
    if only_ascii {
        return !above_space & HIGH_BITS;
    }

    let lead = word & 0xdfdf_dfdf_dfdf_dfdf ^ 0xc0c0_c0c0_c0c0_c0c0;
    let from_one = (lead & LOW_BITS) + LOW_BITS;
    let from_four = (lead & LOW_BITS) + 0x7c7c_7c7c_7c7c_7c7c | lead;
    (!above_space | from_one & !from_four) & HIGH_BITS
}
