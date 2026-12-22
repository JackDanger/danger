// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Searching and trimming. A search for a text is `two_way`'s, one for a character is `last_byte`'s, and any other
//! tries each position in turn.

use super::{RefStr, last_byte};
use super::pattern::{OneChar, Pattern};
use crate::char::encode;
use crate::slice::words::first_place;
use crate::third_party::memchr::two_way;

/// A text, split around a match.
#[derive(Copy)]
pub(super) struct Match<'a> {
    pub(super) before: &'a str,
    pub(super) text: &'a str,
    pub(super) after: &'a str,
    ghost are_text: { (specs.str.is_utf8 text.now ≡ true) × (specs.str.is_utf8 after.now ≡ true) },
}

impl<'a> RefStr<'a> {
    pub fn starts_with<P: Pattern>(self, mut pattern: P) -> bool
        ensures { elim result [ true ↦ (len : ℕ) × P-Pattern.prefix_gives pattern self.now (Some len) | false ↦ P-Pattern.prefix_gives pattern self.now None ] }
    {
        pattern.prefix_len(self).is_some()
    }

    pub fn ends_with<P: Pattern>(self, mut pattern: P) -> bool
        ensures { elim result [ true ↦ (len : ℕ) × P-Pattern.suffix_gives pattern self.now (Some len) | false ↦ P-Pattern.suffix_gives pattern self.now None ] }
    {
        pattern.suffix_len(self).is_some()
    }

    pub fn strip_prefix<P: Pattern>(self, mut pattern: P) -> Option<&'a str>
        ensures {
            elim result [
              | Some rest ↦ (len : ℕ) × P-Pattern.prefix_gives pattern self.now (Some len) × (rest.now ≡ drop len self.now)
              | None ↦ P-Pattern.prefix_gives pattern self.now None
            ]
        }
    {
        Some(self.cut(pattern.prefix_len(self)?).1)
    }

    pub fn strip_suffix<P: Pattern>(self, mut pattern: P) -> Option<&'a str>
        ensures {
            elim result [
              | Some rest ↦ (len : ℕ) × P-Pattern.suffix_gives pattern self.now (Some len) × (rest.now ≡ specs.pattern.drop_last len self.now)
              | None ↦ P-Pattern.suffix_gives pattern self.now None
            ]
        }
    {
        Some(self.cut_back(pattern.suffix_len(self)?).0)
    }

    pub fn contains<P: Pattern>(self, mut pattern: P) -> bool
        ensures {
            elim result [
              | true ↦ (before : List ℕ) × (match : List ℕ) × (after : List ℕ)
                  × specs.pattern.IsFirstMatch (P-Pattern.prefix_gives pattern) self.now 0 before match after
              | false ↦ specs.pattern.NoneStarts (P-Pattern.prefix_gives pattern) self.now 0 (length self.now + 1)
            ]
        }
    {
        self.first_match(&mut pattern, 0).is_some()
    }

    pub fn find<P: Pattern>(self, mut pattern: P) -> Option<usize>
        ensures value {
            elim result [
              | Some position ↦ (before : List ℕ) × (match : List ℕ) × (after : List ℕ)
                  × specs.pattern.IsFirstMatch (P-Pattern.prefix_gives pattern) self.now 0 before match after
                  × (position ≡ length before)
              | None ↦ specs.pattern.NoneStarts (P-Pattern.prefix_gives pattern) self.now 0 (length self.now + 1)
            ]
        }
        ensures boundaries {
            elim result [
              | Some position ↦ specs.str.IsBoundary self.now position
                  × (len : ℕ)
                  × P-Pattern.prefix_gives pattern (drop position self.now) (Some len)
                  × specs.str.IsBoundary self.now (position + len)
              | None ↦ ⊤
            ]
        }
    {
        Some(self.first_match(&mut pattern, 0)?.before.len())
    }

    pub fn rfind<P: Pattern>(self, mut pattern: P) -> Option<usize>
        ensures value {
            elim result [
              | Some position ↦ (before : List ℕ) × (match : List ℕ) × (after : List ℕ)
                  × specs.pattern.IsLastMatch (P-Pattern.suffix_gives pattern) self.now before match after
                  × (position ≡ length before)
              | None ↦ specs.pattern.NoneEnds (P-Pattern.suffix_gives pattern) self.now 0
            ]
        }
        ensures boundaries {
            elim result [
              | Some position ↦ specs.str.IsBoundary self.now position
                  × (len : ℕ)
                  × P-Pattern.suffix_gives pattern (take (position + len) self.now) (Some len)
                  × specs.str.IsBoundary self.now (position + len)
              | None ↦ ⊤
            ]
        }
    {
        Some(self.last_match(&mut pattern)?.before.len())
    }

    pub fn split_once<P: Pattern>(self, mut pattern: P) -> Option<(&'a str, &'a str)>
        ensures {
            elim result [
              | Some parts ↦ (match : List ℕ) × specs.pattern.IsFirstMatch (P-Pattern.prefix_gives pattern) self.now 0 parts.0.now match parts.1.now
              | None ↦ specs.pattern.NoneStarts (P-Pattern.prefix_gives pattern) self.now 0 (length self.now + 1)
            ]
        }
        ensures is_utf8 { specs.str.is_utf8 self.now ≡ true }
    {
        let found = self.first_match(&mut pattern, 0)?;
        Some((found.before, found.after))
    }

    pub fn rsplit_once<P: Pattern>(self, mut pattern: P) -> Option<(&'a str, &'a str)>
        ensures {
            elim result [
              | Some parts ↦ (match : List ℕ) × specs.pattern.IsLastMatch (P-Pattern.suffix_gives pattern) self.now parts.0.now match parts.1.now
              | None ↦ specs.pattern.NoneEnds (P-Pattern.suffix_gives pattern) self.now 0
            ]
        }
        ensures is_utf8 { specs.str.is_utf8 self.now ≡ true }
    {
        let found = self.last_match(&mut pattern)?;
        Some((found.before, found.after))
    }

    #[inline]
    pub fn trim(self) -> &'a str
        ensures { specs.pattern.Trims specs.char.is_whitespace self.now result.now }
    {
        self.trim_start().trim_end()
    }

    #[inline]
    pub fn trim_start(self) -> &'a str
        ensures { specs.pattern.TrimsStart specs.char.is_whitespace self.now result.now }
    {
        self.after_spaces()
    }

    #[inline]
    pub fn trim_end(self) -> &'a str
        ensures { specs.pattern.TrimsEnd specs.char.is_whitespace self.now result.now }
    {
        self.before_spaces()
    }

    pub fn trim_matches<P: Pattern<Match = OneChar>>(self, mut pattern: P) -> &'a str
        ensures {
            (middle : List ℕ)
            × specs.pattern.StripsAll (P-Pattern.prefix_gives pattern) drop self.now middle
            × specs.pattern.StripsAll (P-Pattern.suffix_gives pattern) specs.pattern.drop_last middle result.now
        }
    {
        self.without_prefixes(&mut pattern).without_suffixes(&mut pattern)
    }

    pub fn trim_start_matches<P: Pattern>(self, mut pattern: P) -> &'a str
        ensures { specs.pattern.StripsAll (P-Pattern.prefix_gives pattern) drop self.now result.now }
    {
        self.without_prefixes(&mut pattern)
    }

    pub fn trim_end_matches<P: Pattern>(self, mut pattern: P) -> &'a str
        ensures { specs.pattern.StripsAll (P-Pattern.suffix_gives pattern) specs.pattern.drop_last self.now result.now }
    {
        self.without_suffixes(&mut pattern)
    }

    /// The first match that has at least `skipped` bytes before it.
    pub(super) fn first_match<P: Pattern>(self, pattern: &mut P, mut skipped: usize) -> Option<Match<'a>>
        ensures finds {
            elim result [
              | Some it ↦ specs.pattern.IsFirstMatch (P-Pattern.prefix_gives pattern.old) self.now skipped it.before.now it.text.now it.after.now
              | None ↦ specs.pattern.NoneStarts (P-Pattern.prefix_gives pattern.old) self.now skipped (length self.now + 1)
            ]
        }
        ensures later { (it : _) → result ≡ Some it → skipped ≤ length it.before.now }
        ensures keeps {
            specs.pattern.Implies (P-Pattern.prefix_gives pattern.new) (P-Pattern.prefix_gives pattern.old)
            × specs.pattern.Implies (P-Pattern.suffix_gives pattern.new) (P-Pattern.suffix_gives pattern.old)
        }
        ensures is_utf8 { specs.str.is_utf8 self.now ≡ true }
    {
        let needle = P::as_text(pattern);
        if needle.len() > 0 {
            return self.first_occurrence(needle, skipped);
        }
        if let Some(character) = P::as_char(pattern) {
            return self.first_of_char(character, skipped);
        }

        loop {
            if self.is_char_boundary(skipped) {
                let (before, rest) = self.cut_at(skipped);
                if let Some(len) = pattern.prefix_len(rest) {
                    let (text, after) = rest.cut(len);
                    return Some(Match { before, text, after });
                }
            }
            if skipped >= self.len() {
                return None;
            }
            skipped += 1;
        }
    }

    pub(super) fn last_match<P: Pattern>(self, pattern: &mut P) -> Option<Match<'a>>
        ensures finds {
            elim result [
              | Some it ↦ specs.pattern.IsLastMatch (P-Pattern.suffix_gives pattern.old) self.now it.before.now it.text.now it.after.now
              | None ↦ specs.pattern.NoneEnds (P-Pattern.suffix_gives pattern.old) self.now 0
            ]
        }
        ensures keeps {
            specs.pattern.Implies (P-Pattern.prefix_gives pattern.new) (P-Pattern.prefix_gives pattern.old)
            × specs.pattern.Implies (P-Pattern.suffix_gives pattern.new) (P-Pattern.suffix_gives pattern.old)
        }
        ensures is_utf8 { specs.str.is_utf8 self.now ≡ true }
    {
        let needle = P::as_text(pattern);
        if needle.len() > 0 {
            return self.last_occurrence(needle);
        }
        if let Some(character) = P::as_char(pattern) {
            return self.last_of_char(character);
        }

        let mut end = self.len();
        loop {
            if self.is_char_boundary(end) {
                let (rest, after) = self.cut_at(end);
                if let Some(len) = pattern.suffix_len(rest) {
                    let (before, text) = rest.cut_back(len);
                    return Some(Match { before, text, after });
                }
            }
            if end == 0 {
                return None;
            }
            end -= 1;
        }
    }

    fn first_occurrence(self, needle: &str, skipped: usize) -> Option<Match<'a>>
        requires { 0 < length needle.now }
        ensures finds {
            let starts = specs.pattern.StartsWith needle.now in
            elim result [
              | Some it ↦ specs.pattern.IsFirstMatch starts self.now skipped it.before.now it.text.now it.after.now
              | None ↦ specs.pattern.NoneStarts starts self.now skipped (length self.now + 1)
            ]
        }
        ensures later { (it : _) → result ≡ Some it → skipped ≤ length it.before.now }
        ensures is_utf8 { specs.str.is_utf8 self.now ≡ true }
    {
        let (text, wanted) = (self.bytes, needle.bytes);
        if skipped > text.len() {
            return None;
        }
        let Some(position) = two_way::find(text, wanted, skipped, false) else {
            return None;
        };
        Some(split(text, position, wanted.len()))
    }

    fn last_occurrence(self, needle: &str) -> Option<Match<'a>>
        requires { 0 < length needle.now }
        ensures {
            let ends = specs.pattern.EndsWith needle.now in
            elim result [
              | Some it ↦ specs.pattern.IsLastMatch ends self.now it.before.now it.text.now it.after.now
              | None ↦ specs.pattern.NoneEnds ends self.now 0
            ]
        }
        ensures is_utf8 { specs.str.is_utf8 self.now ≡ true }
    {
        let (text, wanted) = (self.bytes, needle.bytes);
        let Some(after) = two_way::find(text, wanted, 0, true) else {
            return None;
        };
        let len = wanted.len();
        let position = text.len() - len - after;
        Some(split(text, position, len))
    }

    #[inline]
    fn first_of_char(self, character: char, skipped: usize) -> Option<Match<'a>>
        ensures finds {
            let starts = specs.pattern.StartsWith (specs.utf8.encode character) in
            elim result [
              | Some it ↦ specs.pattern.IsFirstMatch starts self.now skipped it.before.now it.text.now it.after.now
              | None ↦ specs.pattern.NoneStarts starts self.now skipped (length self.now + 1)
            ]
        }
        ensures later { (it : _) → result ≡ Some it → skipped ≤ length it.before.now }
        ensures is_utf8 { specs.str.is_utf8 self.now ≡ true }
    {
        if character.is_ascii() {
            return self.first_of_ascii(character as u8, skipped);
        }
        let (text, bytes, len) = (self.bytes, encode(character as u32), character.len_utf8());
        let wanted = bytes.as_slice().split_at(len).0;
        if skipped > text.len() {
            return None;
        }
        let position = last_byte::find(text, wanted, skipped)?;
        Some(split(text, position, len))
    }

    #[inline]
    fn first_of_ascii(self, byte: u8, skipped: usize) -> Option<Match<'a>>
        requires { byte < 0x80 }
        ensures finds {
            let starts = specs.pattern.StartsWith [ byte ] in
            elim result [
              | Some it ↦ specs.pattern.IsFirstMatch starts self.now skipped it.before.now it.text.now it.after.now
              | None ↦ specs.pattern.NoneStarts starts self.now skipped (length self.now + 1)
            ]
        }
        ensures later { (it : _) → result ≡ Some it → skipped ≤ length it.before.now }
        ensures is_utf8 { specs.str.is_utf8 self.now ≡ true }
    {
        let text = self.bytes;
        if skipped > text.len() {
            return None;
        }
        let position = first_place(byte, text, skipped)?;
        Some(split(text, position, 1))
    }

    fn last_of_char(self, character: char) -> Option<Match<'a>>
        ensures {
            let ends = specs.pattern.EndsWith (specs.utf8.encode character) in
            elim result [
              | Some it ↦ specs.pattern.IsLastMatch ends self.now it.before.now it.text.now it.after.now
              | None ↦ specs.pattern.NoneEnds ends self.now 0
            ]
        }
        ensures is_utf8 { specs.str.is_utf8 self.now ≡ true }
    {
        let (text, bytes, len) = (self.bytes, encode(character as u32), character.len_utf8());
        let wanted = bytes.as_slice().split_at(len).0;
        let after = last_byte::find_back(text, wanted, 0)?;
        let position = text.len() - len - after;
        Some(split(text, position, len))
    }

    fn without_prefixes<P: Pattern>(self, pattern: &mut P) -> &'a str
        ensures strips { specs.pattern.StripsAll (P-Pattern.prefix_gives pattern.old) drop self.now result.now }
        ensures keeps { specs.pattern.Implies (P-Pattern.suffix_gives pattern.new) (P-Pattern.suffix_gives pattern.old) }
    {
        let mut text = self;
        while let Some(len) = pattern.prefix_len(text) {
            let rest = text.cut(len).1;
            if rest.len() >= text.len() {
                break;
            }
            text = rest;
        }
        text
    }

    fn without_suffixes<P: Pattern>(self, pattern: &mut P) -> &'a str
        ensures { specs.pattern.StripsAll (P-Pattern.suffix_gives pattern.old) specs.pattern.drop_last self.now result.now }
    {
        let mut text = self;
        while let Some(len) = pattern.suffix_len(text) {
            let rest = text.cut_back(len).0;
            if rest.len() >= text.len() {
                break;
            }
            text = rest;
        }
        text
    }
}

#[inline]
fn split(text: &[u8], position: usize, len: usize) -> Match<'_>
    requires { specs.two_way.Splits text.now position len }
    ensures before { result.before.now ≡ take position text.now }
    ensures inside { result.text.now ≡ take len (drop position text.now) }
    ensures after { result.after.now ≡ drop len (drop position text.now) }
{
    let (before, rest) = text.split_at(position);
    let (inside, after) = rest.split_at(len);
    Match { before: RefStr { bytes: before }, text: RefStr { bytes: inside }, after: RefStr { bytes: after } }
}
