// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods of `&str` and of slices that give a `String`. They are in traits, since `core` has those types.

use super::String;
use crate::vec::Vec;
use crate::lang::rust::borrow::BorrowStr;
use crate::slice::ToAsciiCase;
use core::char::{CaseMapping, is_final_sigma};
use core::str::pattern::Pattern;

pub trait StrExt {
    ghost bytes: { Self → List ℕ };

    fn to_owned(self) -> String
        ensures { result ≡ bytes self };

    fn clone_into(self, target: &mut String)
        ensures { target.new ≡ bytes self };

    fn repeat(self, count: usize) -> String
        ensures { result ≡ specs.str.repeated count (bytes self) };

    fn to_ascii_lowercase(self) -> String
        ensures { result ≡ specs.str.in_lowercase (bytes self) };

    fn to_ascii_uppercase(self) -> String
        ensures { result ≡ specs.str.in_uppercase (bytes self) };

    fn to_lowercase(self) -> String
        ensures { specs.str.IsAscii (bytes self) → result ≡ specs.str.in_lowercase (bytes self) };

    fn to_uppercase(self) -> String
        ensures { specs.str.IsAscii (bytes self) → result ≡ specs.str.in_uppercase (bytes self) };

    final fn replace<P: Pattern>(self, from: P, to: &str) -> String
    where
        Self: BorrowStr + Drop,
        ensures {
            let searches = specs.split.Onward (specs.split.FindsFirst P-Pattern.prefix_gives P-Pattern.suffix_gives) in
            (text : List ℕ) × Self-BorrowStr.has_text self text
            × specs.text.JoinsYielded (specs.split.YieldsPart searches) (Some (specs.split.searching text from)) to result
        }
    {
        join_parts(BorrowStr::borrow(&self).split(from), to)
    }

    /// Replaces only the first `count` matches.
    final fn replacen<P: Pattern>(self, from: P, to: &str, count: usize) -> String
    where
        Self: BorrowStr + Drop,
        ensures {
            let searches = specs.split.Onward (specs.split.FindsFirst P-Pattern.prefix_gives P-Pattern.suffix_gives) in
            (text : List ℕ) × Self-BorrowStr.has_text self text
            × (limit : ℕ) × specs.text.IsOneMore count limit
            × specs.text.JoinsYielded (specs.split.YieldsLimited searches)
                (record { parts = Some (specs.split.searching text from); count = limit }) to result
        }
    {
        join_parts(
            BorrowStr::borrow(&self).splitn(count.saturating_add(1), from),
            to,
        )
    }
}

#[partial]
#[never_panics]
fn join_parts<'a, I: Iterator<Item = &'a str> + Drop>(parts: I, separator: &str) -> String
    ensures { specs.text.JoinsYielded I-Iterator.next_gives parts separator result }
    total_if {
        specs.running.RunsOut I-Iterator.remaining (I-Iterator.next-total_if this-call) parts
        × ((x : _) → I-Drop.drop-total_if this-call x)
    }
{
    let (mut joined, mut before) = (String::new(), "");
    for part in parts {
        joined.push_str(before);
        joined.push_str(part);
        before = separator;
    }
    joined
}

impl StrExt for &str {
    ghost bytes = { λ text. text.now };

    fn to_owned(self) -> String {
        String::from(self)
    }

    fn clone_into(self, target: &mut String) {
        target.clear();
        target.push_str(self);
    }

    fn repeat(self, count: usize) -> String {
        let mut bytes = Vec::with_capacity(self.len().saturating_mul(count));
        Vec::extend_repeating(&mut bytes, self.as_bytes(), count);
        String::from_valid(bytes)
    }

    fn to_ascii_lowercase(self) -> String {
        in_ascii_lowercase(self)
    }

    fn to_ascii_uppercase(self) -> String {
        in_ascii_uppercase(self)
    }

    fn to_lowercase(self) -> String {
        if self.is_ascii() {
            return in_ascii_lowercase(self);
        }

        let (mut lower, mut rest) = (String::with_capacity(self.len()), self.chars());
        while let Some(character) = rest.next() {
            if character.is_ascii() {
                lower.push(character.to_ascii_lowercase());
            } else if character == 'Σ' && is_final_sigma(&lower, rest.as_str()) {
                lower.push('ς');
            } else {
                push_all(&mut lower, character.to_lowercase());
            }
        }
        lower
    }

    fn to_uppercase(self) -> String {
        if self.is_ascii() {
            return in_ascii_uppercase(self);
        }

        let mut upper = String::with_capacity(self.len());
        for character in self.chars() {
            if character.is_ascii() {
                upper.push(character.to_ascii_uppercase());
            } else {
                push_all(&mut upper, character.to_uppercase());
            }
        }
        upper
    }
}

fn in_ascii_lowercase(text: &str) -> String
    ensures { result ≡ specs.str.in_lowercase text.now }
{
    String::from_valid(text.as_bytes().to_ascii_lowercase())
}

fn in_ascii_uppercase(text: &str) -> String
    ensures { result ≡ specs.str.in_uppercase text.now }
{
    String::from_valid(text.as_bytes().to_ascii_uppercase())
}

fn push_all(text: &mut String, characters: CaseMapping) {
    for character in characters {
        text.push(character);
    }
}

pub trait Join {
    ghost join_gives: { Self → List ℕ → List ℕ → Type 0 } = { λ _ _ _. ⊤ };

    fn join(self, separator: &str) -> String
        ensures { join_gives self separator.now result };

    final fn concat(self) -> String
        ensures { Self-Join.join_gives self [] result }
    {
        self.join("")
    }
}

impl<S: BorrowStr> Join for &[S] {
    ghost join_gives = { λ parts. specs.text.Joins S-BorrowStr.has_text parts.now };

    fn join(self, separator: &str) -> String {
        let (mut joined, mut before) = (String::with_capacity(joined_len(self, separator)), "");
        for text in self {
            joined.push_str(before);
            joined.push_str(S::borrow(text));
            before = separator;
        }
        joined
    }
}

fn joined_len<S: BorrowStr>(parts: &[S], separator: &str) -> usize {
    let mut len = separator
        .len()
        .saturating_mul(parts.len().saturating_sub(1));
    for text in parts {
        len = len.saturating_add(S::borrow(text).len());
    }
    len
}
