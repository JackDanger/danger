// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Looking at source text without parsing it or allocating.

use crate::input::Input;
use crate::scan;
use crate::token::TokenKind;
use crate::tokens::is_taken;

/// Where the next token starts, with its kind and spelling if a macro could take it.
pub fn token_after(text: &str, position: usize) -> (usize, Option<(TokenKind, &str)>) {
    let (start, found) = kind_after(text.as_bytes(), position);
    if let Some((kind, len)) = found
        && let Some(spelling) = text.get(start..start.saturating_add(len))
    {
        return (start, Some((kind, spelling)));
    }
    (start, None)
}

/// The same, with its length.
#[inline(always)]
pub fn kind_after(text: &[u8], position: usize) -> (usize, Option<(TokenKind, usize)>) {
    let position = position.min(text.len());
    let start = position + scan::trivia_len(&text[position..]);
    let (kind, len) = scan::token(&text[start..]);
    (
        start,
        is_taken(kind, scan::byte_at(text, start)).then_some((kind, len)),
    )
}

/// The runs of letters, digits and `_` in a text, even in its comments and literals. Every keyword and
/// name is among them.
#[derive(Drop)]
pub struct Words<'a> {
    text: &'a str,
    position: usize,
}

impl<'a> Words<'a> {
    pub fn of(text: &'a str) -> Self {
        Words { text, position: 0 }
    }

    /// What follows the last word.
    pub fn rest(&self) -> &'a str {
        self.text.get(self.position..).unwrap_or("")
    }

    #[inline(always)]
    pub fn next(&mut self) -> Option<&'a str> {
        let text = self.text;
        for start in self.position..text.len() {
            if scan::is_word(text.as_bytes()[start]) {
                self.position = scan::word_end(text.as_bytes(), start);
                return text.get(start..self.position);
            }
        }
        None
    }
}

/// This is true of every text that has a clause or ghost code.
pub fn may_have_antt(text: &str) -> bool {
    let mut words = Words::of(text);
    for _ in 0..text.len() {
        match words.next() {
            Some(word) if word.len() >= 4 && may_start_antt(word) => return true,
            Some(word) if word == "for" && may_start_with_literal(words.rest()) => return true,
            Some(_) => {}
            None => break,
        }
    }
    false
}

/// The same for an input, whose tokens have nothing between them.
pub(crate) fn may_have_antt_in(input: Input<'_>) -> bool {
    let mut pieces = input.pieces();
    for _ in 0..input.as_str().len() {
        let Some((text, _)) = pieces.next() else {
            break;
        };
        if may_have_antt(text)
            || (text.trim_end().ends_with("for") && pieces.next_kind() == TokenKind::Quoted)
        {
            return true;
        }
    }
    false
}

/// A comment may come before it.
fn may_start_with_literal(text: &str) -> bool {
    let rest = text.trim_start().as_bytes();
    scan::byte_at(rest, 0) == b'/' || scan::token(rest).0 == TokenKind::Quoted
}

fn may_start_antt(word: &str) -> bool {
    matches!(
        word,
        "always"
            | "canceled"
            | "ensures"
            | "ghost"
            | "panics_only_if"
            | "prove"
            | "requires"
            | "spec"
            | "total_if"
    )
}
