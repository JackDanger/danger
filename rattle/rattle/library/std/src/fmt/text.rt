// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Showing the iterators and the errors of text.

use core::ascii::{self, EscapeAscii};
use core::char::{CharTryFromError, DecodeUtf16Error, Escape, ParseCharError, TryFromCharError};
use core::str::{self, CharIndices, Chars, Escapes, ParseBoolError};
use crate::fmt::{Debug, Display, Formatter, Result};
use crate::string::FromUtf16Error;

// ---- Escapes, which ignore a width

impl Display for Escape {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        push_all(f, self.clone())
    }
}

impl Display for Escapes<'_> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        push_all(f, self.clone())
    }
}

impl Display for ascii::EscapeDefault {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        push_all(f, self.clone().map(|byte: u8| byte as char))
    }
}

impl Display for EscapeAscii<'_> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        push_all(f, self.clone().map(|byte: u8| byte as char))
    }
}

#[partial]
fn push_all<I: Iterator<Item = char> + Drop>(f: &mut Formatter<'_>, characters: I) -> Result {
    for character in characters {
        f.push(character);
    }
    Ok(())
}

// ---- Iterators

impl Debug for Chars<'_> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str("Chars(")?;
        f.debug_list().entries(self.clone()).finish()?;
        f.write_str(")")
    }
}

impl Debug for CharIndices<'_> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        let (offset, rest) = (self.offset(), self.as_str().chars());
        f.debug_struct("CharIndices").field("front_offset", &offset).field("iter", &rest).finish()
    }
}

macro_rules! shown_as {
    ($($type:ty $(where $parameter:ident)?: $text:literal,)*) => {$(
        impl<$($parameter)?> Debug for $type {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                f.write_str($text)
            }
        }
    )*};
}

shown_as! {
    str::Lines<'_>: "Lines { .. }",
    str::Split<'_, P> where P: "Split { .. }",
    str::SplitAsciiWhitespace<'_>: "SplitAsciiWhitespace { .. }",
    str::SplitWhitespace<'_>: "SplitWhitespace { .. }",
}

// ---- Errors

shown_as! {
    CharTryFromError: "CharTryFromError(())",
    FromUtf16Error: "FromUtf16Error { kind: LoneSurrogate }",
    ParseBoolError: "ParseBoolError",
    TryFromCharError: "TryFromCharError(())",
}

macro_rules! messages {
    ($($type:ty: $message:literal,)*) => {$(
        impl Display for $type {
            ghost shows = { λ _. Some specs.fmt.message };

            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                f.pad_message($message)
            }
        }
    )*};
}

messages! {
    CharTryFromError: "converted integer out of range for `char`",
    FromUtf16Error: "invalid utf-16: lone surrogate found",
    ParseBoolError: "provided string was not `true` or `false`",
    TryFromCharError: "unicode code point out of range",
}

impl Debug for DecodeUtf16Error {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_struct("DecodeUtf16Error").field("code", &self.unpaired_surrogate()).finish()
    }
}

impl Display for DecodeUtf16Error {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        crate::write!(f, "unpaired surrogate found: {:x}", self.unpaired_surrogate())
    }
}

#[derive(Clone, Copy, Debug)]
enum CharErrorKind {
    EmptyString,
    TooManyChars,
}

impl Debug for ParseCharError {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        let kind = if self.was_empty() { CharErrorKind::EmptyString } else { CharErrorKind::TooManyChars };
        f.debug_struct("ParseCharError").field("kind", &kind).finish()
    }
}

impl Display for ParseCharError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        let is_empty = self.was_empty();
        f.pad_message(if is_empty { "cannot parse char from empty string" } else { "too many characters in string" })
    }
}
