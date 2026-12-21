// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Syntax errors.

use crate::token::TokenKind;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Expected(TokenKind),
    ExpectedExpression,
    ExpectedFinally,
    /// A macro's brackets are missing or unclosed.
    ExpectedGroup,
    ExpectedItem,
    /// antt text of several lines must start on the line after its `{`.
    ExpectedLineBreak,
    ExpectedPattern,
    ExpectedType,
    /// An `ensures`, a `ghost` or a `requires`, where a `.rt` file needs a name.
    ContractWord(TokenKind),
    /// `a < b < c`
    ChainedComparison,
    UnclosedBrace,
    /// antt is only read from source text.
    AnttInMacro,
    /// An item in a body lacks its `;` or its braces.
    UnendedItem,
    UnclosedComment,
    UnknownCharacter,
    /// A character that a file may not hold anywhere, like a lone carriage return.
    ForbiddenCharacter,

    /// The text, or what macros wrote, exceeds `MAX_FILE_BYTES`.
    TooLong,

    Unsupported(Feature),
}

/// Syntax that the language doesn't have yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Feature {
    /// `...`, as in a variadic function.
    Ellipsis,
    /// A reserved keyword, like `yield`.
    Keyword,
    /// `r#` before a word that needs none, or that can't be a name.
    RawName,
    Union,
}

impl Error {
    /// Some tokens are wrong wherever they stand, which says more than what was expected.
    /// `before` ends with the previous token, and `rest` starts with this one.
    pub(crate) fn at_token(self, found: TokenKind, before: &[u8], rest: &[u8]) -> Error {
        use TokenKind::{Dot, DotDot, Reserved, SlashStar, Unknown};

        Error::Unsupported(match (self, found) {
            (_, Reserved) => Feature::Keyword,
            (_, SlashStar) => return Error::UnclosedComment,
            (_, Unknown) => return Error::UnknownCharacter,

            _ if self.takes_name() && found.is_contract_word() => {
                return Error::ContractWord(found);
            }
            (Error::Expected(TokenKind::Identifier), _) if before.ends_with(b"ghost") => {
                return Error::ContractWord(TokenKind::Ghost);
            }

            (_, DotDot) if rest.starts_with(b"...") => Feature::Ellipsis,
            (_, Dot) if before.ends_with(b"..") => Feature::Ellipsis,
            (Error::Expected(_), TokenKind::Identifier) if ends_with_union(before) =>
                Feature::Union,
            (Error::ExpectedItem, _) if rest.starts_with(b"union ") => Feature::Union,
            (_, TokenKind::Pound) if before.ends_with(b"r") => Feature::RawName,

            _ => return self,
        })
    }

    fn takes_name(self) -> bool {
        matches!(
            self,
            Error::Expected(TokenKind::Identifier)
                | Error::ExpectedExpression
                | Error::ExpectedPattern
                | Error::ExpectedType
        )
    }
}

fn ends_with_union(text: &[u8]) -> bool {
    match text.strip_suffix(b"union") {
        Some([.., last]) => last.is_ascii_whitespace()
            || matches!(*last, b'{' | b'}' | b';' | b']'),
        Some([]) => true,
        None => false,
    }
}
