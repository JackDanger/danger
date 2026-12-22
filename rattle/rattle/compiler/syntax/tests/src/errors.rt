// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::show::text_at;
use syntax::{Error, Feature, TokenKind};

fn check(text: &str, token: &str, expected: Error) {
    let Err((span, error)) = syntax::parse_body(text) else {
        panic!("{text} parses")
    };
    assert_eq!(error, expected);
    assert_eq!(text_at(text, span), token);
}

#[test]
fn mistakes() {
    check("{ a b }", "b", Error::Expected(TokenKind::Semicolon));
    check("{ f(a b) }", "b", Error::Expected(TokenKind::CloseParen));
    check("{} // }", "}", Error::Expected(TokenKind::End));
    check(
        "{ let S { a @ 1 } }",
        "@",
        Error::Expected(TokenKind::CloseBrace),
    );
    check("{ a..b..c }", "..", Error::Expected(TokenKind::CloseParen));
    check("{ m! a }", "a", Error::ExpectedGroup);
    check("{ &pin a }", "pin", Error::Expected(TokenKind::Const));
    check("{ const A: u8 = 1 }", "const", Error::UnendedItem);
    check("{ a + }", "}", Error::ExpectedExpression);
    check("{ let + }", "+", Error::ExpectedPattern);
    check("{ a as 1 }", "1", Error::ExpectedType);
    check("{ a < b == c }", "==", Error::ChainedComparison);
    check("{ a ≤ b }", "≤", Error::UnknownCharacter);
    check("{ a ≤é b }", "≤é", Error::UnknownCharacter);
}

#[test]
fn block_comments_nest() {
    assert!(syntax::parse_body("{ a /*b // */ + /*/ /**/ */ c }").is_ok());
    check("{ a /* /* */ }", "/* /* */ }", Error::UnclosedComment);
}

#[test]
fn unsupported_features() {
    check("{ yield }", "yield", Error::Unsupported(Feature::Keyword));
}
