// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the parser finds, as data: how a syntax error is made of a finding, and the data that such a finding holds of the text.

use super::Parser;
use crate::error::{SyntaxError, SyntaxErrorKind};
use crate::matter::Quoted;
use crate::matter::parse::{Finding, Note, Token, Wanted};
use crate::message::{Message, Parts};
use crate::span::Span;
use crate::token::TokKind;

impl SyntaxError {
    /// The error of `finding`, found at `span`: its words are the finding's. It takes the home's own type, so that the error's kind and the finding's agree whoever calls.
    pub fn of(span: Span, finding: Finding) -> SyntaxError {
        SyntaxError {
            kind: SyntaxErrorKind::Parse,
            span,
            message: Message::of(finding),
        }
    }
}

impl SyntaxError {
    /// The error of the finding that the closure makes, at `span` ([`SyntaxError::of`]). The finding is made in here, out of line: the lexer's functions call one another as deep as plug-ins'
    /// syntaxes nest, and a finding made in one of them would lie in its frame.
    #[cold]
    #[inline(never)]
    pub(crate) fn finds(span: Span, finding: impl FnOnce() -> Finding) -> SyntaxError {
        SyntaxError::of(span, finding())
    }
}

impl SyntaxError {
    /// The layout pass's error of the finding that the closure makes, at `span`. (Out of line, as [`SyntaxError::finds`] is.)
    #[cold]
    #[inline(never)]
    pub(crate) fn of_the_layout_pass(
        span: Span,
        finding: impl FnOnce() -> crate::matter::layout::Finding,
    ) -> SyntaxError {
        SyntaxError {
            kind: SyntaxErrorKind::Layout,
            span,
            message: Message::of(finding()),
        }
    }
}

impl Parser<'_> {
    /// [`Self::err`] of the finding that `finding` makes, at token `i`. It is handed the parser, so that a plain place's closure captures nothing; and the finding is made in here, out of line:
    /// the parser's functions recurse as deep as the text nests, and a finding made in one of them would lie in its frame.
    #[cold]
    #[inline(never)]
    pub(super) fn finds(&self, i: usize, finding: impl FnOnce(&Self) -> Finding) -> SyntaxError {
        self.finds_in(i, 0..0, finding)
    }

    /// [`Self::finds`] by [`Self::err_in`]: `context` is further tokens to look at for a note.
    #[cold]
    #[inline(never)]
    pub(super) fn finds_in(
        &self,
        i: usize,
        context: std::ops::Range<usize>,
        finding: impl FnOnce(&Self) -> Finding,
    ) -> SyntaxError {
        self.err_in(i, context, Message::of(finding(self)))
    }

    /// [`Self::finds`], with `note`, if there is one, after the finding's words and before whatever [`Self::err_in`] notes.
    #[cold]
    #[inline(never)]
    pub(super) fn finds_noting(
        &self,
        i: usize,
        finding: impl FnOnce(&Self) -> Finding,
        note: Option<Note>,
    ) -> SyntaxError {
        let mut message = Message::of(finding(self));
        if let Some(note) = note {
            noting(&mut message, note);
        }
        self.err(i, message)
    }

    /// The text of token `i`.
    pub(super) fn quoted(&self, i: usize) -> Quoted {
        Quoted::of_the_source(Some(self.text(i).into()))
    }

    /// Token `i`, as a sentence names it.
    pub(super) fn token(&self, i: usize) -> Token {
        // the run of block closes before end of file reads best as "end of file"
        if self.kind(i) == TokKind::VClose
            && self.toks.toks[i..]
                .iter()
                .all(|t| matches!(t.kind, TokKind::VClose | TokKind::Eof))
        {
            return Token::EndOfFile;
        }
        // (of a term read by itself, [`super::parse_term`]: the text goes on after it)
        if self.kind(i) == TokKind::Eof && (self.toks.toks[i].span.end as usize) < self.src.len() {
            return Token::EndOfTheTerm;
        }
        token_of(self.kind(i), self.text(i))
    }
}

/// What [`Parser::err_in`] asks of the message that it is handed, to choose its notes: whether this was wanted.
#[derive(Clone, Copy)]
pub(super) enum Asked {
    /// an expression was wanted, and something else stands there
    AnExpression,
    /// the finding is that one thing was wanted where another stands, or that what stands there cannot go on with a block's item
    SomethingElse,
    /// a name was wanted, or a path or a binder that a name could be
    AName,
}

/// The answer, by the message's matter.
pub(super) fn asks(message: &Message, asked: Asked) -> bool {
    let finding = match message.matter() {
        Some(crate::matter::Matter::Parse(finding)) => Some(&**finding),
        _ => None,
    };
    match asked {
        Asked::AnExpression => matches!(
            finding,
            Some(Finding::ExpectedAndFound {
                expected: Wanted::AnExpression,
                ..
            })
        ),
        Asked::AName => matches!(
            finding,
            Some(
                Finding::SignatureOfNoPlainName { .. }
                    | Finding::UnfoldingTakesOnlyNames { .. }
                    | Finding::ExpectedAndFound {
                        expected: Wanted::AConstructorName
                            | Wanted::ALambdaBinder
                            | Wanted::ALambdaBinderOrTheDot
                            | Wanted::APath
                            | Wanted::BinderOfAField
                            | Wanted::BoundDimension
                            | Wanted::DimensionBinderOfALine
                            | Wanted::DimensionBinderOfATube
                            | Wanted::NameAfterLetInstance
                            | Wanted::NameInInstanceBrackets
                            | Wanted::NameOfAChildModule
                            | Wanted::NameOfADataType
                            | Wanted::NameOfARecord
                            | Wanted::NameOfASet
                            | Wanted::NameOfAnImplicit
                            | Wanted::NameOfAnImplicitArgument
                            | Wanted::NameToBind
                            | Wanted::NameToBringItInAs
                            | Wanted::NameToOpenItAs
                            | Wanted::NamesOfAnImplicitBinder
                            | Wanted::NamesOfTheDefinitionsToUnfold
                            | Wanted::WhatALetBinds,
                        ..
                    }
            )
        ),
        Asked::SomethingElse => matches!(
            finding,
            Some(
                Finding::ExpectedAndFound { .. }
                    | Finding::GroupNotClosed { .. }
                    | Finding::GroupClosedByAnotherCloser { .. }
                    | Finding::AtomicExpressionWantedHere
                    | Finding::EqualsWantedInACofibration
                    | Finding::CannotContinue { .. }
            )
        ),
    }
}

/// Puts `note` after `message`, and notes it as data ([`crate::matter::Added::NotedByTheParser`]).
pub(crate) fn noting(message: &mut Message, note: Note) {
    let words = note_in_words(&note);
    message.adding(
        || Some(crate::matter::Added::NotedByTheParser { note }),
        |message| message.append(words),
    );
}

/// A piece of the author's text, for a note.
pub(crate) fn quoted(text: &str) -> Quoted {
    Quoted::of_the_source(Some(text.into()))
}

/// A note's words, of its fields alone: what [`noting`] appends, and what the audit's replay appends again.
pub(crate) fn note_in_words(note: &Note) -> Parts {
    let text = |quoted: &Quoted| quoted.text().unwrap_or("…").to_string();
    let way = |way: Option<&str>| format!(" (note: {})", way.expect("the table has it")).into();
    match note {
        Note::IfMeantAsAName { word } => format!(" (note: {})", word.if_meant_as_a_name()).into(),
        Note::PartIsNoName { at, name } => crate::token::bad_part_note_of(*at, &text(name)),
        Note::ReadAsOneName { name } => format!(
            " (note: `{}` was read as one name — `[` and `]` are name characters; the brackets \
             of lists, systems and `elim` cases need spaces inside, `[ a, b ]`; a tactic's list stands in parentheses)",
            text(name)
        )
        .into(),
        Note::ReadAsOneNameInShort { name } => format!(
            " (note: `{}` was read as one name — the brackets of lists, systems and `elim` \
             cases need spaces inside, `[ a, b ]`)",
            text(name)
        )
        .into(),
        Note::SemicolonEndedADoBlock { at } => crate::m![
            " (note: the `;` at ",
            *at,
            " is the record's: the `do` block of the field before it has ended, and what follows the `;` is read as a field; to go on with a block after a `;` there, put the block in parentheses: `f = (do a; b);`)"
        ],
        Note::SlipOfForm { slip } => way(Some(crate::habits::of_a_slip(*slip))),
        Note::StraySign { sign } => way(crate::habits::way_of_a_stray(&text(sign))),
        Note::WrittenSoElsewhere { written } => way(crate::habits::way(&text(written))),
    }
}

/// A token of kind `kind` whose text is `text`, as data. ([`Token`]'s wording names it as a sentence does: "numeral `12`", "the end of a block (a line indented less)".)
pub(crate) fn token_of(kind: TokKind, text: &str) -> Token {
    let text = || Quoted::of_the_source(Some(text.into()));
    match kind {
        TokKind::Name => Token::Name { text: text() },
        TokKind::QName => Token::QualifiedName { text: text() },
        TokKind::Numeral(_) | TokKind::BigNumeral => Token::Numeral { text: text() },
        TokKind::Text => Token::QuotedText { text: text() },
        TokKind::Rw(word) => Token::Word { word },
        TokKind::ProjName | TokKind::ProjNum(_) => Token::Projection { text: text() },
        TokKind::Dot => Token::Dot,
        TokKind::Hole | TokKind::NamedHole => Token::Hole { text: text() },
        TokKind::HoleOpen => Token::HoleOpen,
        TokKind::HoleClose => Token::HoleClose,
        TokKind::SyntaxOpen | TokKind::SyntaxClose => Token::SyntaxDelimiter { text: text() },
        TokKind::SyntaxBody => Token::SyntaxBody,
        TokKind::LParen => Token::LeftParenthesis,
        TokKind::RParen => Token::RightParenthesis,
        TokKind::LBrace => Token::LeftBrace,
        TokKind::RBrace => Token::RightBrace,
        TokKind::LInstance => Token::LeftInstanceBracket,
        TokKind::RInstance => Token::RightInstanceBracket,
        TokKind::Semi => Token::Semicolon,
        TokKind::Comma => Token::Comma,
        TokKind::VOpen => Token::BlockStart,
        TokKind::VSep => Token::NewDeclaration,
        TokKind::VClose => Token::BlockEnd,
        TokKind::Eof => Token::EndOfFile,
    }
}
