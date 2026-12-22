// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Macros' definitions and calls, and the pieces of text that an expander parses.

ghost { from Rattle.limits.specs.TheConstants use MAX_FILE_BYTES };
ghost { from Rattle.syntax.specs.Input use has_token, size };
ghost { from Rattle.syntax.specs.Internal.Cursor use input_of };
ghost { from Rattle.syntax.specs.Internal.Entries use is_laid, lay };
ghost { from Rattle.syntax.specs.Internal.Nesting use meta, piece_part };
ghost { from Rattle.syntax.specs.Internal.Productions use braced_call, macro_item, macro_rules };
ghost { from Rattle.syntax.specs.Internal.State use Begins, Parses, passes };
ghost { from Rattle.syntax.specs.Internal.Steps use item_group };
ghost { from Rattle.syntax.specs.Internal.Tasks use rank };
ghost { from Rattle.syntax.specs.Internal.Tests use at_macro_rules };
ghost { from Rattle.syntax.specs.Lookahead use after_optional, at, starts_braced_call };
ghost { from Rattle.syntax.specs.Parsing use HasItem, IsBody, IsExpansion };
ghost { from Rattle.syntax.specs.Positions use is_edge };
ghost { from Rattle.syntax.specs.Views use errors_of, file_in };
ghost { from Rattle.syntax.types use error-Error as Error };
ghost { from RattleLemmas.Results use IfErr, IfOk, IsErr, IsOk, OnOk };

use crate::error::Error;
use crate::form::Form;
use crate::input::{Entry, Input, TokenBuf};
use crate::lexer::Lexer;
use crate::parser::tasks::Task;
use crate::parser::types::{IN_TYPE, IN_VALUE, path};
use crate::parser::{Parser, items};
use crate::token::TokenKind::{self, *};
use crate::tree::Scratch;
use crate::view::macros::{Nonterminal, Piece};
use crate::view::{Body, File, ParsedFile, Tree, TreeText, TreeTokens};
use base::{SourceFile, Span};

/// Parses the items that macros wrote, or an item with its calls replaced.
pub fn parse_expansion(tokens: TokenBuf) -> Result<ParsedFile, Error>
    ensures too_long { MAX_FILE_BYTES < size tokens → result ≡ Err Error.TooLong }
    ensures parses {
        size tokens ≤ MAX_FILE_BYTES
        → IsOk result × IfOk result λ parsed. IsExpansion tokens (file_in parsed)
    }
    ensures item {
        has_token tokens ≡ true
        → IfOk result λ parsed. length (errors_of (file_in parsed)) ≡ 0 → HasItem (file_in parsed)
    }
{
    let (text, entries) = tokens.into_parts();
    match SourceFile::new(text) {
        Ok(spelling) => Ok(read_expansion(spelling, entries)),
        Err(_) => Err(Error::TooLong),
    }
}

fn read_expansion(source: SourceFile, entries: Vec<Entry>) -> ParsedFile
    requires { is_laid entries 0 source ≡ true }
    ensures { IsExpansion (lay 0 entries 0 source) (file_in result) }
{
    let mut scratch = Scratch::new();
    let input = Input::new(source.as_str(), &entries, 0);
    let mut parser = Parser::new(input, source.as_str().len() / 16, &mut scratch);
    items::file(&mut parser);
    let (nodes, errors) = parser.finish(&mut scratch);
    ParsedFile::new(File::new(
        Tree::new(TreeText::Owned(source), TreeTokens::Owned(entries), nodes),
        errors,
    ))
}

/// Parses a body that may have tokens in it.
pub fn parse_body_input<'a>(
    input: Input<'a>,
    scratch: &mut Scratch,
) -> Result<Body<'a>, (Span, Error)>
    ensures too_long {
        MAX_FILE_BYTES < size (input_of input)
        → IsErr result × IfErr result λ found. found.1 ≡ Error.TooLong
    }
    ensures parses {
        size (input_of input) ≤ MAX_FILE_BYTES → IsBody (input_of input) result
    }
    ensures short { OnOk result (length input.text.now ≤ MAX_FILE_BYTES) }
{
    let text = input.as_str();
    if text.len() > limits::MAX_FILE_BYTES as usize {
        return Err((Span::new(0, 0), Error::TooLong));
    }
    super::read_body(input, scratch)
}

/// Parses as much of the input as the nonterminal takes.
pub fn parse_piece(nonterminal: Nonterminal, input: Input<'_>) -> Result<Piece<'_>, (Span, Error)>
    ensures { IfOk result (λ piece. is_edge input.text.now piece.end ≡ true) }
{
    let text = input.as_str();
    if text.len() > limits::MAX_FILE_BYTES as usize {
        return Err((Span::new(0, 0), Error::TooLong));
    }

    let mut scratch = Scratch::new();
    let mut parser = Parser::new(input, text.len() / 4 + 8, &mut scratch);
    let start = parser.mark();
    piece_part(&mut parser, nonterminal);
    parser.close(
        start,
        if nonterminal == Nonterminal::Statements {
            Form::Block
        } else {
            Form::List
        },
    );

    let end = parser.tokens.previous_end();
    let (nodes, errors) = parser.finish(&mut scratch);
    match errors.first() {
        Some(error) => Err(*error),
        None => Ok(Piece {
            tree: Tree::of_input(input, nodes),
            end,
        }),
    }
}

fn piece_part(parser: &mut Parser<'_>, nonterminal: Nonterminal)
    requires { size parser.old.tokens.rest ≤ size parser.old.tokens.input }
    ensures { Parses (piece_part nonterminal) parser.old parser.new }
{
    match nonterminal {
        Nonterminal::Alternative => parser.run(Task::Alternative),
        Nonterminal::Block => parser.run(Task::Block),
        Nonterminal::BlockLike => parser.run(Task::BlockLike),
        Nonterminal::Expression => parser.run(Task::Expression),
        Nonterminal::Item => items::one_item(parser),
        Nonterminal::Items => items::file(parser),
        Nonterminal::Meta => meta(parser),
        Nonterminal::Path => parser.run(Task::Path(IN_TYPE)),
        Nonterminal::Pattern => parser.run(Task::Pattern),
        Nonterminal::Statements => parser.run(Task::Statements(limits::MAX_FILE_BYTES)),
        Nonterminal::Type => parser.run(Task::Type),
        Nonterminal::Visibility => items::visibility(parser),
    }
}

fn meta(parser: &mut Parser<'_>)
    ensures { Parses meta parser.old parser.new }
{
    if parser.at(Unsafe) && parser.second_is(OpenParen) {
        parser.keep()
    } else {
        parser.run(Task::Path(IN_VALUE))
    }
    if parser.at(OpenParen) || parser.at(OpenBracket) || parser.at(OpenBrace) {
        parser.group()
    } else {
        parser.run(Task::Initializer)
    }
}

/// Whether the next name starts an `a::b! {`.
pub(super) fn starts_braced_call(parser: &Parser<'_>) -> bool
    ensures { result ≡ passes starts_braced_call parser.now }
{
    let mut ahead = parser.tokens.checkpoint();
    move_past(&mut ahead, OpenPath);
    move_past(&mut ahead, ColonColon);
    for _ in 0..limits::MAX_FILE_BYTES {
        ahead.advance(ahead.token_len());
        if !is_at(&ahead, ColonColon) {
            move_past(&mut ahead, CloseFragment);
            if !is_at(&ahead, Bang) {
                return false;
            }
            ahead.advance(ahead.token_len());
            return is_at(&ahead, OpenBrace);
        }
        ahead.advance(ahead.token_len());
    }
    false
}

pub(super) fn move_past(tokens: &mut Lexer<'_>, kind: TokenKind)
    ensures rest { tokens.new.rest ≡ after_optional kind tokens.old.rest }
    ensures input { tokens.new.input ≡ tokens.old.input }
{
    if is_at(tokens, kind) {
        tokens.advance(tokens.token_len());
    }
}

pub(super) fn is_at(tokens: &Lexer<'_>, kind: TokenKind) -> bool
    ensures { result ≡ at kind tokens.now.rest }
{
    tokens.peek() == kind
}

pub(super) fn braced_call(parser: &mut Parser<'_>)
    ensures { Begins braced_call (rank 4) parser.old parser.new }
{
    let start = parser.mark();
    parser.later(&[
        Task::Expect(Bang),
        Task::Group,
        Task::Close(start, Form::Macro),
    ]);
    path(parser, IN_VALUE);
}

pub(super) fn at_macro_rules(parser: &Parser<'_>) -> bool
    ensures { result ≡ passes at_macro_rules parser.now }
{
    parser.at_word("macro_rules") && parser.second_is(Bang)
}

pub(super) fn macro_rules(parser: &mut Parser<'_>)
    ensures { Parses macro_rules parser.old parser.new }
{
    let start = parser.mark();
    parser.skip();
    parser.skip();
    parser.token(Identifier);
    item_group(parser);
    parser.close(start, Form::MacroRules);
}

pub(super) fn macro_item(parser: &mut Parser<'_>)
    ensures { Parses macro_item parser.old parser.new }
{
    let start = parser.mark();
    super::hints::hints(parser);
    parser.run(Task::Path(IN_VALUE));
    parser.expect(Bang);
    item_group(parser);
    parser.close(start, Form::MacroItem);
}

fn item_group(parser: &mut Parser<'_>)
    ensures { Parses item_group parser.old parser.new }
{
    if parser.at(OpenBrace) {
        return parser.group();
    }
    parser.group();
    parser.expect(Semicolon);
}
