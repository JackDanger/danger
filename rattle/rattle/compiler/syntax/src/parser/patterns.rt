// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Patterns.

ghost { from Rattle.syntax.specs.Input use size };
ghost {
  from Rattle.syntax.specs.Internal.Productions use
    after_pattern_path, alternative, binding, bound_name, constant_fragment, constant_pattern,
    field_pattern, field_pattern_list, field_patterns_up_to, further_alternatives_up_to,
    literal_pattern, optional_constant, path_pattern, pattern, pattern_list, pattern_rest,
    patterns_up_to, range_pattern, reference_pattern, slice_pattern, subpattern, tuple_pattern,
    tuple_pattern_rest
};
ghost {
  from Rattle.syntax.specs.Internal.State use
    Begins, Extends, IsAtSign, IsMark, Parses, passes, rounds
};
ghost { from Rattle.syntax.specs.Internal.Tasks use rank };
ghost { from Rattle.syntax.specs.Internal.Tests use at_binding, at_constant, at_rest };

use crate::error::Error;
use crate::form::Form;
use crate::parser::expressions::at_range;
use crate::parser::hints::hints;
use crate::parser::primaries::at_literal;
use crate::parser::tasks::Task;
use crate::parser::types::{IN_VALUE, access, at_path, at_pin, name, path};
use crate::parser::{Mark, Parser};
use crate::token::TokenKind::{self, *};
use limits::MAX_FILE_BYTES;

pub(super) fn pattern(parser: &mut Parser<'_>)
    ensures { Begins pattern (rank 5) parser.old parser.new }
{
    parser.eat(Or);
    let start = parser.mark();
    parser.later(&[Task::PatternRest(start)]);
    alternative(parser);
}

/// What follows a pattern's first alternative.
pub(super) fn pattern_rest(parser: &mut Parser<'_>, start: Mark)
    requires { IsMark start parser.old }
    ensures { Extends start (pattern_rest start.stack_len) (rank 1) parser.old parser.new }
{
    if parser.at(Or) {
        parser.later(&[Task::Close(start, Form::OrPattern)]);
        further_alternatives(parser, MAX_FILE_BYTES);
    }
}

pub(super) fn further_alternatives(parser: &mut Parser<'_>, limit: u32)
    ensures { Begins (further_alternatives_up_to limit) (rank 0) parser.old parser.new }
{
    if parser.allows(limit) && parser.eat(Or) {
        parser.later(&[Task::FurtherAlternatives(limit - 1)]);
        alternative(parser);
    }
}

/// A pattern with no `|` at its top.
pub(super) fn alternative(parser: &mut Parser<'_>)
    ensures { Begins alternative (rank 4) parser.old parser.new }
{
    if at_binding(parser) {
        binding(parser);
    } else if at_path(parser) {
        path_pattern(parser);
    } else if parser.at(Underscore) || at_rest(parser) {
        parser.keep();
    } else if at_range(parser) {
        let start = parser.mark();
        parser.absent();
        parser.keep();
        parser.later(&[Task::Close(start, Form::RangePattern)]);
        optional_constant(parser);
    } else if parser.at(OpenParen) {
        tuple_pattern(parser);
    } else if parser.at(OpenBracket) {
        slice_pattern(parser);
    } else if parser.at_byte(b'&') {
        reference_pattern(parser);
    } else if parser.eat(OpenPattern) {
        parser.later(&[Task::Pattern, Task::Expect(CloseFragment)]);
    } else if parser.at(OpenExpression) {
        let start = parser.mark();
        parser.later(&[Task::RangePattern(start)]);
        constant_fragment(parser);
    } else {
        let start = parser.mark();
        literal_pattern(parser);
        range_pattern(parser, start);
    }
}

/// Any other `..` starts a range.
fn at_rest(parser: &Parser<'_>) -> bool
    ensures { result ≡ passes at_rest parser.now }
{
    parser.at(DotDot)
        && (parser.second_is(Comma)
            || parser.second_is(CloseParen)
            || parser.second_is(CloseBracket)
            || parser.second_is(CloseFragment)
            || parser.second_is(End))
}

/// A lone name isn't one, since it may be a constant or a variant.
fn at_binding(parser: &Parser<'_>) -> bool
    ensures { result ≡ passes at_binding parser.now }
{
    parser.at(Ref) || parser.at(Mut) || at_pin(parser)
}

fn binding(parser: &mut Parser<'_>)
    ensures { Begins binding (rank 0) parser.old parser.new }
{
    let start = parser.mark();
    bound_name(parser);
    subpattern(parser, start);
}

fn subpattern(parser: &mut Parser<'_>, start: Mark)
    requires { IsMark start parser.old }
    ensures { Extends start (subpattern start.stack_len) (rank 0) parser.old parser.new }
{
    if parser.eat(At) {
        parser.later(&[Task::Alternative, Task::Close(start, Form::AtPattern)]);
    }
}

fn path_pattern(parser: &mut Parser<'_>)
    ensures { Begins path_pattern (rank 4) parser.old parser.new }
{
    let start = parser.mark();
    if parser.at(Identifier) && parser.second_is(At) {
        parser.keep();
        return subpattern(parser, start);
    }
    parser.later(&[Task::AfterPatternPath(start)]);
    path(parser, IN_VALUE);
}

pub(super) fn after_pattern_path(parser: &mut Parser<'_>, start: Mark)
    requires { IsMark start parser.old }
    ensures { Extends start (after_pattern_path start.stack_len) (rank 2) parser.old parser.new }
{
    if parser.at(OpenParen) {
        parser.later(&[Task::Close(start, Form::VariantPattern)]);
        pattern_list(parser);
    } else if parser.eat(OpenBrace) {
        parser.later(&[
            Task::OptionalToken(DotDot),
            Task::CloseAfter(CloseBrace, start, Form::StructPattern),
        ]);
        field_pattern_list(parser);
    } else if parser.eat(Bang) {
        parser.group();
        parser.close(start, Form::MacroPattern);
    } else {
        range_pattern(parser, start);
    }
}

fn pattern_list(parser: &mut Parser<'_>)
    ensures { Begins pattern_list (rank 1) parser.old parser.new }
{
    let start = parser.mark();
    parser.expect(OpenParen);
    parser.later(&[Task::CloseAfter(CloseParen, start, Form::List)]);
    patterns(parser, CloseParen, MAX_FILE_BYTES);
}

pub(super) fn patterns(parser: &mut Parser<'_>, closer: TokenKind, limit: u32)
    ensures {
        Begins (patterns_up_to limit closer) (rounds limit 6 parser.old) parser.old parser.new
    }
{
    if parser.allows(limit) && !parser.at_list_end(closer) {
        parser.later(&[Task::Pattern, Task::MorePatterns(closer, limit - 1)]);
    }
}

fn field_pattern_list(parser: &mut Parser<'_>)
    ensures { Begins field_pattern_list (rank 14) parser.old parser.new }
{
    let start = parser.mark();
    parser.later(&[Task::Close(start, Form::List)]);
    field_patterns(parser, MAX_FILE_BYTES);
}

pub(super) fn field_patterns(parser: &mut Parser<'_>, limit: u32)
    ensures {
        Begins (field_patterns_up_to limit) (rounds limit 7 parser.old) parser.old parser.new
    }
{
    if parser.allows(limit) && !(parser.at_list_end(CloseBrace) || parser.at(DotDot)) {
        parser.later(&[Task::MoreFieldPatterns(limit - 1)]);
        hints(parser);
        field_pattern(parser);
    }
}

fn field_pattern(parser: &mut Parser<'_>)
    ensures { Begins field_pattern (rank 6) parser.old parser.new }
{
    if !parser.second_is(Colon) {
        return bound_name(parser);
    }
    let start = parser.mark();
    if parser.at(Number) {
        parser.keep();
    } else {
        parser.token(Identifier);
    }
    parser.skip();
    parser.later(&[Task::Close(start, Form::FieldPattern)]);
    pattern(parser);
}

fn tuple_pattern(parser: &mut Parser<'_>)
    requires { 0 < size parser.old.tokens.rest }
    ensures { Begins tuple_pattern (rank 0) parser.old parser.new }
{
    let start = parser.mark();
    parser.expect(OpenParen);
    if parser.at(CloseParen) || at_rest(parser) {
        parser.later(&[Task::CloseAfter(CloseParen, start, Form::TuplePattern)]);
        patterns(parser, CloseParen, MAX_FILE_BYTES);
    } else {
        parser.later(&[Task::Pattern, Task::TuplePatternRest(start)]);
    }
}

/// What follows the first element. `(a)` is just `a`.
pub(super) fn tuple_pattern_rest(parser: &mut Parser<'_>, start: Mark)
    requires { IsMark start parser.old }
    ensures { Extends start (tuple_pattern_rest start.stack_len) (rank 13) parser.old parser.new }
{
    if !parser.eat(CloseParen) {
        parser.comma(CloseParen);
        parser.later(&[Task::CloseAfter(CloseParen, start, Form::TuplePattern)]);
        patterns(parser, CloseParen, MAX_FILE_BYTES);
    }
}

fn slice_pattern(parser: &mut Parser<'_>)
    ensures { Begins slice_pattern (rank 1) parser.old parser.new }
{
    let start = parser.mark();
    parser.expect(OpenBracket);
    parser.later(&[Task::CloseAfter(CloseBracket, start, Form::SlicePattern)]);
    patterns(parser, CloseBracket, MAX_FILE_BYTES);
}

fn reference_pattern(parser: &mut Parser<'_>)
    requires { IsAtSign parser.old }
    ensures { Begins reference_pattern (rank 0) parser.old parser.new }
{
    let start = parser.mark();
    parser.skip_byte();
    if at_pin(parser) {
        return parser.fail(Error::ExpectedPattern);
    }
    parser.optional_token(Mut);
    parser.later(&[
        Task::Alternative,
        Task::Close(start, Form::ReferencePattern),
    ]);
}

fn literal_pattern(parser: &mut Parser<'_>)
    ensures { Parses literal_pattern parser.old parser.new }
{
    let start = parser.mark();
    parser.optional_token(Minus);
    if at_literal(parser) {
        parser.keep()
    } else {
        parser.fail(Error::ExpectedPattern)
    }
    parser.close(start, Form::LiteralPattern);
}

pub(super) fn range_pattern(parser: &mut Parser<'_>, start: Mark)
    requires { IsMark start parser.old }
    ensures { Extends start (range_pattern start.stack_len) (rank 0) parser.old parser.new }
{
    if at_range(parser) {
        parser.keep();
        parser.later(&[Task::Close(start, Form::RangePattern)]);
        optional_constant(parser);
    }
}

fn optional_constant(parser: &mut Parser<'_>)
    ensures { Begins optional_constant (rank 3) parser.old parser.new }
{
    if parser.at(OpenExpression) {
        constant_fragment(parser)
    } else if at_constant(parser) {
        constant_pattern(parser)
    } else {
        parser.absent()
    }
}

fn at_constant(parser: &Parser<'_>) -> bool
    ensures { result ≡ passes at_constant parser.now }
{
    at_path(parser) || at_literal(parser) || parser.at(Minus)
}

fn constant_pattern(parser: &mut Parser<'_>)
    ensures { Begins constant_pattern (rank 3) parser.old parser.new }
{
    if at_path(parser) {
        path(parser, IN_VALUE)
    } else {
        literal_pattern(parser)
    }
}

/// An `$e:expr` is a pattern only if it is a literal or a path.
fn constant_fragment(parser: &mut Parser<'_>)
    requires { 0 < size parser.old.tokens.rest }
    ensures { Begins constant_fragment (rank 0) parser.old parser.new }
{
    parser.skip();
    parser.later(&[Task::Expect(CloseFragment)]);
    constant_pattern(parser);
}

fn bound_name(parser: &mut Parser<'_>)
    ensures { Parses bound_name parser.old parser.new }
{
    let start = parser.mark();
    parser.optional_token(Ref);
    access(parser);
    name(parser);
    parser.close(start, Form::Binding);
}
