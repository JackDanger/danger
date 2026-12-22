// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Fields and variants.

ghost {
  from Rattle.syntax.specs.Internal.Productions use
    fields, named_field, named_fields, optional_pin, tuple_field, tuple_fields, variant,
    variant_list, variants
};
ghost { from Rattle.syntax.specs.Internal.State use Parses };

use crate::error::Error;
use crate::form::Form;
use crate::parser::Parser;
use crate::parser::items::{attribute_list, visibility};
use crate::parser::tasks::Task;
use crate::parser::types::at_pin;
use crate::token::TokenKind::*;
use limits::MAX_FILE_BYTES;

pub(super) fn fields(parser: &mut Parser<'_>)
    ensures { Parses fields parser.old parser.new }
{
    let start = parser.mark();
    if parser.eat(OpenBrace) {
        named_fields(parser);
        parser.expect(CloseBrace);
        parser.close(start, Form::NamedFields);
    } else if parser.eat(OpenParen) {
        tuple_fields(parser);
        parser.expect(CloseParen);
        parser.close(start, Form::TupleFields);
    } else {
        parser.absent();
    }
}

fn named_fields(parser: &mut Parser<'_>)
    ensures { Parses named_fields parser.old parser.new }
{
    for _ in 0..MAX_FILE_BYTES {
        if parser.at_list_end(CloseBrace) {
            return;
        }
        named_field(parser);
        parser.comma(CloseBrace);
    }
    parser.fail(Error::TooLong);
}

fn named_field(parser: &mut Parser<'_>)
    ensures { Parses named_field parser.old parser.new }
{
    let start = parser.mark();
    attribute_list(parser);
    visibility(parser);
    if parser.eat(Ghost) {
        parser.token(Identifier);
        parser.expect(Colon);
        parser.braced_antt();
        parser.close(start, Form::GhostField);
    } else {
        optional_pin(parser);
        parser.token(Identifier);
        parser.expect(Colon);
        parser.run(Task::Type);
        parser.close(start, Form::Field);
    }
}

fn optional_pin(parser: &mut Parser<'_>)
    ensures { Parses optional_pin parser.old parser.new }
{
    if at_pin(parser) {
        parser.keep()
    } else {
        parser.absent()
    }
}

fn tuple_fields(parser: &mut Parser<'_>)
    ensures { Parses tuple_fields parser.old parser.new }
{
    for _ in 0..MAX_FILE_BYTES {
        if parser.at_list_end(CloseParen) {
            return;
        }
        tuple_field(parser);
        parser.comma(CloseParen);
    }
    parser.fail(Error::TooLong);
}

fn tuple_field(parser: &mut Parser<'_>)
    ensures { Parses tuple_field parser.old parser.new }
{
    let start = parser.mark();
    attribute_list(parser);
    visibility(parser);
    optional_pin(parser);
    parser.absent();
    parser.run(Task::Type);
    parser.close(start, Form::Field);
}

pub(super) fn variant_list(parser: &mut Parser<'_>)
    ensures { Parses variant_list parser.old parser.new }
{
    let start = parser.mark();
    parser.expect(OpenBrace);
    variants(parser);
    parser.expect(CloseBrace);
    parser.close(start, Form::List);
}

fn variants(parser: &mut Parser<'_>)
    ensures { Parses variants parser.old parser.new }
{
    for _ in 0..MAX_FILE_BYTES {
        if parser.at_list_end(CloseBrace) {
            return;
        }
        variant(parser);
        parser.comma(CloseBrace);
    }
    parser.fail(Error::TooLong);
}

fn variant(parser: &mut Parser<'_>)
    ensures { Parses variant parser.old parser.new }
{
    let start = parser.mark();
    attribute_list(parser);
    parser.token(Identifier);
    fields(parser);
    parser.run(Task::Initializer);
    parser.close(start, Form::Variant);
}
