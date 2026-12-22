// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Erases what a build doesn't use, from a file or from what a macro wrote. It takes two steps:
//!
//! 1. It erases each `cfg`, and each attribute with no meaning, such as `#[allow(..)]`. A `cfg_attr` gives
//!    way to the attributes that it stands for. So the grammar needs no place for any of these.
//! 2. It parses the result, and erases whatever had a false `cfg`. A `#[test]` counts as a `cfg(test)`.
//!    If the text has no antt, this parse skips the other attributes, so what is erased may have any.
//!
//! What is left is parsed afresh. So no later pass knows of conditions, and the parser's theorem covers
//! the tree that those passes see.

mod attribute;
mod find;
mod members;
mod nodes;
mod owners;
mod plan;
mod tables;

use crate::Error;
use crate::conditions::Conditions;
use crate::contracts::Written;
use crate::rs_text::{find_forbidden_in_rs, rs_tokens};
use crate::token::push_one;
use base::Span;
use base::checked::to_u32;
use find::Flat;
use plan::Plan;
use syntax::{Input, Nonterminal, Origin, TokenBuf, TokenKind};

type Errors = Vec<(Span, Error)>;

#[derive(Drop)]
pub struct ErasedFile {
    pub text: String,
    /// Whether a `#![cfg(..)]` leaves out its whole module.
    pub is_left_out: bool,
}

/// It gives `None` if the file doesn't change. Spaces are written over what is erased, so each line keeps
/// its number. `source` is its text, or what [`rs_tokens`] made of that.
pub fn erase_in_file(
    conditions: Conditions<'_>,
    source: Input<'_>,
) -> Result<Option<ErasedFile>, Vec<(Span, Error)>> {
    if !source.is_source()
        && let Some(start) = find_forbidden_in_rs(source.as_str())
    {
        return Err(forbidden_at(start));
    }

    let text = Text {
        input: source,
        nonterminal: Nonterminal::Items,
        is_file: true,
        allows_any: conditions.allows_any,
    };
    match &erase(conditions, text)? {
        // The parser refuses these, but it won't see what is erased.
        Some(_)
            if source.is_source()
                && let Some(start) = syntax::find_forbidden(source.as_str().as_bytes()) => Err(
            forbidden_at(start),
        ),
        Some((erased, is_left_out)) => Ok(Some(ErasedFile {
            text: String::from(erased.input().as_str()),
            is_left_out: *is_left_out,
        })),
        None => Ok(None),
    }
}

fn forbidden_at(start: usize) -> Errors {
    let error = Error::Syntax(syntax::Error::ForbiddenCharacter);
    vec![(Stretch::one(start).span(), error)]
}

pub(crate) fn erase_in_expansion(
    conditions: Conditions<'_>,
    position: Nonterminal,
    written: Written,
) -> Result<Written, Error> {
    if !written.texts.is_empty() && find::may_change(written.input().as_str()) {
        return erase_beside_contracts(conditions, position, written);
    }

    let text = Text {
        input: written.input(),
        nonterminal: position,
        is_file: false,
        allows_any: conditions.allows_any,
    };
    match erase(conditions, text) {
        Ok(Some((erased, _))) => {
            let mut kept = Written::new(erased, written.may_have_contracts);
            kept.own_words = written.own_words.clone();
            Ok(kept)
        }
        Ok(None) => Ok(written),
        Err(errors) => Err(errors.first().ok_or(Error::UnsupportedInput)?.1),
    }
}

/// A copy of a call's arguments with spaces in place of their attributes, if any may be erased.
pub(crate) fn without_attributes(arguments: Input<'_>) -> Option<TokenBuf> {
    if !find::may_change(arguments.as_str()) {
        return None;
    }

    let mut spans = Vec::new();
    for attribute in &find::Flat::new(arguments, false).attributes() {
        spans.push(attribute.span());
    }
    blanked(arguments, &spans).ok()
}

/// This takes only the first step, and writes spaces, so that each antt text keeps its place.
fn erase_beside_contracts(
    conditions: Conditions<'_>,
    position: Nonterminal,
    mut written: Written,
) -> Result<Written, Error> {
    let code = blanked(written.input(), &written.texts)?;
    let text = Text {
        input: code.input(),
        nonterminal: position,
        is_file: false,
        allows_any: conditions.allows_any,
    };
    let plan = Plan::new(conditions, text).map_err(|_| Error::ErasedBesideContract)?;

    let mut spans = Vec::new();
    for edit in &plan.edits {
        if !plan.marks.is_empty() || !matches!(edit.filler, Filler::Nothing) {
            return Err(Error::ErasedBesideContract);
        }
        spans.push(edit.erased.span());
    }
    written.tokens = blanked(written.input(), &spans)?;
    Ok(written)
}

/// A copy with spaces in these spans, which have to be in order.
pub(crate) fn blanked(input: Input<'_>, spans: &[Span]) -> Result<TokenBuf, Error> {
    let (mut out, mut start, failure) = (TokenBuf::new(), 0, Error::UnsupportedInput);
    for &span in spans {
        let erased = input.part(span).ok_or(failure)?;
        out.append(input.between(start, span.start() as usize).ok_or(failure)?);
        out.append(Input::source(&blanks(erased.as_str())));
        start = out.input().as_str().len();
    }
    out.append(input.between(start, input.as_str().len()).ok_or(failure)?);
    Ok(out)
}

/// It also says whether the text is a file that is left out.
fn erase(conditions: Conditions<'_>, text: Text<'_>) -> Result<Option<(TokenBuf, bool)>, Errors> {
    if !find::may_change(text.input.as_str()) {
        return Ok(None);
    }

    let plan = Plan::new(conditions, text)?;
    let (first, positions) = text.edited(&plan.edits).map_err(at_start)?;
    if plan.marks.is_empty() {
        return Ok(Some((first, plan.is_left_out)));
    }

    let reread = text.reread(first);
    let next = text.with(&reread).or_statements();
    let edits = if text.allows_any {
        let flat = match &plan.file {
            Some(before) => before.after(&plan.edits),
            None => Flat::new(next.input, next.is_file),
        };
        owners::edits_past_attributes(next, &flat, &plan.marks, &positions)?
    } else {
        owners::edits(next, &plan.marks, &positions)?
    };
    let (second, _) = next.edited(&edits).map_err(at_start)?;
    Ok(Some((second, false)))
}

pub(crate) fn keeps_attribute(name: &str) -> bool {
    matches!(attribute::role_of(name, "", ""), attribute::Role::Other)
}

fn at_start(error: Error) -> Errors {
    vec![(Span::new(0, 0), error)]
}

#[derive(Clone, Copy)]
struct Text<'a> {
    input: Input<'a>,
    nonterminal: Nonterminal,
    is_file: bool,
    allows_any: bool,
}

impl<'a> Text<'a> {
    /// If so, it can't be read as tokens.
    fn may_have_antt(self) -> bool {
        self.is_file && !self.allows_any
    }

    fn len(self) -> usize {
        self.input.as_str().len()
    }

    fn part(self, part: Stretch) -> Result<Input<'a>, Error> {
        self.between(part.start, part.end)
    }

    fn between(self, start: usize, end: usize) -> Result<Input<'a>, Error> {
        self.input
            .between(start, end)
            .ok_or(Error::UnsupportedInput)
    }

    /// Passes over spaces, comments and the brackets of fragments.
    fn next_token(self, position: usize) -> usize {
        syntax::token_after(self.input.as_str(), position).0
    }

    fn is_inner(self, attribute: Stretch) -> bool {
        self.input.kind_after(attribute.start.saturating_add(1)) == TokenKind::Bang
    }

    /// A file that was read as tokens is read so again, from its edited text.
    fn reread(self, edited: TokenBuf) -> TokenBuf {
        if !self.is_file || self.input.is_source() {
            return edited;
        }
        let text = edited.input().as_str();
        match rs_tokens(text) {
            Some(tokens) => tokens,
            None => Input::source(text).surrounded("", ""),
        }
    }

    fn with<'b>(self, edited: &'b TokenBuf) -> Text<'b> {
        let input = edited.input();
        Text {
            input: if self.is_file && self.input.is_source() {
                Input::source(input.as_str())
            } else {
                input
            },
            nonterminal: self.nonterminal,
            is_file: self.is_file,
            allows_any: self.allows_any,
        }
    }

    /// In place of an expression there may be several blocks, until all but one are erased.
    fn or_statements(self) -> Self {
        let is_several = self.nonterminal == Nonterminal::Expression && !is_expression(self.input);
        Text {
            input: self.input,
            nonterminal: if is_several {
                Nonterminal::Statements
            } else {
                self.nonterminal
            },
            is_file: self.is_file,
            allows_any: self.allows_any,
        }
    }

    /// The edits have to be in order. This also gives where each one is in the result.
    fn edited(self, edits: &[Edit]) -> Result<(TokenBuf, Vec<usize>), Error> {
        let (mut out, mut positions, mut start) = (TokenBuf::new(), Vec::new(), 0);
        for &edit in edits {
            out.append(self.between(start, edit.erased.start)?);
            positions.push(out.input().as_str().len());
            self.replace(edit, &mut out)?;
            start = edit.erased.end;
        }
        out.append(self.between(start, self.len())?);
        Ok((out, positions))
    }

    fn replace(self, edit: Edit, out: &mut TokenBuf) -> Result<(), Error> {
        if self.is_file {
            out.append(Input::source(&blanks(self.part(edit.erased)?.as_str())));
        }
        if let Filler::Between { is_inner } = edit.filler {
            push_one("]", Origin::Source, out)?;
            push_one("#", Origin::Source, out)?;
            if is_inner {
                push_one("!", Origin::Source, out)?;
            }
            push_one("[", Origin::Source, out)?;
        }
        Ok(())
    }
}

fn is_expression(input: Input<'_>) -> bool {
    match &syntax::parse_piece(Nonterminal::Expression, input) {
        Ok(piece) => input.kind_after(piece.end() as usize) == TokenKind::End,
        Err(_) => false,
    }
}

fn blanks(erased: &str) -> String {
    let mut text = String::with_capacity(erased.len());
    for &byte in erased.as_bytes() {
        text.push(if byte == b'\n' { '\n' } else { ' ' });
    }
    text
}

/// Some bytes of a text, or some tokens of a list.
#[derive(Clone, Copy)]
struct Stretch {
    start: usize,
    end: usize,
}

impl Stretch {
    fn one(start: usize) -> Self {
        Stretch {
            start,
            end: start.saturating_add(1),
        }
    }

    fn shifted(self, origin: usize) -> Self {
        Stretch {
            start: origin.saturating_add(self.start),
            end: origin.saturating_add(self.end),
        }
    }

    fn span(self) -> Span {
        Span::new(
            to_u32(self.start),
            to_u32(self.end.saturating_sub(self.start)),
        )
    }
}

#[derive(Clone, Copy)]
struct Edit {
    erased: Stretch,
    filler: Filler,
}

impl Edit {
    fn erasing(erased: Stretch) -> Self {
        Edit {
            erased,
            filler: Filler::Nothing,
        }
    }
}

/// What takes the place of some erased text.
#[derive(Clone, Copy)]
enum Filler {
    Nothing,
    /// The end of one attribute and the start of another.
    Between { is_inner: bool },
}

impl Filler {
    /// Each is one byte long.
    fn kinds(self) -> &'static [TokenKind] {
        use TokenKind::{Bang, CloseBracket, OpenBracket, Pound};
        match self {
            Filler::Nothing => &[],
            Filler::Between { is_inner: false } => &[CloseBracket, Pound, OpenBracket],
            Filler::Between { is_inner: true } => &[CloseBracket, Pound, Bang, OpenBracket],
        }
    }
}
