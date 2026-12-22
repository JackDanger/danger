// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where the tokens of an expansion were written. Messages, panics and `line!` depend on this.
//!
//! Tokens come from *texts*: the item, and a macro's rules once for each call. Each byte of a text has
//! a [`Trace`], and a token has that of its first byte. Another crate's macro has no text here, so all
//! that it writes has one trace, which stands for its call.

use crate::token::{Placed, closer_of, is_closer};
use base::{ItemId, Span, hash_with};
use syntax::{Input, Kind, Trace};

/// Identifies a `macro_rules!` in the crate's source, wherever an edit moves it in its file.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Home {
    file: ItemId,
    name: ItemId,
    rules: u64,
}

impl Home {
    pub fn new(file: ItemId, name: &str, rules: Input<'_>) -> Self {
        Home {
            file,
            name: file.child(name),
            rules: hash_with(file.to_bits(), rules.as_str().as_bytes()),
        }
    }

    pub fn is_of(self, name: &str, rules: Input<'_>) -> bool {
        self.name == self.file.child(name) && self == Home::new(self.file, name, rules)
    }

    pub fn file(self) -> ItemId {
        self.file
    }
}

/// Where a part of an expansion came from.
#[derive(Drop)]
pub struct Traced {
    /// What the item has for it: the part itself, or else a call.
    pub in_item: Span,
    /// Where this crate's macros have it, and then each call that led to it. These count from the start
    /// of the rules.
    pub in_rules: Vec<(Home, Span)>,
}

impl Traced {
    pub(crate) fn only(in_item: Span) -> Self {
        Traced {
            in_item,
            in_rules: Vec::new(),
        }
    }
}

/// The first trace of the item.
const ITEM: Trace = 1;

/// The trace of the item's byte at this position.
fn in_item(position: usize) -> Trace {
    ITEM.saturating_add(clamped(position))
}

/// A span of the text that has this first trace.
#[derive(Clone, Copy)]
struct Spot {
    text: Trace,
    span: Span,
}

impl Spot {
    /// Of two texts, the later has put the other's tokens among its own.
    fn join(self, other: Spot) -> Spot {
        if self.text != other.text {
            return if self.text > other.text { self } else { other };
        }
        let start = self.span.start().min(other.span.start());
        Spot {
            text: self.text,
            span: from_to(start, end_of(self.span).max(end_of(other.span))),
        }
    }
}

/// What some consecutive traces are for.
#[derive(Clone, Copy)]
enum Run {
    Rules { home: Home, call: Trace },
    /// One trace, which stands for all of a spot.
    Whole(Spot),
    /// One trace, for a name that was put in place of a rule's `variable`. It stands for the name as it was
    /// `written`, but a call that starts with it starts at the variable.
    Name { written: Trace, variable: Trace },
}

/// Gives traces to what is copied from a text.
#[derive(Clone, Copy)]
pub(crate) enum Stamp {
    ByPosition(Trace),
    Fixed(Trace),
}

impl Stamp {
    /// For the item from `start` on.
    pub(crate) fn in_item(start: usize) -> Self {
        Stamp::ByPosition(in_item(start))
    }

    pub(crate) fn at(self, position: usize) -> Trace {
        match self {
            Stamp::ByPosition(first) => first.saturating_add(clamped(position)),
            Stamp::Fixed(trace) => trace,
        }
    }
}

#[derive(Clone, Drop)]
pub(crate) struct Traces {
    /// Those after the item's, in order, each with its first trace.
    runs: Vec<(Trace, Run)>,
    /// No trace from this one on means anything.
    next: Trace,
}

impl Traces {
    pub(crate) fn new(item_len: usize) -> Self {
        Traces {
            runs: Vec::new(),
            next: in_item(item_len),
        }
    }

    /// For one call of a macro whose rules have `len` bytes.
    pub(crate) fn stamp(&mut self, home: Option<Home>, len: usize, call: Trace) -> Stamp {
        match home {
            Some(home) => Stamp::ByPosition(self.add(Run::Rules { home, call }, len)),
            None => Stamp::Fixed(call),
        }
    }

    /// A trace that stands for a span of the item.
    pub(crate) fn for_span(&mut self, span: Span) -> Trace {
        self.add(Run::Whole(Spot { text: ITEM, span }), 1)
    }

    /// A trace for a name that is put in place of a rule's variable.
    pub(crate) fn for_name(&mut self, name: Trace, variable: Trace) -> Trace {
        let written = self.as_written(name);
        self.add(Run::Name { written, variable }, 1)
    }

    /// A trace that stands for a call in what a macro wrote.
    pub(crate) fn for_call(&mut self, call: Input<'_>) -> Trace {
        self.for_spot(self.spot_of_call(call))
    }

    /// A trace that stands for all from one token to another, which has `last_len` bytes.
    pub(crate) fn for_tokens(&mut self, first: Trace, last: Trace, last_len: usize) -> Trace {
        self.for_spot(self.spot_between(first, last, last_len))
    }

    fn for_spot(&mut self, spot: Option<Spot>) -> Trace {
        match spot {
            Some(whole) => self.add(Run::Whole(whole), 1),
            None => 0,
        }
    }

    fn add(&mut self, run: Run, count: usize) -> Trace {
        let first = self.next;
        self.runs.push((first, run));
        self.next = first.saturating_add(clamped(count));
        first
    }

    /// An empty span goes by the token that follows it.
    pub(crate) fn find(&self, expansion: Input<'_>, span: Span) -> Option<Traced> {
        if span.len() == 0 {
            return self.find_token(expansion.trace_at(span.start() as usize));
        }
        let whole = with_lone_brackets(span, &expansion.part(span)?.tokens()?);
        let tokens = expansion.part(whole)?.tokens()?;
        self.follow_calls(self.spot_of_all(&tokens)?)
    }

    pub(crate) fn find_token(&self, trace: Trace) -> Option<Traced> {
        self.follow_calls(self.spot(trace, 0)?)
    }

    pub(crate) fn find_call(&self, expansion: Input<'_>, call: Span) -> Option<Traced> {
        self.follow_calls(self.spot_of_call(expansion.part(call)?)?)
    }

    /// A call is in an earlier text than what it writes, so this ends.
    fn follow_calls(&self, mut spot: Spot) -> Option<Traced> {
        let mut in_rules = Vec::new();
        while let Some((_, Run::Rules { home, call })) = self.run_of(spot.text) {
            if !in_rules.contains(&(home, spot.span)) {
                in_rules.push((home, spot.span));
            }
            spot = self.spot(call, 0)?;
        }
        Some(Traced {
            in_item: spot.span,
            in_rules,
        })
    }

    /// What is in brackets doesn't count, unless they are a fragment's and nothing is outside them.
    fn spot_of_all(&self, tokens: &[Placed]) -> Option<Spot> {
        let skipped = enclosing_fragments(tokens);
        let (mut all, mut depth): (Option<Spot>, usize) = (None, 0);
        for (_, token) in tokens.get(skipped..tokens.len().saturating_sub(skipped))? {
            let before = depth;
            depth = depth_after(before, token.kind());
            if before.min(depth) == 0
                && let Some(spot) = self.spot(token.trace(), token.spelling().len())
            {
                all = Some(all.unwrap_or(spot).join(spot));
            }
        }
        all
    }

    /// Only its first token and its closing bracket count.
    fn spot_of_call(&self, call: Input<'_>) -> Option<Spot> {
        let first = match self.run_of(call.trace_at(0)) {
            Some((_, Run::Name { variable, .. })) => variable,
            _ => call.trace_at(0),
        };
        let closer = call.trace_at(call.as_str().len().saturating_sub(1));
        self.spot_between(first, closer, 1)
    }

    fn spot_between(&self, first: Trace, last: Trace, last_len: usize) -> Option<Spot> {
        match (self.spot(first, 0), self.spot(last, last_len)) {
            (Some(start), Some(end)) => Some(start.join(end)),
            (start, end) => start.or(end),
        }
    }

    /// For a token of `len` bytes.
    fn spot(&self, token: Trace, len: usize) -> Option<Spot> {
        if token >= self.next {
            return None;
        }
        let trace = self.as_written(token);
        let text = match self.run_of(trace) {
            Some((_, Run::Whole(spot))) => return Some(spot),
            Some((first, _)) => first,
            None => ITEM,
        };
        let span = Span::new(trace.checked_sub(text)?, clamped(len));
        Some(Spot { text, span })
    }

    fn as_written(&self, token: Trace) -> Trace {
        match self.run_of(token) {
            Some((_, Run::Name { written, .. })) => written,
            _ => token,
        }
    }

    fn run_of(&self, trace: Trace) -> Option<(Trace, Run)> {
        let count = self.runs.partition_point(|run| run.0 <= trace);
        self.runs.get(count.checked_sub(1)?).copied()
    }
}

/// A span leaves out the brackets at its ends that the grammar doesn't see. Each takes one byte.
fn with_lone_brackets(span: Span, tokens: &[Placed]) -> Span {
    let (mut before, mut after) = (0u32, 0u32);
    for (_, token) in tokens {
        match token.kind() {
            Kind::Open(_) => after = after.saturating_add(1),
            Kind::Close if after == 0 => before = before.saturating_add(1),
            Kind::Close => after = after.saturating_sub(1),
            Kind::Plain(_) => {}
        }
    }
    from_to(
        span.start().saturating_sub(before),
        end_of(span).saturating_add(after),
    )
}

/// How many fragments have all the other tokens in their brackets.
fn enclosing_fragments(tokens: &[Placed]) -> usize {
    let (mut depth, mut least, mut count) = (0usize, usize::MAX, None);
    for (_, token) in tokens {
        let kind = token.kind();
        if count.is_some() || !matches!(kind, Kind::Open(_)) {
            least = least.min(depth);
            if kind != Kind::Close {
                count = Some(least);
            }
        }
        depth = depth_after(depth, kind);
    }
    count.unwrap_or(0)
}

fn depth_after(depth: usize, kind: Kind) -> usize {
    if is_closer(kind) {
        depth.saturating_sub(1)
    } else {
        depth.saturating_add(closer_of(kind).is_some() as usize)
    }
}

fn clamped(count: usize) -> u32 {
    u32::try_from(count).unwrap_or(u32::MAX)
}

pub(crate) fn from_to(start: u32, end: u32) -> Span {
    Span::new(start, end.saturating_sub(start))
}

pub(crate) fn end_of(span: Span) -> u32 {
    span.start().saturating_add(span.len())
}
