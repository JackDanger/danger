// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the parser reads: source text, and the tokens that macros wrote into it.

ghost { from Rattle.limits.specs.TheConstants use MAX_FILE_BYTES };
ghost {
  from Rattle.syntax.specs.Input use
    KeepsToken, Piece, close_piece, close_pieces, drop_bytes, from_source, joined, past, prepend,
    size
};
ghost {
  from Rattle.syntax.specs.Internal.Entries use
    CanClose, IsBuffer, IsClosing, IsIndexOf, IsPieceAt, entry_at, is_laid, is_spelling, lay,
    part_of, seen, start_at
};
ghost { from Rattle.syntax.specs.Positions use starts_char };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLemmas.Lists use get_or_zero as slice_index, slice as slice_range };
ghost { from RattleLemmas.Options use IfSome };
ghost { from std.Option use get_or as unwrap_or };

mod listing;
pub(crate) mod pieces;

use crate::scan;
use crate::token::TokenKind;
use crate::tokens::{Bracket, Facts, Fragment, Kind, Origin, Token, Trace};
use base::Span;
use std::marker::Model;

/// A token, or a stretch of source text.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Entry {
    token: Option<Facts>,
    /// It starts where the one before it ends.
    end: usize,
}

/// Tokens, between stretches of source text. Only source text has antt in it, so tokens never have to.
#[derive(Drop)]
pub struct TokenBuf {
    /// The entries' texts, with nothing between them. Spans point into this.
    text: String,
    entries: Vec<Entry>,
    ghost invariant: {
        IsBuffer entries (text)
    },
}

impl Model for TokenBuf {
    ghost Value = { List Piece };

    ghost TokenBuf = {
        λ text entries. lay 0 entries 0 (text)
    };
}

impl TokenBuf {
    ghost { from Rattle.syntax.specs.Internal.Cursor use input_of };

    #[inline]
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        TokenBuf {
            text: String::with_capacity(64),
            entries: Vec::with_capacity(16),
        }
    }

    #[inline]
    pub fn push(&mut self, token: &Token)
        ensures pieces {
            self.new ≡ self.old ++ prepend (seen (Some token.now.facts)) token.now.spelling []
        }
        ensures keeps { KeepsToken self.old self.new }
    {
        self.push_entry(Some(token.facts), token.spelling());
    }

    #[inline]
    pub fn push_with(&mut self, token: &Token, origin: Origin, is_joint: bool)
        ensures pieces {
            self.new ≡ self.old ++ prepend (seen (Some token.now.facts)) token.now.spelling []
        }
        ensures keeps { KeepsToken self.old self.new }
    {
        self.push_entry(
            Some(Facts {
                origin,
                is_joint,
                ..token.facts
            }),
            token.spelling(),
        );
    }

    #[inline(always)]
    pub fn push_traced(&mut self, token: &Token, origin: Origin, is_joint: bool, trace: Trace)
        ensures {
            self.new ≡ self.old ++ prepend (seen (Some token.now.facts)) token.now.spelling []
        }
    {
        self.push_entry(
            Some(Facts {
                origin,
                is_joint,
                trace,
                ..token.facts
            }),
            token.spelling(),
        );
    }

    /// Positions in the input keep their distances.
    pub fn append(&mut self, input: Input<'_>)
        ensures pieces { self.new ≡ self.old ++ input_of input }
        ensures keeps { KeepsToken self.old self.new }
    {
        input.add_entries(self.text.as_str(), &mut self.entries);
        self.text.push_str(input.text);
    }

    #[inline(always)]
    fn push_entry(&mut self, token: Option<Facts>, text: &str)
        requires { is_spelling (seen token) text.now ≡ true }
        ensures { self.new ≡ self.old ++ prepend (seen token) text.now [] }
    {
        self.text.push_str(text);
        self.entries.push(Entry {
            token,
            end: self.text.len(),
        });
    }

    #[inline]
    pub fn input(&self) -> Input<'_>
        ensures { input_of result ≡ self.now }
    {
        Input::new(self.text.as_str(), &self.entries, 0)
    }

    /// Its bytes, and one more for each token.
    #[inline]
    pub fn weight(&self) -> usize {
        self.text.len().saturating_add(self.entries.len())
    }

    pub(crate) fn into_parts(self) -> (String, Vec<Entry>)
        ensures pieces { lay 0 result.1 0 (result.0) ≡ self }
        ensures laid { is_laid result.1 0 (result.0) ≡ true }
        ensures len { size self ≡ length (result.0) }
    {
        let TokenBuf { text, entries } = self;
        (text, entries)
    }
}

/// A part of a source file or of a [`TokenBuf`]. Positions count bytes from its start. What it has of a
/// token that it cuts is source text.
#[derive(Clone, Copy)]
pub struct Input<'a> {
    text: &'a str,
    /// Those of the whole buffer, in which the text starts at `offset`. A file has none.
    all: &'a [Entry],
    offset: usize,
    ghost is_sound: { is_laid all.now offset text.now ≡ true },
}

/// The first piece of what follows a position.
#[derive(Clone, Copy)]
struct Front {
    token: Option<Facts>,
    end: usize,
    /// Where to look for the one after it.
    next: usize,
}

impl Front {
    /// It is `None` if the grammar reads the piece as source text.
    #[inline]
    fn seen(self) -> Option<TokenKind>
        ensures { result ≡ seen self.token }
    {
        match self.token {
            Some(facts) => facts.seen(),
            None => None,
        }
    }
}

/// The next token that the grammar sees.
#[derive(Clone, Copy)]
pub(crate) struct Next {
    pub(crate) kind: TokenKind,
    pub(crate) start: usize,
    pub(crate) end: usize,
    /// Where its piece ends, and where to look for the one after that.
    pub(crate) limit: usize,
    pub(crate) index: usize,
}

// Parts
impl<'a> Input<'a> {
    ghost { from Rattle.syntax.specs.Internal.Cursor use IsEdge, input_of };
    ghost { from Rattle.syntax.specs.Positions use IsPartAt, is_edge };

    #[inline]
    pub fn source(text: &'a str) -> Self
        ensures { (input_of result ≡ from_source text.now) × (result.text.now ≡ text.now) }
    {
        Input::new(text, &[], 0)
    }

    #[inline]
    pub(crate) fn new(text: &'a str, all: &'a [Entry], offset: usize) -> Self
        requires { is_laid all.now offset text.now ≡ true }
        ensures { (input_of result ≡ lay 0 all.now offset text.now) × (result.text.now ≡ text.now) }
    {
        Input { text, all, offset }
    }

    /// The texts of its pieces, joined. Nothing separates the tokens in this, so it can't be parsed.
    #[inline]
    pub fn as_str(self) -> &'a str
        ensures {
            (result.now ≡ self.text.now)
            × (size (input_of self) ≡ length result.now)
            × (joined (input_of self) ≡ result.now)
        }
    {
        self.text
    }

    /// The text of each token, and of each stretch of source.
    pub fn texts(self) -> Vec<&'a str> {
        let (mut texts, mut position, mut index) = (Vec::new(), 0, 0);
        while position < self.text.len() {
            let front = self.front(position, index);
            texts.extend(self.text.get(position..front.end));
            (position, index) = (front.end, front.next);
        }
        texts
    }

    /// Whether it is a part of a file.
    #[inline]
    pub fn is_source(self) -> bool
        ensures { result ≡ true → input_of self ≡ from_source self.text.now }
    {
        self.all.is_empty()
    }

    pub fn between(self, start: usize, end: usize) -> Option<Input<'a>>
        ensures {
            let text = self.text.now in
            start ≤ end
            → is_edge text start ≡ true
            → is_edge text end ≡ true
            → (is_some result ≡ true) × IfSome result (λ part. IsPartAt text start part.text.now)
        }
    {
        // This shows that it is UTF-8.
        self.text.as_bytes();

        Some(self.part_spelled(start, self.as_str().get(start..end)?))
    }

    pub fn part(self, span: Span) -> Option<Input<'a>> {
        self.between(
            span.start() as usize,
            span.start() as usize + span.len() as usize,
        )
    }

    #[inline]
    pub(crate) fn cut(self, start: usize, end: usize) -> Input<'a>
        requires { (start ≤ end) × IsEdge self.text.now start × IsEdge self.text.now end }
        ensures { result.text.now ≡ slice_range self.text.now start end }
    {
        self.part_spelled(start, scan::part(self.text, start, end))
    }

    /// For a node's span.
    pub(crate) fn piece(self, span: Span) -> Input<'a>
        requires { IsEdge self.text.now span.start × IsEdge self.text.now (span.start + span.len) }
        ensures { length result.text.now ≤ span.len }
    {
        let start = span.start() as usize;
        self.cut(start, start + span.len() as usize)
    }

    /// For a part whose spelling the caller has already.
    #[inline]
    pub(crate) fn part_spelled(self, start: usize, text: &'a str) -> Input<'a>
        requires within { start ≤ length self.text.now }
        requires part { take (length text.now) (drop start self.text.now) ≡ text.now }
        ensures {
            (input_of result ≡ part_of (input_of self) start (length text.now))
            × (result.text.now ≡ text.now)
        }
    {
        Input::new(text, self.all, self.offset + start)
    }

    pub(crate) fn entries_and_offset(self) -> (&'a [Entry], usize)
        ensures pieces { lay 0 result.0.now result.1 self.text.now ≡ input_of self }
        ensures laid { is_laid result.0.now result.1 self.text.now ≡ true }
    {
        (self.all, self.offset)
    }

    /// A copy with source text around it.
    pub fn surrounded(self, before: &str, after: &str) -> TokenBuf {
        let mut copy = TokenBuf::new();
        copy.append(Input::source(before));
        copy.append(self);
        copy.append(Input::source(after));
        copy
    }
}

// Reading
impl Input<'_> {
    ghost { from Rattle.syntax.specs.Internal.Cursor use Follows, HasEdges, IsNext, input_of };
    ghost { from Rattle.syntax.specs.Positions use is_edge };

    /// `guess` only saves a search.
    #[inline(always)]
    fn front(self, position: usize, guess: usize) -> Front
        requires { position < length self.text.now }
        ensures piece {
            IsPieceAt
              (input_of self)
              self.text.now
              (seen result.token)
              position result.end
        }
        ensures edge { starts_char (slice_index self.text.now result.end) ≡ true }
    {
        let (start, len) = (self.offset + position, self.text.len());
        let index = self.index_at(start, guess);
        if index == self.all.len() || self.entry(index).end - self.offset > len {
            return Front {
                token: None,
                end: len,
                next: index,
            };
        }

        let entry = self.entry(index);
        Front {
            token: if self.start_of(index) == start {
                entry.token
            } else {
                None
            },
            end: entry.end - self.offset,
            next: index + 1,
        }
    }

    /// The token that follows the first `len` bytes of `next`.
    #[inline(always)]
    pub(crate) fn next_after(&self, next: Next, len: usize) -> Next
        requires is_next { IsNext (input_of self.now) self.now.text.now next }
        requires within { next.start + len ≤ length self.now.text.now }
        ensures follows { Follows (input_of self.now) self.now.text.now (next.start + len) result }
        ensures edges {
            HasEdges self.now.text.now next
            → is_edge self.now.text.now (next.start + len) ≡ true
            → HasEdges self.now.text.now result
        }
    {
        // In a file, the piece goes on after all but the last token.
        let position = next.start + len;
        if len > 0
            && position < next.limit
            && let Some(found) = self.next_in_source(position, next.limit, next.index)
        {
            return found;
        }
        self.next_from(position, next.index)
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn next_from(&self, first: usize, guess: usize) -> Next
        requires { first ≤ length self.now.text.now }
        ensures follows { Follows (input_of self.now) self.now.text.now first result }
        ensures edges { is_edge self.now.text.now first ≡ true → HasEdges self.now.text.now result }
    {
        let len = self.text.len();
        let (mut position, mut index) = (first, guess);
        while position < len {
            let front = self.front(position, index);
            let limit = front.end;
            index = front.next;
            if let Some(kind) = front.seen() {
                return Next {
                    kind,
                    start: position,
                    end: limit,
                    limit,
                    index,
                };
            }

            if let Some(found) = self.next_in_source(position, limit, index) {
                return found;
            }
            position = limit;
        }
        Next {
            kind: TokenKind::End,
            start: len,
            end: len,
            limit: len,
            index,
        }
    }

    /// It is `None` if there is only trivia up to `limit`.
    #[inline(always)]
    fn next_in_source(&self, position: usize, limit: usize, index: usize) -> Option<Next>
        requires { IsPieceAt (input_of self.now) self.now.text.now None position limit }
        ensures found { IfSome result (Follows (input_of self.now) self.now.text.now position) }
        ensures edges {
            is_edge self.now.text.now position ≡ true
            → is_edge self.now.text.now limit ≡ true
            → IfSome result (HasEdges self.now.text.now)
        }
        ensures none {
            is_some result ≡ false
            → past position (input_of self.now) ≡ past limit (input_of self.now)
        }
    {
        let source = &self.as_str().as_bytes()[position..limit];
        let skipped = scan::trivia_len(source);
        if skipped == source.len() {
            return None;
        }

        let (kind, len) = scan::token(&source[skipped..]);
        let start = position + skipped;
        Some(Next {
            kind,
            start,
            end: start + len,
            limit,
            index,
        })
    }

    /// The length from the bracket at `start` to the one that closes it.
    pub(crate) fn closed_len(self, start: usize, guess: usize, only_braces: bool) -> Option<usize>
        requires { (start ≤ length self.text.now) × (length self.text.now ≤ MAX_FILE_BYTES) }
        ensures len {
            result ≡ close_pieces only_braces 1 1 (drop_bytes (start + 1) (input_of self))
        }
        ensures within { start + unwrap_or result 0 ≤ length self.text.now }
    {
        let bytes = self.as_str().as_bytes();
        let (mut position, mut index, mut depth) = (start + 1, guess, 1usize);
        while position < bytes.len() {
            let front = self.front(position, index);
            match close_piece(
                front.seen(),
                only_braces,
                depth,
                &bytes[position..front.end],
            ) {
                Ok(len) => return Some(position - start + len),
                Err(left) => depth = left,
            }
            (position, index) = (front.end, front.next);
        }
        None
    }

    /// Adds its entries to those of a buffer with this text.
    fn add_entries(self, before: &str, entries: &mut Vec<Entry>)
        requires { IsBuffer entries.old before.now }
        ensures buffer { IsBuffer entries.new (before.now ++ self.text.now) }
        ensures pieces {
            lay 0 entries.new 0 (before.now ++ self.text.now)
            ≡ lay 0 entries.old 0 before.now ++ input_of self
        }
    {
        // This shows that it is UTF-8.
        self.text.as_bytes();

        let (text, mut position, mut index) = (self.as_str(), 0, 0);
        entries.reserve(self.usual_entries(text.len()));
        while position < text.len() {
            let front = self.front(position, index);
            entries.push(Entry {
                token: front.token,
                end: before.len() + front.end,
            });
            (position, index) = (front.end, front.next);
        }
    }

    /// A guess for so many of its bytes.
    fn usual_entries(self, bytes: usize) -> usize {
        (bytes / 3).min(self.all.len())
    }

    /// The kind of the next token that the grammar sees.
    pub fn kind_after(self, position: usize) -> TokenKind {
        self.next_from(position.min(self.text.len()), 0).kind
    }

    /// The index of the entry that has this position of the buffer.
    #[inline]
    fn index_at(self, position: usize, guess: usize) -> usize
        ensures { IsIndexOf self.all.now position result }
    {
        if guess < self.all.len()
            && self.start_of(guess) <= position
            && position < self.entry(guess).end
        {
            return guess;
        }

        let (mut low, mut high, near) = (0, self.all.len(), self.likely_index(position));
        while low < high {
            let middle = probe(low, high, near);
            if self.entry(middle).end <= position {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        low
    }

    /// Where it would be if all entries had the same length.
    fn likely_index(self, position: usize) -> usize {
        match self.all.last() {
            Some(last) => position.saturating_mul(self.all.len()) / last.end.max(1),
            None => 0,
        }
    }

    #[inline]
    fn entry(self, index: usize) -> Entry
        requires { index < length self.all.now }
        ensures { result ≡ entry_at self.all.now index }
    {
        self.all[index]
    }

    #[inline]
    fn start_of(self, index: usize) -> usize
        requires { index < length self.all.now }
        ensures { result ≡ start_at 0 self.all.now index }
    {
        if index == 0 {
            0
        } else {
            self.entry(index - 1).end
        }
    }
}

/// How far from its likely index an entry is looked for first.
const NEARBY_ENTRIES: usize = 16;

/// Where to cut a range of entries: before `near`, after it, and then in the middle.
#[inline(always)]
fn probe(low: usize, high: usize, near: usize) -> usize
    requires { low < high }
    ensures { (low ≤ result) × (result < high) }
{
    let (before, after) = (
        near.saturating_sub(NEARBY_ENTRIES),
        near.saturating_add(NEARBY_ENTRIES),
    );
    if low < before && before < high {
        before
    } else if low <= after && after < high - 1 {
        after
    } else {
        low + (high - low) / 2
    }
}

/// In source text, `only_braces` leaves out the other brackets. Among tokens all of them count.
fn close_piece(
    kind: Option<TokenKind>,
    only_braces: bool,
    depth: usize,
    text: &[u8],
) -> Result<usize, usize>
    requires { CanClose depth text.now × (0 < length text.now) }
    ensures outcome { result ≡ close_piece kind only_braces depth text.now }
    ensures bounds { IsClosing depth text.now result }
{
    match kind {
        None if only_braces => scan::close_braces(text, depth),
        None => scan::close_brackets(text, depth),
        Some(kind) if kind.opens() => Err(depth + 1),
        Some(kind) if !kind.closes() => Err(depth),
        Some(_) if depth == 1 => Ok(text.len()),
        Some(_) => Err(depth - 1),
    }
}

// What the grammar doesn't see
impl Input<'_> {
    pub fn is_same(self, other: Input<'_>) -> bool {
        if self.text != other.text {
            return false;
        }

        let (mut position, mut indices) = (0, (0, 0));
        while position < self.text.len() {
            let (this, that) = (
                self.front(position, indices.0),
                other.front(position, indices.1),
            );
            if this.end != that.end || this.token != that.token {
                return false;
            }
            (position, indices) = (this.end, (this.next, that.next));
        }
        true
    }

    /// The origin of the name that starts here.
    #[inline]
    pub fn origin_at(self, position: u32) -> Origin {
        if self.is_source() {
            return Origin::Source;
        }
        match self.facts(self.index_of(position as usize)) {
            Some(facts) => facts.origin,
            None => Origin::Source,
        }
    }

    /// The trace of the token that has this position.
    pub fn trace_at(self, position: usize) -> Trace {
        match self.facts(self.index_of(position)) {
            Some(facts) => facts.trace,
            None => 0,
        }
    }

    /// Where it starts in an input that it is a part of.
    pub fn start_in(self, whole: Input<'_>) -> usize {
        self.offset.saturating_sub(whole.offset)
    }

    /// The fragment that the token which starts here is the whole of.
    pub fn fragment_at(self, position: u32) -> Option<Fragment> {
        let index = self.index_of(position as usize);
        match (
            self.facts(index.checked_sub(1)?)?.kind,
            self.facts(index.checked_add(1)?)?.kind,
        ) {
            (Kind::Open(fragment), Kind::Close) => Some(fragment),
            _ => None,
        }
    }

    /// About how many bytes it takes.
    pub fn size(self) -> usize {
        let entries = self.entries().len().saturating_mul(limits::BYTES_PER_TOKEN);
        self.text.len().saturating_add(entries)
    }

    /// The largest mark of its tokens, or 0.
    pub fn last_mark(self) -> u32 {
        let mut last = 0;
        for entry in self.entries() {
            if let Some(facts) = entry.token {
                last = facts.origin.mark().max(last);
            }
        }
        last
    }

    pub fn has_local_origin(self) -> bool {
        for entry in self.entries() {
            if matches!(entry.token, Some(facts) if matches!(facts.origin, Origin::Local { .. })) {
                return true;
            }
        }
        false
    }

    /// Whether the grammar could take what follows a `$s:stmt` for more of it. An item or a block shows its end.
    pub fn runs_on_after_statement(self) -> bool {
        use TokenKind::{
            Bang, CloseBrace, CloseBracket, CloseParen, ColonColon, Comma, Crate, FatArrow, Identifier,
            Let, OpenBrace, OpenBracket, OpenParen, SelfValue, Semicolon, Super,
        };

        let (mut are_open_ended, mut before, mut has_ended) = (Vec::new(), Kind::Close, false);
        // Whether the statement so far may be a macro's name.
        let mut is_name = false;
        for entry in self.entries() {
            let Some(facts) = entry.token else {
                if has_ended {
                    return true;
                }
                continue;
            };
            match facts.kind {
                Kind::Close => has_ended |= are_open_ended.pop().unwrap_or(false),
                Kind::Plain(
                    CloseBrace | CloseBracket | CloseParen | Comma | FatArrow | Semicolon,
                ) => has_ended = false,
                _ if has_ended => return true,
                Kind::Open(fragment) => are_open_ended.push(
                    fragment == Fragment::Stmt && facts.bracket == Bracket::Expression,
                ),
                Kind::Plain(Let) if before == Kind::Open(Fragment::Stmt) => {
                    are_open_ended.pop();
                    are_open_ended.push(true);
                }
                Kind::Plain(OpenBrace | OpenBracket | OpenParen)
                    if is_name && before == Kind::Plain(Bang) => {
                    are_open_ended.pop();
                    are_open_ended.push(true);
                }
                Kind::Plain(_) => {}
            }
            is_name = facts.kind == Kind::Open(Fragment::Stmt)
                || is_name
                    && matches!(
                        facts.kind,
                        Kind::Plain(Bang | ColonColon | Crate | Identifier | SelfValue | Super)
                            | Kind::Open(Fragment::Path)
                            | Kind::Close
                    );
            before = facts.kind;
        }
        false
    }

    /// Whether a fragment ends here, with a bracket that the grammar doesn't see.
    pub fn starts_with_unseen_end(self) -> bool {
        matches!(
            self.entries().first(),
            Some(Entry { token: Some(it), .. })
                if it.kind == Kind::Close && it.bracket == Bracket::Unseen
        )
    }

    #[inline]
    fn facts(self, index: usize) -> Option<Facts> {
        self.all.get(index)?.token
    }

    /// Those that end in it.
    fn entries(&self) -> &[Entry] {
        let end = self.index_of(self.text.len()).min(self.all.len());
        &self.all[self.index_of(0).min(end)..end]
    }

    #[inline(always)]
    fn index_of(self, position: usize) -> usize {
        self.index_at(self.offset.saturating_add(position), 0)
    }
}
