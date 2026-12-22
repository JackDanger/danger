// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The header of a file: the run of `use`, `from`, `mod` and `module` lines that it begins with, the first three perhaps marked `pub` or `unfoldable` (docs/packaging.md §1.1).
//!
//! The lexer has to read it, since the syntax that the `use` lines bring ([`SyntaxImport`]) says how the rest of the file is cut into tokens, and a syntax's name is one token.
//! It reads a line's tree by the parser's own function ([`use_tree::read`]), which takes each token from the lexer as it comes to it. What does not fit ends the header, and is the parser's to refuse.
//! Where a line of the header must go on no syntax is in force, so `⟦◌⟧` is a name there.

use super::*;
use crate::matter::parse::Wanted;
use crate::parse::use_tree::{self, Next, Source, Until};

/// The lexer as a [`Source`]: it reads a token when the grammar asks for it.
struct Pulled<'l, 's> {
    lx: &'l mut Lexer<'s>,
    /// how many of the lexer's tokens have been taken: what it has read beyond them has only been looked at
    taken: usize,
    /// what the lexer refused; nothing is read after it
    refused: Option<SyntaxError>,
    /// the place of the first token that stands on a line of the header and does not fit there
    slip: Option<usize>,
    /// of the named block whose lines are being read: where it begins, and their column
    in_a_block: Option<(usize, u32)>,
    /// the last token of the last line whose arguments have no parentheses round them, which only the parser can judge
    unjudged: Option<usize>,
    /// where the `use` or `from` line in hand begins; none in a host's text, which has no layout
    column: Option<u32>,
}

/// The next token does not fit, or could not be read.
struct Stop;

impl<'l, 's> Pulled<'l, 's> {
    fn new(lx: &'l mut Lexer<'s>) -> Self {
        Pulled {
            lx,
            taken: 0,
            refused: None,
            slip: None,
            in_a_block: None,
            unjudged: None,
            column: None,
        }
    }

    /// Takes the header's lines, and says whether the last one was read to its end, with nothing behind it on its line.
    fn lines(&mut self) -> bool {
        self.lx.of_a_file = true;
        let (mut whole, mut below) = (true, false);
        loop {
            let next = self.next(Next::Anything);
            let column = self.lx.out.toks.get(self.taken).map_or(0, |t| t.col);
            below |=
                ((self.in_a_block).take_if(|it| column < it.1 || next == TokKind::Eof)).is_some();
            // (a block that holds more than `use` lines is a declaration)
            let a_line = matches!(
                next,
                TokKind::Rw(Rw::Pub | Rw::Unfoldable | Rw::Use | Rw::From)
            );
            if let Some((begins, _)) = self.in_a_block.filter(|_| !a_line) {
                self.taken = begins;
                return true;
            }
            let read = match next {
                TokKind::Rw(Rw::Pub | Rw::Unfoldable) => {
                    self.take();
                    continue;
                }
                // (below a block only blocks are read on)
                TokKind::Rw(Rw::Use | Rw::From | Rw::Module)
                    if below && self.in_a_block.is_none() =>
                {
                    return whole;
                }
                TokKind::Rw(Rw::Mod) => {
                    let word = self.take().ix();
                    if self.next(Next::Name) == TokKind::Rw(Rw::Underscore) {
                        self.taken = word;
                        return whole;
                    }
                    let named = (self.name(Wanted::NameOfAChildModule, Next::Name)).is_ok();
                    let (at_where, head) = (TokKind::Rw(Rw::Where), self.taken);
                    if named && self.the_line_goes_on() {
                        self.binders(at_where);
                    }
                    if named && self.take_a(at_where).is_ok() {
                        // (with nothing below it the line is the file's own)
                        match (self.the_line_goes_on(), self.taken > head + 1) {
                            (false, _) => {}
                            (true, false) => {
                                self.in_a_block = Some((word, self.lx.out.toks[self.taken].col))
                            }
                            (true, true) => {
                                self.taken = word;
                                return whole;
                            }
                        }
                        whole = true;
                        continue;
                    }
                    named && self.taken == head
                }
                TokKind::Rw(word @ (Rw::Use | Rw::From)) => {
                    let a_mark = |t: &&Token| matches!(t.kind, TokKind::Rw(it) if it.is_a_mark());
                    let (its, before) = (self.taken, self.lx.out.toks[..self.taken].iter().rev());
                    let first = its - before.take_while(a_mark).count();
                    self.column = Some(self.lx.out.toks[first].col);
                    self.take();
                    let read = use_tree::read(self, word == Rw::From).is_ok();
                    if self.unjudged > Some(its) {
                        self.unjudged = Some(self.taken - 1);
                    }
                    read
                }
                TokKind::Rw(Rw::Module) => {
                    self.take();
                    if !self.next(Next::Sign).opens_bracket() {
                        self.taken -= 1;
                        return whole;
                    }
                    self.binders(TokKind::Eof);
                    self.refused.is_none()
                }
                _ => return whole,
            };
            whole = read && !self.the_line_goes_on();
            if !whole && self.refused.is_none() {
                self.slip.get_or_insert(self.taken);
            }
        }
    }

    /// Takes the rest of the line, up to `end`. A closing bracket may stand at the column where the line began.
    fn binders(&mut self, end: TokKind) {
        let mut open = 0usize;
        while self.the_line_goes_on() || open > 0 && self.next(Next::Sign).closes_bracket() {
            let kind = self.next(Next::Sign);
            if kind == end {
                break;
            }
            open = (open + usize::from(kind.opens_bracket()))
                .saturating_sub(kind.closes_bracket().into());
            self.take();
        }
    }

    /// Whether the layout pass will put the next token on the line of the header that has just ended.
    fn the_line_goes_on(&mut self) -> bool {
        let ends = self.next(Next::Anything) == TokKind::Eof;
        let toks = &self.lx.out.toks;
        !ends && {
            let (last, next) = (toks[self.taken - 1], toks[self.taken]);
            next.line == last.line || next.col > self.in_a_block.map_or(toks[0].col, |it| it.1)
        }
    }

    fn take_a(&mut self, kind: TokKind) -> Result<TokIx, Stop> {
        match self.next(Next::Sign) == kind {
            true => Ok(self.take()),
            false => Err(Stop),
        }
    }

    fn done(self) -> Result<(), SyntaxError> {
        self.refused.map_or(Ok(()), Err)
    }
}

impl Source for Pulled<'_, '_> {
    type Stop = Stop;

    fn next(&mut self, may_be: Next) -> TokKind {
        let may_be = match may_be {
            Next::BehindThePath if !self.lx.begins_behind_use && self.goes_on() => Next::Sign,
            Next::BehindThePath => Next::Anything,
            other => other,
        };
        if self.taken == self.lx.out.toks.len() && self.refused.is_none() {
            self.refused = self.lx.token_of_the_header(may_be).err();
        }
        (self.lx.out.toks.get(self.taken)).map_or(TokKind::Eof, |t| t.kind)
    }

    fn take(&mut self) -> TokIx {
        self.taken += 1;
        TokIx(self.taken as u32 - 1)
    }

    fn written(&self, t: TokIx) -> &str {
        self.lx.out.span(t).text(self.lx.src)
    }

    fn goes_on(&mut self) -> bool {
        let lx = &mut *self.lx;
        let (line, column) = match lx.out.toks.get(self.taken) {
            Some(next) if next.kind == TokKind::Eof => return false,
            Some(next) => (next.line, next.col),
            None => {
                if self.refused.is_none() {
                    self.refused = lx.skip().err();
                }
                if self.refused.is_some() || lx.pos == lx.src.len() {
                    return false;
                }
                (lx.line, lx.col(lx.pos))
            }
        };
        (self.column).is_none_or(|its| column > its || line == lx.out.toks[self.taken - 1].line)
    }

    fn at_an_argument(&mut self) -> bool {
        !self.lx.begins_behind_use && self.goes_on() && self.next(Next::Sign) != TokKind::Rw(Rw::As)
    }

    fn misplaced(&mut self, at: TokIx, _: fn() -> Finding) -> Stop {
        self.taken = at.ix();
        Stop
    }

    fn ahead(&self) -> TokIx {
        TokIx(self.taken as u32)
    }

    fn name(&mut self, _: Wanted, form: Next) -> Result<TokIx, Stop> {
        match self.next(form) {
            TokKind::Rw(Rw::Use | Rw::From | Rw::Mod | Rw::Pub | Rw::Unfoldable) => Err(Stop),
            // (another reserved word is the parser's to refuse, at that word: the line is read on)
            TokKind::Name | TokKind::Rw(_) => Ok(self.take()),
            TokKind::QName if form == Next::Path => Ok(self.take()),
            _ => Err(Stop),
        }
    }

    fn group(&mut self, _: TokIx, next: Next) -> Result<Option<(TokIx, TokIx)>, Stop> {
        if self.next(next) != TokKind::Dot {
            return Ok(None);
        }
        // (outside every group the line may end before the dot)
        let after = self.lx.out.toks[self.taken].span.end as usize;
        if next != Next::Sign && !self.lx.src[after..].starts_with('{') {
            return Ok(None);
        }
        Ok(Some((self.take(), self.take_a(TokKind::LBrace)?)))
    }

    fn close(&mut self, _: TokIx) -> Result<TokIx, Stop> {
        self.take_a(TokKind::RBrace)
    }

    // (with no parentheses an `as` and its name are taken too)
    fn arguments(&mut self, until: Until) -> Result<TokIx, Stop> {
        let closes = matches!(until, Until::Closer(_));
        let mut open = usize::from(closes);
        loop {
            let last = TokIx(self.taken as u32 - 1);
            let ended = open == 0 && (closes || !self.goes_on());
            let kind = (!ended).then(|| self.next(Next::Sign));
            let done = match until {
                Until::Use => open == 0 && kind == Some(TokKind::Rw(Rw::Use)),
                _ => ended,
            };
            if done {
                self.unjudged = self.unjudged.max((!closes).then_some(last.ix()));
                return Ok(last);
            }
            match kind.unwrap_or(TokKind::Eof) {
                TokKind::Eof | TokKind::Rw(Rw::Use | Rw::From | Rw::Mod) => return Err(Stop),
                kind if kind.closes_bracket() && open == 0 => return Err(Stop),
                kind => {
                    open += usize::from(kind.opens_bracket());
                    open -= usize::from(kind.closes_bracket());
                }
            }
            self.take();
        }
    }

    fn syntax(
        &mut self,
        groups: impl Iterator<Item = TokIx>,
        name: TokIx,
        alias: Option<TokIx>,
    ) -> Result<(), Stop> {
        let at = |t: TokIx| self.lx.out.span(t);
        let (groups, name, alias) = (Vec::from_iter(groups.map(at)), at(name), alias.map(at));
        let entered = self.lx.syntax_import(&groups, name, alias);
        entered.map_err(|e| {
            self.refused = Some(e);
            Stop
        })
    }
}

/// Reads a file with `lx`, which stands at its start.
pub(super) fn read_a_file(lx: &mut Lexer<'_>) -> Result<(), SyntaxError> {
    let mut header = Pulled::new(lx);
    header.lines();
    let slip = header.slip.or(header.unjudged);
    let read = header.done().and_then(|()| lx.run());
    read.map_err(|refused| the_first_fault(lx, slip, refused))
}

/// What to tell where the lexer has `refused` something. Behind a slip in the header it may lack syntax that the file means to bring, so the parser's refusal of the slip goes first.
/// If the parser takes the tokens up to the slip, `refused` stands.
#[cold]
fn the_first_fault(lx: &mut Lexer<'_>, slip: Option<usize>, refused: SyntaxError) -> SyntaxError {
    let Some(slip) = slip else { return refused };
    lx.out.toks.truncate(slip + 1);
    end_here(&mut lx.out);
    let toks = crate::layout::layout(lx.src, std::mem::take(&mut lx.out));
    let parsed = toks.and_then(|toks| crate::parse::parse(lx.src, &toks, lx.guests.stack));
    parsed.err().unwrap_or(refused)
}

/// Puts an `Eof` behind the last token, or in the place of an opener that ends the tokens, which means nothing without its body.
fn end_here(out: &mut Tokens) {
    (out.toks).pop_if(|t| t.kind == TokKind::SyntaxOpen);
    let (at, line) = (out.toks.last()).map_or((0, 0), |t| (t.span.end as usize, t.line + 1));
    let trivia = out.trivia.len() as u32;
    out.toks.push(Token {
        kind: TokKind::Eof,
        span: Span::new(at, at),
        line,
        col: 0,
        leading: (trivia, trivia),
        trailing: (trivia, trivia),
    });
}

/// The tokens of `src`'s header alone, ended by an `Eof` where the header ends: what says which files a
/// file needs, and which children it has, is read without reading the rest. The header's lines are lexed as
/// [`lex_with`] lexes them.
pub(crate) fn lex_header(src: &str, guests: Guests<'_>) -> Result<Tokens, SyntaxError> {
    if !Span::reaches(src.len()) {
        return lex_with(src, guests);
    }
    let mut lx = Lexer::new(src, 0, (0, 0), &[], guests);
    let mut header = Pulled::new(&mut lx);
    let whole = header.lines();
    let (taken, slip) = (header.taken, header.slip);
    // (what cannot be read behind the last line, a comment that is never closed say, is no part of the header)
    if !whole && let Err(refused) = header.done() {
        return Err(the_first_fault(&mut lx, slip, refused));
    }
    let toks = &mut lx.out.toks;
    if toks.last().is_some_and(|t| t.kind == TokKind::Eof) {
        return Ok(lx.out);
    }
    // What ended the header goes, and with it the marks in front of it, which are a declaration's. (If the last line broke
    // off, the token that does not fit is kept, so that the parser reports what it reports for the whole file.)
    if whole {
        toks.truncate(taken);
        let a_mark = |t: &mut Token| matches!(t.kind, TokKind::Rw(Rw::Pub | Rw::Unfoldable));
        while toks.pop_if(a_mark).is_some() {}
    }
    end_here(&mut lx.out);
    Ok(lx.out)
}

/// Whether the header of `src` may declare a child, and whether it may have a line that is marked `pub`. It goes by the words with which lines begin at the file's column, and in doubt
/// says yes.
pub(crate) fn may_show_a_line(src: &str) -> [bool; 2] {
    let (mut column, mut public) = (usize::MAX, false);
    // (below a line that ends in `where`: the column of its block, from the block's first line on)
    let mut block = None;
    let decides = |line: &str| {
        let code = line.split(" --").next().expect("one part");
        let (at, rest) = (code.find(|c| c != ' ')?, code.trim_start_matches(' '));
        if rest.starts_with("--") {
            return None;
        }
        if code.contains("{-") || code.contains("--") || code.contains(['"', '\r']) {
            return Some(true);
        }
        column = column.min(at);
        block = block.filter(|_| at > column);
        let in_it = (block.as_mut()).is_some_and(|it: &mut Option<_>| *it.get_or_insert(at) == at);
        let mut words = (rest.split(' ')).filter(|it| !it.is_empty() && (at == column || in_it));
        let (first, a_mark) = (words.next()?, |it| matches!(it, "pub" | "unfoldable"));
        let begins = |it: &str, with: &[&str]| with.iter().any(|a| it.starts_with(a));
        match [first].into_iter().chain(&mut words).find(|it| !a_mark(it)) {
            // (a block that holds more than `use` lines ends the header)
            it if in_it => it
                .is_some_and(|it| !begins(it, &["use", "from", "}", ")", "]", "⦄", "!}"]))
                .then_some(false),
            Some("mod") => match words.next() {
                Some("_") => Some(false),
                _ => {
                    block = code.trim_end().ends_with(" where").then_some(None);
                    let own = |it| it == "where" || begins(it, &["(", "{", "⦃"]);
                    (!words.next().is_some_and(own)).then_some(true)
                }
            },
            Some(it) if begins(it, &["use", "from"]) => {
                public |= a_mark(first);
                None
            }
            Some(it) if begins(it, &["module", "}", ")", "]", "⦄", "!}"]) => None,
            it => Some(it.is_none()),
        }
    };
    let child = src.split('\n').find_map(decides).unwrap_or(false);
    [child, child || public]
}

/// Lex the stretch `at` of `src`, which holds the tree of one `use` line, what a file writes behind the word `use`, and nothing else. It is read as in a file's header:
/// only there is `package.` the mark of a path that begins at the libraries, and a syntax's name one token. The syntax that
/// the tree brings is [`Tokens::syntax`]. `lines`: `src`'s map, or `None` as for [`lex_stretch_for_spans`].
pub(crate) fn lex_use_tree(
    src: &str,
    at: Span,
    lines: Option<&crate::span::LineMap>,
) -> Result<Tokens, SyntaxError> {
    lex_a_hosts(src, at, lines, false)
}

/// [`lex_use_tree`] for a stretch that holds a whole line, its `use` or `from` included.
pub(crate) fn lex_import_line(
    src: &str,
    at: Span,
    lines: Option<&crate::span::LineMap>,
) -> Result<Tokens, SyntaxError> {
    lex_a_hosts(src, at, lines, true)
}

fn lex_a_hosts(
    src: &str,
    at: Span,
    lines: Option<&crate::span::LineMap>,
    whole: bool,
) -> Result<Tokens, SyntaxError> {
    let begins = match lines {
        Some(lines) => lines.line_of(at.start),
        None => {
            let line_start = src[..at.start as usize].rfind('\n').map_or(0, |i| i + 1);
            (0, line_start as u32)
        }
    };
    let src = &src[..at.end as usize];
    let mut lx = Lexer::new(src, at.start as usize, begins, &[], Guests::NONE);
    (lx.begins_behind_use, lx.a_hosts_line) = (!whole, whole);
    let mut tree = Pulled::new(&mut lx);
    let from = tree.take_a(TokKind::Rw(Rw::From)).is_ok();
    if !whole || from || tree.take_a(TokKind::Rw(Rw::Use)).is_ok() {
        let _ = use_tree::read(&mut tree, from);
    }
    tree.done()?;
    lx.run()?;
    Ok(lx.out)
}

/// Where the tree of a `use` line that begins at byte `from` of `src` ends, for a reader of another language around it: the end of its last token. The first token that cannot go on with
/// the tree ends it. That token is read, unless a brace has closed the tree, and is no part of it. `from` itself, if no token there can begin a tree.
pub(crate) fn use_tree_end(src: &str, from: usize) -> Result<usize, SyntaxError> {
    // (nobody sees these tokens, so neither their lines nor their columns)
    let mut lx = Lexer::new(src, from, (0, from as u32), &[], Guests::NONE);
    lx.begins_behind_use = true;
    let mut tree = Pulled::new(&mut lx);
    // (as [`crate::parse::parse_use_tree`], which takes no applied module)
    if tree.next(Next::Path) == TokKind::LParen {
        return Ok(from);
    }
    let read = use_tree::read(&mut tree, false);
    if let Ok(crate::cst::UseTree::Leaf { .. }) = read.map(|it| it.tree) {
        tree.next(Next::Anything);
    }
    let taken = tree.taken;
    tree.done()?;
    Ok(lx.out.toks[..taken]
        .last()
        .map_or(from, |t| t.span.end as usize))
}

/// The one spelling of a name of syntax that a `use` line writes as `written`: no space in a pair, and one between a word and
/// its pair (`crate::plugin::shape`).
pub(crate) fn syntax_name_spelled(written: &str) -> String {
    let mut pieces = written.split(' ').filter(|p| !p.is_empty());
    let first = pieces.next().unwrap_or_default();
    let rest: String = pieces.collect();
    match first.find(['(', '{']) {
        // (`quote{◌}`)
        Some(at) if at > 0 => format!("{} {}{rest}", &first[..at], &first[at..]),
        _ if rest.is_empty() => first.to_string(),
        _ => format!("{first} {rest}"),
    }
}

impl Lexer<'_> {
    /// Read the next token, at a place where the header may go on.
    fn token_of_the_header(&mut self, may_be: Next) -> Result<(), SyntaxError> {
        self.skip()?;
        let start = self.pos;
        if may_be == Next::NameOfASyntax
            && let Some(end) = self.word_and_pair(start)
        {
            // (one token, as every name is. It spells the name's one spelling, however the spaces stand)
            let spelled = syntax_name_spelled(&self.src[start..end]);
            (self.out.spelled_otherwise).push((start as u32, spelled.into(), true));
            self.emit(TokKind::Name, start, end);
            return Ok(());
        }
        // (where the header may end the syntax is in force already: none begins like a word or a sign of the header's own)
        let put_by = (may_be != Next::Anything).then(|| std::mem::take(&mut self.out.syntax));
        self.in_the_header = true;
        let read = self.token();
        self.in_the_header = false;
        if let Some(syntax) = put_by {
            self.out.syntax = syntax;
        }
        read.map(|_| ())
    }

    /// Enter the syntax `export`, which a leaf in the groups `groups` brings.
    fn syntax_import(
        &mut self,
        groups: &[Span],
        export: Span,
        alias: Option<Span>,
    ) -> Result<(), SyntaxError> {
        let (first, module_at) =
            (groups.first().zip(groups.last())).expect("the marker is a word in a list only");
        // (the paths of the groups around the item, cut as every dotted name is)
        let cut = (groups.iter()).flat_map(|group| segments(self.src, *group));
        let segments: Box<[PathSegment]> = cut
            .map(|segment| PathSegment {
                text: atoms::canonical(segment.span.text(self.src)).into(),
                at: segment.span,
            })
            .collect();
        let module = (segments.iter().map(|s| &*s.text).collect::<Vec<_>>()).join(".");
        let path = ImportPath::Written {
            rooted: behind_package(self.src, *first),
            segments,
        };
        let module_at = *module_at;
        let item = alias.unwrap_or(export);
        let spelled = syntax_name_spelled(item.text(self.src));
        let Some(shape) = crate::plugin::shape(&spelled) else {
            return Err(SyntaxError::finds(item, || {
                Finding::WrittenNameCannotNameSyntax {
                    local: crate::parse::quoted(item.text(self.src)),
                }
            }));
        };
        let import = SyntaxImport {
            word: shape.word.map(Into::into),
            open: shape.open.into(),
            close: shape.close.into(),
            module: module.into(),
            module_at,
            path,
            export: syntax_name_spelled(export.text(self.src)).into(),
            item,
        };
        if let Some(other) = self.out.syntax.iter().find(|s| s.clashes_with(&import)) {
            let lines = crate::span::LineMap::new(self.src);
            let at = Place::new(self.src, &lines, other.item);
            return Err(SyntaxError::finds(item, || Finding::OpenerOfTwoSyntaxes {
                second: imported(&import),
                earlier: imported(other),
                earlier_at: Some(at),
            }));
        }
        self.out.syntax.push(import);
        Ok(())
    }

    /// Where a name of syntax that is a word and a pair ends, if one stands at `start` on a `use` line: `quote {◌}`, `asm [◌]`.
    /// Spaces may stand between the word and the pair and, in a pair of `( )` or `{ }`, round the `◌`. (Whether the word
    /// and the pair are fit is asked later: `crate::plugin::shape`.)
    #[inline(never)]
    fn word_and_pair(&self, start: usize) -> Option<usize> {
        let run = |at: usize| {
            let rest = &self.src[at..];
            at + rest.find(|c| !is_name_char(c)).unwrap_or(rest.len())
        };
        let spaces =
            |at: usize| at + (self.src[at..].len() - self.src[at..].trim_start_matches(' ').len());
        let word_end = run(start);
        // (`syntax as ⟦◌⟧` renames an ordinary export that is called `syntax`)
        let word = &self.src[start..word_end];
        if word.is_empty() || word.contains(HOLE) || not_a_name(word).is_some() {
            return None;
        }
        let pair = spaces(word_end);
        let close = match self.peek_at(pair)? {
            '(' => ')',
            '{' => '}',
            // (a pair of name characters is one run, and a space parts it from the word)
            _ => {
                let end = run(pair);
                let holds_a_hole = self.src[pair..end].contains(HOLE);
                return (pair > word_end && holds_a_hole).then_some(end);
            }
        };
        // (each step is taken only over a character that was seen where it starts)
        let hole = spaces(pair + 1);
        let mark = self.peek_at(hole).filter(|c| *c == HOLE)?;
        let closer = spaces(hole + mark.len_utf8());
        (self.peek_at(closer) == Some(close)).then_some(closer + 1)
    }
}
