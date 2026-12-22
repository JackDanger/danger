// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The offside rule (spec §2.2), as a token-stream transformer: after it the grammar is
//! context-free. Layout keywords are `where`, `mutual` and `do`; the file body is an implicit block
//! opened at its first token's column.
//!
//! With a stack of open block columns: (1) after a layout keyword the next token `t` opens a
//! block at `col(t)` if it is on the keyword's line, or on a later line strictly right of the
//! innermost open column; otherwise the block is empty (`⟨ ⟩`). (2) At the first token of every
//! later physical line, outside brackets: right of the innermost column is a continuation;
//! at it, a new item (`;;`); left of it closes blocks (`⟩`) until some open column is reached
//! exactly — landing strictly between two open columns is an error. (3) End of file closes
//! every block. (4) While a bracket (`( [ { {!`) is open no virtual token is emitted; such a
//! line must be indented past the innermost block column, except that a line whose first
//! token closes the innermost open bracket may stand exactly at that column (so a multi-line
//! group's closer can return to the declaration's own indentation); anything else at or left
//! of it is an error naming the open bracket.
//!
//! (5) A `do` block stands inside an expression, so it differs in three ways. It opens inside
//! brackets too, and rules (1) and (2) then hold for it there: whichever was opened last, a block
//! or a bracket, is the one a line is held to. It also ends at what belongs to the bracket that it
//! was opened in, that bracket's closer or one of its separators, and at a line that stands at its
//! column and begins with `where`, `in`, `=` or `use`: none of them begins a statement, and they are all
//! that the grammar lets follow an expression otherwise. And the line that ends it may go on with
//! the item around it (a clause's `where`, a `let`'s `in` or `=`, an `open`'s `use`), which after a block of
//! declarations is an error. There is no `parse-error(t)` rule.
//!
//! (6) Every bracket's `,` and `|` are its separators; a `;` is a separator only in the braces of
//! `record { … }` and of `record r { … }`, where `r` is one token, or one bracket group with its projections, and no declaration's name: no other bracket takes a `;`. Every other `;` is left where it is, for the
//! parser: in a `do` block it stands between two statements, as a new line at the block's column
//! does.
//!
//! (7) Behind the closer of an imported syntax, which heads no line, a block can open at or left of one
//! around it. With no bracket between the two, a later line that stands in it, and not right of that
//! one's column, could belong to either and is an error; nor does rule (1) open a block at it.

use crate::error::SyntaxError;
use crate::matter::layout::Finding;
use crate::matter::parse::Note;
use crate::message::Place;
use crate::span::Span;
use crate::token::{
    Rw, TokKind, Token, Tokens, bad_part_near, looks_tight_bracket, may_hold_a_closer,
};

/// For each column, the last token so far that is first on its line and stands at that column.
/// Gives in one lookup what a search back through the tokens would, so a declaration of n lines
/// does not cost n² token visits.
#[derive(Default)]
pub(crate) struct LineHeads {
    last: crate::hash::Map<u32, usize>,
}

impl LineHeads {
    /// Token `index` is first on its line, at column `col`.
    pub(crate) fn record(&mut self, col: u32, index: usize) {
        self.last.insert(col, index);
    }

    /// Index of the last recorded token at column `col`; `None` if no line has started there.
    pub(crate) fn last_at(&self, col: u32) -> Option<usize> {
        self.last.get(&col).copied()
    }
}

/// An open block.
#[derive(Clone, Copy)]
struct Block {
    /// the column of its items
    col: u32,
    /// how many brackets were open where it began
    depth: usize,
    /// `do` opened it (rule (5))
    of_do: bool,
    /// of the blocks around it, with no bracket between, the column furthest right, if it was opened at or left of that (rule (7))
    left_of: Option<u32>,
}

/// Insert the virtual `⟨ ;; ⟩` tokens. The input is the lexer's output (ending in `Eof`); the
/// output has the same trivia table and the same tokens with virtual ones interleaved.
pub fn layout(src: &str, raw: Tokens) -> Result<Tokens, SyntaxError> {
    lay_out(src, raw, true)
}

/// [`layout`] for one term ([`crate::token::lex_stretch`]'s output): there is no file body, so no
/// block is open but those that the term's own `do`s open, and a line may begin at any column. A
/// term with no `do` comes back as it came, and none is refused.
pub(crate) fn layout_term(src: &str, raw: Tokens) -> Result<Tokens, SyntaxError> {
    lay_out(src, raw, false)
}

fn lay_out(src: &str, raw: Tokens, file: bool) -> Result<Tokens, SyntaxError> {
    let Tokens {
        toks,
        trivia,
        spelled_otherwise,
        syntax,
        ..
    } = raw;
    let mut pass = Pass {
        src,
        toks: &toks,
        file,
        out: Vec::with_capacity(toks.len() + toks.len() / 4),
        blocks: Vec::new(),
        brackets: Vec::new(),
        records: Vec::new(),
        began: 0,
        declared: None,
        pending: None,
        line_heads: LineHeads::default(),
        last_where: None,
    };
    for i in 0..toks.len() {
        pass.token(i)?;
    }
    Ok(Tokens {
        toks: pass.out,
        trivia,
        minted: false,
        spelled_otherwise,
        syntax,
        ..Tokens::default()
    })
}

/// The state of one run over a text's tokens. `i` is always the index in `toks` of the token in hand.
struct Pass<'a> {
    src: &'a str,
    toks: &'a [Token],
    /// the text is a file, and not one term
    file: bool,
    out: Vec<Token>,
    /// the open blocks, innermost last
    blocks: Vec<Block>,
    /// the open brackets, innermost last, as indices into `toks`
    brackets: Vec<usize>,
    /// those of them that are a record's braces
    records: Vec<usize>,
    /// where the token or the bracket group that has just ended began, projections behind it apart
    began: usize,
    /// the name behind the last `record` that began a declaration
    declared: Option<usize>,
    /// a layout keyword was just emitted: the next token decides its block
    pending: Option<usize>,
    line_heads: LineHeads,
    /// the last `where` token so far, at any bracket depth
    last_where: Option<usize>,
}

impl Pass<'_> {
    fn token(&mut self, i: usize) -> Result<(), SyntaxError> {
        let t = self.toks[i];
        // (the closer of an imported syntax heads no line: it ends a raw body, whose lines stand
        // where they like)
        let first_on_line =
            i == 0 || (t.line > self.toks[i - 1].line && t.kind != TokKind::SyntaxClose);
        if i == 0 && self.file {
            self.open(i, false, None);
        }
        let starts_block = (self.pending.take()).is_some_and(|kw| self.after_a_keyword(kw, i));
        if t.kind == TokKind::Eof {
            // rule (3). Unclosed brackets are the parser's to report, with the opener's span.
            while !self.blocks.is_empty() {
                self.close(i);
            }
            self.out.push(t);
            return Ok(());
        }
        self.at_a_brackets_own_token(i);
        if first_on_line && !starts_block && i > 0 {
            self.at_a_lines_head(i)?;
        }
        if first_on_line {
            self.line_heads.record(t.col, i);
        }
        self.emit(i);
        self.note_brackets(i);
        Ok(())
    }

    fn virtual_token(&mut self, kind: TokKind, i: usize) {
        let at = &self.toks[i];
        self.out.push(Token {
            kind,
            span: Span::at(at.span.start as usize),
            line: at.line,
            col: at.col,
            leading: (at.leading.0, at.leading.0),
            trailing: (at.leading.0, at.leading.0),
        });
    }

    fn open(&mut self, i: usize, of_do: bool, left_of: Option<u32>) {
        self.blocks.push(Block {
            col: self.toks[i].col,
            depth: self.brackets.len(),
            of_do,
            left_of,
        });
        self.virtual_token(TokKind::VOpen, i);
    }

    fn close(&mut self, i: usize) {
        self.blocks.pop();
        self.virtual_token(TokKind::VClose, i);
    }

    /// The innermost block, if it was opened since the innermost open bracket.
    fn block_here(&self) -> Option<Block> {
        (self.blocks.last().copied()).filter(|b| b.depth == self.brackets.len())
    }

    /// Rules (1) and (7): opens the block of the keyword `kw` at the token, or writes it out empty. Returns whether it opened: if not, the token belongs to a block around it.
    fn after_a_keyword(&mut self, kw: usize, i: usize) -> bool {
        let t = self.toks[i];
        let here = self.block_here().map(|b| b.left_of.unwrap_or(b.col));
        // (of the blocks that a line here could belong to, the column furthest right; `here` has it unless a bracket stands between)
        let furthest = here.or(self.blocks.last().map(|b| b.col));
        let right_of_the_rest = furthest.is_none_or(|col| t.col > col);
        let opens = t.kind != TokKind::Eof && (t.line == self.toks[kw].line || right_of_the_rest);
        if opens {
            let of_do = self.toks[kw].kind == TokKind::Rw(Rw::Do);
            self.open(i, of_do, here.filter(|_| !right_of_the_rest));
        } else {
            self.virtual_token(TokKind::VOpen, i);
            self.virtual_token(TokKind::VClose, i);
        }
        opens
    }

    /// Rules (5) and (6): what belongs to the innermost open bracket ends the blocks opened inside it, whatever their columns (`fmt::Around::astray` relies on this).
    fn at_a_brackets_own_token(&mut self, i: usize) {
        let Some(open) = self.brackets.last() else {
            return;
        };
        let its_own = match self.toks[i].kind {
            TokKind::Comma | TokKind::Rw(Rw::Bar) => true,
            TokKind::Semi => self.records.last() == Some(open),
            k => k.closes_bracket(),
        };
        while its_own && self.block_here().is_some() {
            self.close(i);
        }
    }

    /// Rules (2), (4), (5) and (7), at the first token of a line.
    fn at_a_lines_head(&mut self, i: usize) -> Result<(), SyntaxError> {
        let t = self.toks[i];
        let refused = |finding| Err(SyntaxError::of_the_layout_pass(t.span, move || finding));
        let popped = self.close_what_the_line_ends(i);
        let here = self.block_here();
        if let Some(b) = here
            && let Some(around) = b.left_of.filter(|around| t.col <= *around)
        {
            return refused(Finding::LineInABlockOpenedTooFarLeft {
                column: t.col + 1,
                items_column: b.col + 1,
                enclosing_column: around + 1,
            });
        }
        if let (Some(&open), None) = (self.brackets.last(), here) {
            return self.in_a_bracket(open, i);
        }
        match here.map(|b| b.col) {
            // (a term stands in no block of its own)
            None if !self.file => Ok(()),
            None => refused(Finding::LineLeftOfTheFirstDeclaration {
                column: t.col + 1,
                first_column: self.toks[0].col + 1,
            }),
            Some(c) if t.col == c => {
                self.virtual_token(TokKind::VSep, i);
                Ok(())
            }
            Some(c) => match (popped, self.module_header_with_no_where(c, i)) {
                (Some(popped), _) => refused(Finding::LineBetweenTwoBlocks {
                    column: t.col + 1,
                    items_column: popped + 1,
                    enclosing_column: c + 1,
                }),
                (None, Some(header)) => refused(Finding::LineUnderAModuleHeaderWithNoWhere {
                    header_at: Place::of(&self.toks[header]),
                }),
                // a continuation line
                (None, None) => Ok(()),
            },
        }
    }

    /// Closes those of the blocks opened since the innermost open bracket that the line ends. Returns the column of the last block of DECLARATIONS among them.
    fn close_what_the_line_ends(&mut self, i: usize) -> Option<u32> {
        let t = self.toks[i];
        let begins_no_statement =
            matches!(t.kind, TokKind::Rw(Rw::Where | Rw::In | Rw::Eq | Rw::Use));
        let mut popped = None;
        while let Some(b) = self.block_here()
            && (t.col < b.col || (b.of_do && t.col == b.col && begins_no_statement))
        {
            self.close(i);
            if !b.of_do {
                popped = Some(b.col);
            }
        }
        popped
    }

    /// Rule (4): refuses a line that stands too far left while the bracket `open` is open. That bracket was opened after every block still open.
    fn in_a_bracket(&self, open: usize, i: usize) -> Result<(), SyntaxError> {
        let (src, toks, t, o) = (self.src, self.toks, &self.toks[i], &self.toks[open]);
        let closes_it = o.kind.closer() == Some(t.kind);
        let too_far_left = |b: &&Block| t.col < b.col || (t.col == b.col && !closes_it);
        let Some(inner) = self.blocks.last().filter(too_far_left) else {
            return Ok(());
        };
        // Q8's mistake: a bracket written tight (`[i = 0 ↦ a]`) lexed as part of a
        // name on the opener's line or this one, so the real closer was never seen
        let names_on =
            |l: u32| (toks.iter()).filter(move |x| x.line == l && x.kind == TokKind::Name);
        let note = ([o.line, t.line].into_iter().flat_map(names_on))
            .map(|x| x.span.text(src))
            .find(|w| {
                looks_tight_bracket(w) || o.kind == TokKind::Rw(Rw::LBrack) && may_hold_a_closer(w)
            })
            .map(|w| Note::ReadAsOneNameInShort {
                name: crate::parse::quoted(w),
            })
            .or_else(|| {
                bad_part_near(src, toks, i).map(|(at, name)| Note::PartIsNoName {
                    at,
                    name: crate::parse::quoted(name),
                })
            });
        let finding = Finding::LineWithABracketOpen {
            column: t.col + 1,
            block_column: inner.col + 1,
            opener: crate::parse::token_of(o.kind, o.span.text(src)),
            opened_at: Place::of(o),
        };
        let mut e = SyntaxError::of_the_layout_pass(t.span, move || finding);
        if let Some(note) = note {
            crate::parse::noting(&mut e.message, note);
        }
        Err(e)
    }

    /// The `module _ (…)` header with no `where` under which the line is indented, in the block at column `c`. The line would be read as a continuation of the header, and a later line
    /// as misplaced, so what is missing is said instead: unless the line goes on with the header's telescope (`(`, `{`, `[`) or is the `where` itself.
    fn module_header_with_no_where(&self, c: u32, i: usize) -> Option<usize> {
        let kind = self.toks[i].kind;
        if kind.opens_bracket() || kind == TokKind::Rw(Rw::Where) {
            return None;
        }
        // (the last token first on its line at the block's column begins the item that this line continues, if that began a line and no closer did since)
        self.line_heads.last_at(c).filter(|&h| {
            (self.toks[h].kind == TokKind::Rw(Rw::Module)
                || [self.toks[h].kind, self.toks[h + 1].kind] == [Rw::Mod, Rw::Underscore].map(TokKind::Rw))
                // (the header's own `_` on the next line continues it)
                && h + 1 != i
                && self.last_where.is_none_or(|w| w < h)
        })
    }

    /// Writes the token out, and notes what later rules want to know of it.
    fn emit(&mut self, i: usize) {
        let t = self.toks[i];
        if t.kind == TokKind::Rw(Rw::Where) {
            self.last_where = Some(i);
        }
        let begins_a_declaration = |before: &Token| {
            matches!(
                before.kind,
                TokKind::VOpen | TokKind::VSep | TokKind::Rw(Rw::Pub)
            )
        };
        if t.kind == TokKind::Rw(Rw::Record)
            && self.blocks.last().is_some_and(|b| !b.of_do)
            && self.out.last().is_some_and(begins_a_declaration)
        {
            self.declared = Some(i + 1);
        }
        self.out.push(t);
        // `where` and `mutual` open a block only at bracket depth 0 of a file; inside brackets, and
        // in a term by itself, they are just misplaced tokens for the parser to report
        if let TokKind::Rw(r) = t.kind
            && r.opens_block()
            && (r == Rw::Do || (self.file && self.brackets.is_empty()))
        {
            self.pending = Some(i);
        }
    }

    /// Rule (6): whether the brace at `i` opens the fields of `record { … }` or of `record r { … }`.
    fn opens_a_records_fields(&self, i: usize) -> bool {
        let (toks, began) = (self.toks, self.began);
        let after_record = |j: usize| j > 0 && toks[j - 1].kind == TokKind::Rw(Rw::Record);
        let an_update = after_record(began)
            && toks[began].kind != TokKind::LBrace
            && self.declared != Some(began)
            && !toks[i - 1].kind.opens_bracket();
        toks[i].kind == TokKind::LBrace && (after_record(i) || an_update)
    }

    fn note_brackets(&mut self, i: usize) {
        let kind = self.toks[i].kind;
        if self.opens_a_records_fields(i) {
            self.records.push(i);
        }
        if !matches!(kind, TokKind::ProjName | TokKind::ProjNum(_)) {
            self.began = i;
        }
        if kind.opens_bracket() {
            self.brackets.push(i);
        } else if kind.closes_bracket() {
            // a mismatched closer is the parser's error; popping here keeps rule (4)'s
            // bookkeeping no worse than the bracket structure the parser will reject anyway
            self.began = self.brackets.pop().unwrap_or(i);
            self.records.pop_if(|open| *open == self.began);
        }
    }
}
