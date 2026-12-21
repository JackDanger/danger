// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt fmt` (spec §7.5): one canonical layout, no options, lines of at most [`WIDTH`] columns where a break can help. It runs on the CST, after layout
//! and parsing and before scope checking, so it formats files that do not type-check. Parentheses are never added; of a file, the tokens that [`brackets`] names are removed, `a ∷ b ∷ []` is written as a list ([`lists`]), and its `use` lines get one form ([`uses`]).
//!
//! After that the formatter is a printer over the *token stream*, so that no other token and no comment can be lost. Two tables steer it. The side table is filled from
//! the CST: which tokens start a block item and whether a blank line precedes it, which openers begin a separated group (cases and faces by `|`, record
//! fields by `;`, tuple components and lists by `,`) and which tokens start its items. The plan ([`plan`]) says where a line may be broken. It needs the
//! operators in scope, which the caller hands over ([`format_among`]). Where the writer broke a line decides only to which token a comment belongs.
//!
//! A separated group or a `do` takes several lines if it does not fit on one, or if it holds a body of imported syntax that is laid out over several.
//! So does a `do` behind such a body, on the line of its closer, unless the bracket around the `do` ends it: the plug-in chose where that line
//! begins, so the statements might stand at or left of the block around the `do`, and the lines after them might be read into the `do`'s block.
//! To find all that out, the text is laid out, and laid out again while a run meets a new such body or `do` (spec §7.5).
//!
//! The body of imported syntax (`crate::plugin`) is not antt's to lay out: its plug-in formats it,
//! and hands the antt that it finds inside back ([`FmtScope::term`]). A file that imports syntax is
//! formatted only with that plug-in ([`format_with`]).
//!
//! Guarantees (tested): parsing the output gives the same CST modulo trivia, spans, those tokens and that form, formatting is idempotent, and
//! texts that differ only in line breaks away from comments get one layout. Of a body these are its plug-in's to keep; antt guarantees only that it reads
//! back as one body, and that the layout around it is stable if the plug-in keeps its own layout.

use crate::cst::*;
use crate::error::{SyntaxError, SyntaxErrorKind};
use crate::matter::parse::NotReadBack;
use crate::message::Message;
use crate::plugin::{Bracket, Plugins, Refusal};
use crate::session::operators::Operator;
use crate::span::Span;
use crate::token::{Rw, SyntaxImport, TokIx, TokKind, Tokens, Trivium};
use std::borrow::Cow;

mod binders;
pub(crate) mod brackets;
pub(crate) mod lists;
mod plan;
pub(crate) mod uses;
pub use plan::WIDTH;
use plan::{Opens, Plan, Shape, Text};

/// Format a source file, with the operators that it declares itself and no others ([`format_among`]). Fails only if the file does not parse, is nested deeper than the
/// calling thread, whose budget `stack` is, can read ([`crate::parse_file`]), would have a line
/// indented by more than [`MAX_INDENT`] columns, or imports syntax ([`format_with`]).
pub fn format(src: &str, stack: antt_terms::StackBudget) -> Result<String, SyntaxError> {
    format_with(src, stack, &Plugins::default())
}

/// [`format`] with the host's plug-ins, each of which formats the bodies of its own syntax
/// ([`crate::plugin::Plugin::format`]). A file that imports syntax from a module that none of them
/// owns is refused, in the checker's words for the same import.
pub fn format_with(
    src: &str,
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
) -> Result<String, SyntaxError> {
    let (toks, cst) = crate::parse_file_with(src, stack, plugins)?;
    format_cst_with(src, &toks, &cst, stack, plugins)
}

/// [`format_with`] of a text whose header brings these operators ([`crate::session::operators::brought`]). A line is broken at the loosest operator first, and only
/// the modules that declare them say which that is. `width` is [`WIDTH`], but in tests, which hold that a text has one layout however its lines were broken.
pub fn format_among(
    src: &str,
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
    brought: &[Operator],
    width: usize,
) -> Result<String, SyntaxError> {
    let (toks, cst) = crate::parse_file_with(src, stack, plugins)?;
    laid_out_file(src, &toks, &cst, stack, plugins, brought, Some(width))
}

/// `src` with its imports in the forms that have no brackets ([`uses::with_no_brackets`]), then formatted by `laid` (operators, width) if that is given. `None`: the new text would
/// bring other names, have other comments, or be read otherwise in the rest, as where a block's column moves.
#[doc(hidden)]
pub fn with_the_new_imports(
    (src, own): (&str, Option<&str>),
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
    laid: Option<(&[Operator], usize)>,
) -> Result<Option<String>, SyntaxError> {
    let (old, cst) = crate::parse_file_with(src, stack, plugins)?;
    let new = uses::with_no_brackets(src, &old, &cst, own);
    let read = crate::parse_file_with(&new.text, stack, plugins).ok();
    let holds = |it: &(Tokens, Cst)| {
        let brought = uses::brought_and_comments(&new.text, &it.0, &it.1);
        new.keeps_the_rest((src, &old), &it.0)
            && brought == uses::brought_and_comments(src, &old, &cst)
    };
    let Some((toks, cst)) = read.filter(holds) else {
        return Ok(None);
    };
    Ok(match laid {
        Some((brought, width)) => {
            laid_out_file(&new.text, &toks, &cst, stack, plugins, brought, Some(width)).ok()
        }
        None => Some(new.text),
    })
}

/// [`format`] of a file already parsed.
pub fn format_cst(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
    stack: antt_terms::StackBudget,
) -> Result<String, SyntaxError> {
    format_cst_with(src, toks, cst, stack, &Plugins::default())
}

/// [`format_with`] of a file already parsed.
pub fn format_cst_with(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
) -> Result<String, SyntaxError> {
    laid_out_file(src, toks, cst, stack, plugins, &[], None)
}

fn laid_out_file(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
    brought: &[Operator],
    width: Option<usize>,
) -> Result<String, SyntaxError> {
    if let Some(s) = (toks.syntax.iter()).find(|s| plugins.of_module(&s.module).is_none()) {
        return Err(crate::plugin::no_plugin_for(s));
    }
    // (a refusal is told of the text as it was written)
    let sorted = uses::in_one_form(src, toks, cst).and_then(|it| {
        let (toks, cst) = crate::parse_file_with(&it.text, stack, plugins).ok()?;
        laid_out_as_ordered((&it.text, &toks, &cst), stack, plugins, brought, width).ok()
    });
    sorted.map_or_else(
        || laid_out_as_ordered((src, toks, cst), stack, plugins, brought, width),
        Ok,
    )
}

fn laid_out_as_ordered(
    (src, toks, cst): (&str, &Tokens, &Cst),
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
    brought: &[Operator],
    width: Option<usize>,
) -> Result<String, SyntaxError> {
    let listed = lists::all_in_brackets((src, toks, cst), Some(brought), stack);
    let (toks, cst) = listed.as_ref().map_or((toks, cst), |it| (&it.0, &it.1));
    let bare = brackets::without_the_needless(src, toks, (cst, brought), stack);
    let (toks, cst) = bare.as_ref().map_or((toks, cst), |(toks, cst)| (toks, cst));
    with_its_lines_broken((src, toks, cst), stack, plugins, brought, width)
}

/// The text with every token where it stands.
pub(crate) fn with_its_lines_broken(
    (src, toks, cst): (&str, &Tokens, &Cst),
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
    brought: &[Operator],
    width: Option<usize>,
) -> Result<String, SyntaxError> {
    let at = Place {
        column: 0,
        indent: 0,
    };
    let own = crate::session::operators::declared(src, toks, cst);
    let lines = Lines {
        brought: [&own, brought].concat(),
        width,
        ..Lines::default()
    };
    let walk = |a: &mut Annotator<'_>| a.decl_block(&cst.file);
    let out = settled(src, toks, cst, walk, plugins, stack, at, Text::File, &lines)?;
    Ok(if out.is_empty() { out } else { out + "\n" })
}

/// Where a piece of text that is formatted by itself will stand, in code points from 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    /// the column of its first character
    pub column: usize,
    /// the indentation of the line that its first character stands on (behind a body of several lines: of the line that the body began on)
    pub indent: usize,
}

/// antt as the GUEST of another formatter: the antt term written at `at`, a range of `src`, laid out
/// as it would be in a declaration indented by `place.indent`; if it begins its line, as a body that stands there under its `=`. The first line is not indented and the
/// last has no newline. `at` may begin and end with comments. What comes back begins with no space, but for one
/// before a first `--` comment where `place` is not its line's beginning: right behind `{` or a name, `--` begins none.
/// It may end in a `--` comment: write nothing behind it on that line. A comment on its own line after the last token
/// goes 4 past `place.indent`. Laid out again at the same place, the text does not change. `syntax` is what is in force there
/// ([`crate::session::entry::GuestScope::syntax`] makes it of leaves given as data). The mirror
/// of [`crate::plugin::Plugin::format`].
///
/// It takes time in proportion to the term and to the line that the term begins on, and not to `src`, unless it refuses; each body and each `do` may add one more layout of the term (spec §7.5).
/// A plug-in that lays out the antt in its bodies with this function, and not with [`FmtScope::term`], may double the time at each level.
pub fn format_term(
    src: &str,
    at: Span,
    syntax: &[SyntaxImport],
    plugins: &Plugins,
    place: Place,
    stack: antt_terms::StackBudget,
) -> Result<String, Refusal> {
    format_term_among(src, at, syntax, plugins, &[], place, WIDTH, stack)
}

/// [`format_term`] of a term in whose scope these operators are, in a text whose lines hold `width` columns. The operators' number adds to the time.
pub fn format_term_among(
    src: &str,
    at: Span,
    syntax: &[SyntaxImport],
    plugins: &Plugins,
    brought: &[Operator],
    place: Place,
    width: usize,
    stack: antt_terms::StackBudget,
) -> Result<String, Refusal> {
    // Lines are counted from the term's first: the layout pass asks only which tokens share a line. A map of `src`'s lines takes time in proportion to `src`, so it is made only to word
    // a refusal, which may name a line.
    let from_the_stretch = Lines {
        from_the_stretch: true,
        brought: brought.to_vec(),
        width: Some(width),
        ..Lines::default()
    };
    match format_term_in(src, at, syntax, plugins, place, stack, &from_the_stretch) {
        // (a plug-in may have put the words of a refusal into what it answered)
        Ok(laid_out) if !from_the_stretch.refused.get() => Ok(laid_out),
        _ => {
            let lines = Lines {
                brought: brought.to_vec(),
                width: Some(width),
                ..Lines::default()
            };
            format_term_in(src, at, syntax, plugins, place, stack, &lines)
        }
    }
}

/// [`format_term`] for what [`crate::plugin::use_tree_at`] reads: the tree of a `use` line written at `at`, a range of `src`, with its names in the order and the groups that
/// are written: on one line, or with its groups opened if it does not fit. The first line is not indented and the last has no newline. As for a term, `at` may begin and end with
/// comments, and what comes back may end in a `--` comment: write nothing behind it on that line. It goes by the tokens and judges no name: `a._.{x}`, which
/// [`crate::plugin::use_tree_at`] refuses, comes back as it is written.
pub fn format_use_tree(
    src: &str,
    at: Span,
    place: Place,
    width: usize,
    stack: antt_terms::StackBudget,
) -> Result<String, Refusal> {
    if !at.holds_in(src) {
        return Err(Refusal::no_place(at));
    }
    let lines = Lines {
        width: Some(width),
        ..Lines::default()
    };
    let plugins = Plugins::default();
    let laid_out = |map: Option<&crate::span::LineMap>| -> Result<String, Refusal> {
        let toks = crate::token::lex_use_tree(src, at, map)?;
        let line = crate::parse::parse_use_tree(src, &toks, stack)?;
        let ann = annotate(
            &toks,
            stack,
            |a| a.use_tree(&line, &line.tree),
            &Cst::default(),
        )?;
        let text = Text::UseTree;
        let mut printer = Printer::new(src, &toks, &ann, &plugins, stack, place, text, &lines);
        printer.rooted_tree = crate::token::rooted_in(src, at, toks.span(line.kw));
        Ok(printer.printed()?)
    };
    // (as in `format_term`: a map of `src`'s lines is made only to word a refusal)
    laid_out(None).or_else(|_| {
        let map = crate::span::LineMap::new(src);
        laid_out(Some(&map))
    })
}

/// [`format_use_tree`] for what [`crate::plugin::import_line_at`] reads: one whole import line, in the form that is written.
pub fn format_import_line(
    src: &str,
    at: Span,
    place: Place,
    width: usize,
    stack: antt_terms::StackBudget,
) -> Result<String, Refusal> {
    if !at.holds_in(src) {
        return Err(Refusal::no_place(at));
    }
    let lines = Lines {
        width: Some(width),
        ..Lines::default()
    };
    let plugins = Plugins::default();
    let laid_out = |map: Option<&crate::span::LineMap>| -> Result<String, Refusal> {
        let toks = crate::token::lex_import_line(src, at, map)?;
        let cst = crate::parse::parse_import_line(src, &toks, stack)?;
        let ann = annotate(&toks, stack, |a| a.decl(DeclId(0)), &cst)?;
        let text = Text::UseTree;
        Ok(Printer::new(src, &toks, &ann, &plugins, stack, place, text, &lines).printed()?)
    };
    laid_out(None).or_else(|_| laid_out(Some(&crate::span::LineMap::new(src))))
}

/// The `use` tree at `at` as a whole import line with no brackets, laid out by [`format_import_line`]: `from a.b use c` for `a.b.{c}`, `use a.b` for `a.b`. A tree that has no such form
/// (an inner group is empty or brings syntax) keeps its braces behind `use`. Refused: what [`format_use_tree`] refuses.
// TODO: delete this once every host's text has the new forms
pub fn import_line_of_a_tree(
    src: &str,
    at: Span,
    place: Place,
    width: usize,
    stack: antt_terms::StackBudget,
) -> Result<String, Refusal> {
    let old = format!("use {}", format_use_tree(src, at, place, width, stack)?);
    let read = |text: &str| -> Result<_, SyntaxError> {
        let toks = crate::token::lex_import_line(text, Span::new(0, text.len()), None)?;
        let cst = crate::parse::parse_import_line(text, &toks, stack)?;
        let brought = uses::brought_and_comments(text, &toks, &cst);
        Ok((
            uses::with_no_brackets(text, &toks, &cst, None).text,
            brought,
        ))
    };
    let at_the_tree = |e: Refusal| Refusal { at, ..e };
    let (new, brought) = read(&old).map_err(|e| at_the_tree(e.into()))?;
    let holds = read(&new).is_ok_and(|it| it.1 == brought);
    let line = if holds { new } else { old };
    format_import_line(&line, Span::new(0, line.len()), place, width, stack).map_err(at_the_tree)
}

/// What is made of the text once and shared by all that is formatted in it: its line map, made when first
/// needed, and what was learned of its bodies.
#[derive(Default)]
struct Lines {
    /// the operators that hold in all of the text: those that it declares for its module, and those that its header brings
    brought: Vec<Operator>,
    map: std::cell::OnceCell<crate::span::LineMap>,
    /// if set, no map is made: each term's tokens count their lines from the term's first ([`crate::token::lex_stretch_for_spans`])
    from_the_stretch: bool,
    /// a term was refused, the outermost or one inside a body
    refused: std::cell::Cell<bool>,
    /// where the bodies begin that came back from their plug-ins on several lines while a separated group or a `do` around them was
    /// being laid out on one ([`settled`]); and where a `do` stands whose block was being laid out on the last line of a body and was
    /// not ended by its bracket (of several that end together, the outermost: [`Around::astray`]). It is kept for the whole text: a term inside a body is laid out anew each time the body is,
    /// and if it learned this anew each time, the cost would double with each level of bodies in bodies
    grown: std::cell::RefCell<std::collections::BTreeSet<u32>>,
    /// how many columns a line may hold, if not [`WIDTH`]
    width: Option<usize>,
    /// the text is being laid out with no width, to fill `bodies`
    measuring: std::cell::Cell<bool>,
    /// by where a body begins: how wide its plug-in lays it out where lines have no width; `None` if it takes several lines even there
    bodies: std::cell::RefCell<crate::hash::Map<u32, Option<usize>>>,
}

/// Lays out what `walk` goes over, to stand at `at`, and again for as long as a run adds to [`Lines::grown`]: in a run that adds nothing, every shape was chosen by the one set,
/// and nothing proved a shape wrong. It ends, since the set only grows: after at most one run more than the text has bodies and `do`s, and within three runs if no body's number of lines turns on its place (spec §7.5). The first refusal that is met ends it.
/// A text that holds bodies has one run more, the first: with no width, to fill [`Lines::bodies`].
fn settled(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
    walk: impl FnOnce(&mut Annotator<'_>),
    plugins: &Plugins,
    stack: antt_terms::StackBudget,
    at: Place,
    text: Text,
    lines: &Lines,
) -> Result<String, SyntaxError> {
    let mut ann = annotate(toks, stack, walk, cst)?;
    ann.operators = lines.brought.to_vec();
    let moved = with_signs_at_their_operands(src, toks, &ann, text, lines);
    let toks = moved.as_ref().unwrap_or(toks);
    let run = || loop {
        let noted = lines.grown.borrow().len();
        let mut printer = Printer::new(src, toks, &ann, plugins, stack, at, text, lines);
        printer.run();
        if lines.grown.borrow().len() == noted || printer.refused.is_some() {
            return printer.finished();
        }
    };
    let unmeasured = |t: &crate::token::Token| {
        t.kind == TokKind::SyntaxBody && !lines.bodies.borrow().contains_key(&t.span.start)
    };
    if !lines.measuring.get() && toks.toks.iter().any(unmeasured) {
        lines.measuring.set(true);
        let measured = run();
        lines.measuring.set(false);
        measured?;
    }
    run()
}

/// `toks`, with the comments that part a sign ([`Plan::signs`]) from its second operand by a line's end put before the sign. Those on the line of the first operand
/// trail it, as in `A → -- c`; the others lead the sign. `None` if there are no such comments.
fn with_signs_at_their_operands(
    src: &str,
    toks: &Tokens,
    ann: &Ann,
    text: Text,
    lines: &Lines,
) -> Option<Tokens> {
    let ends_a_line = |x: &Trivium| matches!(x, Trivium::Comment(at) if at.text(src).starts_with("--") || at.text(src).contains('\n'));
    let comment = |x: &Trivium| matches!(x, Trivium::Comment(_));
    let parted = |k: usize| {
        toks.trailing(TokIx(k as u32)).iter().any(ends_a_line)
            || toks.leading(TokIx(k as u32 + 1)).iter().any(comment)
    };
    let may_be_a_sign = |k: usize| {
        matches!(
            toks.toks[k].kind,
            TokKind::Name | TokKind::Rw(Rw::Arrow | Rw::Times)
        )
    };
    if !(1..toks.len().saturating_sub(1)).any(|k| may_be_a_sign(k) && parted(k)) {
        return None;
    }
    let plan = plan::plan(src, toks, ann, text, WIDTH, lines);
    let mut signs = plan.signs().iter().filter(|&&k| parted(k)).peekable();
    signs.peek()?;
    let mut moved = toks.clone();
    for &k in signs {
        let [before, sign, operand] = &mut moved.toks[k - 1..=k + 1] else {
            unreachable!("a sign stands between two tokens")
        };
        // (the trivia stand in the order of the text, so the ranges of neighbors touch)
        let between = &src[before.span.end as usize..sign.span.start as usize];
        if !before.kind.is_virtual() && !between.contains('\n') {
            (before.trailing.1, sign.leading.0) = (sign.trailing.1, sign.trailing.1);
        }
        let end = operand.leading.1;
        (sign.leading.1, sign.trailing, operand.leading) = (end, (end, end), (end, end));
    }
    Some(moved)
}

/// [`format_term`], with what is shared by all that is formatted in the text.
fn format_term_in(
    src: &str,
    at: Span,
    syntax: &[SyntaxImport],
    plugins: &Plugins,
    place: Place,
    stack: antt_terms::StackBudget,
    lines: &Lines,
) -> Result<String, Refusal> {
    let laid_out = || -> Result<String, Refusal> {
        if !at.holds_in(src) {
            return Err(Refusal::no_place(at));
        }
        if let Some(s) = syntax
            .iter()
            .find(|s| plugins.of_module(&s.module).is_none())
        {
            return Err(crate::plugin::no_plugin_for(s).into());
        }
        let guests = crate::token::Guests::new(plugins, stack);
        let toks = match lines.from_the_stretch {
            true => crate::token::lex_stretch_for_spans(src, at, syntax, guests)?,
            false => {
                let map = lines.map.get_or_init(|| crate::span::LineMap::new(src));
                crate::token::lex_stretch(src, at, syntax, map, guests)?
            }
        };
        let toks = crate::layout::layout_term(src, toks)?;
        let (cst, e) = crate::parse::parse_term(src, &toks, 0, stack)?;
        let walk = |a: &mut Annotator<'_>| a.expr(e);
        let text = Text::Term;
        Ok(settled(
            src, &toks, &cst, walk, plugins, stack, place, text, lines,
        )?)
    };
    laid_out().inspect_err(|_| lines.refused.set(true))
}

/// What [`crate::plugin::Plugin::format`] is handed: where the body will stand, and the way back to
/// antt's formatter.
pub struct FmtScope<'a> {
    src: &'a str,
    syntax: &'a [SyntaxImport],
    plugins: &'a Plugins,
    stack: antt_terms::StackBudget,
    place: Place,
    lines: &'a Lines,
}

impl FmtScope<'_> {
    /// Where the body's first character will stand.
    pub fn place(&self) -> Place {
        self.place
    }

    /// How many columns a line of the text may hold.
    pub fn width(&self) -> usize {
        self.lines.width.unwrap_or(WIDTH)
    }

    /// [`crate::plugin::LexScope::antt`], for a plug-in that finds its way through a body again: where the
    /// antt text that begins at `from` ends.
    pub fn antt(&self, from: usize, until: &str) -> Result<usize, Refusal> {
        if !Span::at(from.min(u32::MAX as usize)).holds_in(self.src) {
            return Err(Refusal::no_place(Span::at(from.min(u32::MAX as usize))));
        }
        let guests = crate::token::Guests::new(self.plugins, self.stack);
        Ok(crate::token::antt_end(
            self.src,
            from,
            until,
            self.syntax,
            guests,
        )?)
    }

    /// The antt term written at `at`, a range of the one text, formatted ([`format_term`]) to stand
    /// at `place`. It may hold uses of syntax again, for each of which
    /// [`crate::plugin::Plugin::format`] is called before this returns. What comes back may END in a `--`
    /// comment of the term's: whatever is then written on the same line would be a part of the comment.
    pub fn term(&mut self, at: Span, place: Place) -> Result<String, Refusal> {
        format_term_in(
            self.src,
            at,
            self.syntax,
            self.plugins,
            place,
            self.stack,
            self.lines,
        )
    }
}

// --------------------------------------------------------------------------- annotations

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Sep {
    Bar,
    Semi,
    Comma,
}

impl Sep {
    fn kind(self) -> TokKind {
        match self {
            Sep::Bar => TokKind::Rw(Rw::Bar),
            Sep::Semi => TokKind::Semi,
            Sep::Comma => TokKind::Comma,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct GroupAnn {
    pub(crate) close: TokIx,
    pub(crate) sep: Option<Sep>,
    /// a space after the opener and before the closer (`[ ]`, `{! !}`, `record { f = e }`; an
    /// EMPTY brace group closes up: `record {}`)
    pub(crate) spaced: bool,
}

#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct TokAnn {
    pub(crate) group: Option<GroupAnn>,
    /// first token of an item of the innermost separated group
    pub(crate) item_start: bool,
    /// last token of such an item, and whether the item is the group's last
    pub(crate) item_end: bool,
    pub(crate) last_item: bool,
    /// first token of a layout-block item that wants a blank line before it
    pub(crate) blank_before: bool,
    /// a closer whose group is `spaced`
    pub(crate) spaced_closer: bool,
    /// stands tight against the token before it: the `{` of a `use` line's group, `a.b.{c}`, or a projection, `(g x).f`
    pub(crate) glued: bool,
    /// no token of antt's: text that is written as it stands, whatever it holds ([`laid_out`])
    pub(crate) as_it_stands: bool,
    /// the `where` that ends the head of a `module`, `data` or `record` declaration
    pub(crate) ends_a_head: bool,
}

/// What the printer knows of each token beyond the token: the side table of a text's `Tokens`.
pub(crate) struct Ann {
    pub(crate) toks: Vec<TokAnn>,
    /// the operators that are in scope though the tokens do not declare them
    pub(crate) operators: Vec<Operator>,
}

/// Tokens that no text was lexed into, laid out as a file's are: for whoever makes the tokens of `src` and their side table itself
/// ([`crate::print`]). They begin with the virtual token that opens the body and end with the one that ends the text; the separators
/// of separated groups are left out. The lines are indented by `indent` more than a file's. With the text comes the byte at which
/// each token was written.
pub(crate) fn laid_out(
    src: &str,
    toks: &Tokens,
    ann: &Ann,
    indent: usize,
    stack: antt_terms::StackBudget,
) -> Result<(String, Vec<u32>), SyntaxError> {
    let (lines, plugins) = (Lines::default(), Plugins::default());
    let at = Place { column: 0, indent };
    let mut printer = Printer::new(src, toks, ann, &plugins, stack, at, Text::File, &lines);
    printer.run();
    match printer.refused.take() {
        Some(refused) => Err(refused),
        None => Ok((printer.out, printer.written_at)),
    }
}

/// The annotations of what `walk` goes over: a file's declarations, or one term.
fn annotate(
    toks: &Tokens,
    stack: antt_terms::StackBudget,
    walk: impl FnOnce(&mut Annotator<'_>),
    cst: &Cst,
) -> Result<Ann, SyntaxError> {
    stack.check_thread();
    let mut a = Annotator {
        cst,
        toks,
        ann: Ann {
            toks: vec![TokAnn::default(); toks.len()],
            operators: Vec::new(),
        },
        stack,
        too_deep: None,
    };
    walk(&mut a);
    match a.too_deep {
        None => Ok(a.ann),
        Some(t) => Err(SyntaxError::too_deep(toks.span(t), stack.bytes())),
    }
}

struct Annotator<'a> {
    cst: &'a Cst,
    toks: &'a Tokens,
    ann: Ann,
    stack: antt_terms::StackBudget,
    /// where the walk ran out of stack, if it did: it has gone no further down since
    too_deep: Option<TokIx>,
}

/// What a declaration is, for the blank-line rule between block items.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum DeclSort {
    Fixity,
    Sig,
    /// an `unfolding` line
    Line,
    Def,
    Import,
    Other,
}

/// Whether a line of the sort `c` follows one of the sort `p` with no blank line between them.
pub(crate) fn together(p: DeclSort, c: DeclSort) -> bool {
    p == DeclSort::Fixity
        || (p == DeclSort::Sig && c == DeclSort::Def)
        || (p == DeclSort::Sig && c == DeclSort::Line)
        || (p == DeclSort::Line && c == DeclSort::Def)
        || (p == DeclSort::Def && c == DeclSort::Def)
        || (p == DeclSort::Import && c == DeclSort::Import)
}

impl Annotator<'_> {
    fn group(&mut self, open: TokIx, close: TokIx, sep: Option<Sep>, spaced: bool) {
        self.ann.toks[open.ix()].group = Some(GroupAnn { close, sep, spaced });
        self.ann.toks[close.ix()].spaced_closer = spaced;
    }

    fn item(&mut self, first: TokIx, last: TokIx, is_last: bool) {
        self.ann.toks[first.ix()].item_start = true;
        self.ann.toks[last.ix()].item_end = true;
        self.ann.toks[last.ix()].last_item = is_last;
    }

    /// Called on entry to each recursive function of the walk, with the first token of what it was
    /// given: whether the walk has run out of stack, here or earlier.
    fn gives_out(&mut self, first: TokIx) -> bool {
        if self.too_deep.is_none() && self.stack.exhausted() {
            self.too_deep = Some(first);
        }
        self.too_deep.is_some()
    }

    fn sort(&self, mut d: DeclId) -> DeclSort {
        while let Decl::Marked { inner, .. } = self.cst.decl(d) {
            d = *inner;
        }
        match self.cst.decl(d) {
            Decl::Fixity(_) => DeclSort::Fixity,
            Decl::Sig { .. } => DeclSort::Sig,
            Decl::Unfolding { .. } => DeclSort::Line,
            Decl::Def { .. } => DeclSort::Def,
            Decl::Use(_) | Decl::Mod { .. } | Decl::Open(_) => DeclSort::Import,
            it if it.is_the_module_line() || self.cst.is_scanned(d) => DeclSort::Import,
            _ => DeclSort::Other,
        }
    }

    /// A block of declarations: one blank line between items, except that a fixity line, a
    /// signature and the clauses after it, and consecutive `use`, `mod` and `open` lines (in any mix) stay together. Every
    /// definition follows its signature, so consecutive clauses are one function's (an operator
    /// clause `zero + n = n` does not even begin with the function's name, so nothing better
    /// than adjacency is available before scope checking).
    fn decl_block(&mut self, items: &[DeclId]) {
        for (k, &d) in items.iter().enumerate() {
            // (the `module` line may be the text's first)
            if k > 0 && self.cst.first_of_a_decl(d) > self.cst.first_of_a_decl(items[0]) {
                let together = together(self.sort(items[k - 1]), self.sort(d));
                let first = self.cst.first_of_a_decl(d);
                self.ann.toks[first.ix()].blank_before = !together;
            }
            self.decl(d);
        }
    }

    /// A `use` line's tree: each group a comma group, one item per entry. (A `from` line has none.)
    fn use_tree(&mut self, line: &UseDecl, tree: &UseTree) {
        if line.from.is_some() || self.gives_out(tree.span_tokens().0) {
            return;
        }
        if let UseTree::Group {
            open, items, close, ..
        } = tree
        {
            self.group(*open, *close, Some(Sep::Comma), false);
            self.ann.toks[open.ix()].glued = true;
            for (k, it) in items.iter().enumerate() {
                let it = line.item(*it);
                let (first, last) = it.span_tokens();
                self.item(first, last, k + 1 == items.len());
                self.use_tree(line, it);
            }
        }
    }

    /// `use {a, b as c, f.d, f.{…}}` of an `open`: comma groups, one item per entry.
    fn using_list(&mut self, u: &UsingList) {
        let bare = u.open == u.kw;
        if !bare {
            self.group(u.open, u.close, Some(Sep::Comma), false);
        }
        for g in &u.groups {
            self.group(g.open, g.close, Some(Sep::Comma), false);
        }
        let toks = self.toks;
        let behind_a_dot = |t: TokIx| toks.kind(TokIx(t.0 - 1)) == TokKind::Dot;
        // (by token: whether it stands in braces)
        let (mut open, mut braced) = (0, Vec::new());
        for t in (u.open.0..=u.close.0).map(TokIx) {
            self.ann.toks[t.ix()].glued = behind_a_dot(t);
            braced.push(open > 0);
            open += i32::from(toks.kind(t) == TokKind::LBrace);
            open -= i32::from(toks.kind(t) == TokKind::RBrace);
        }
        let names = u.items.iter().map(|it| (it.name, it.local()));
        for (mut first, last) in names.chain(u.groups.iter().map(|g| (g.field, g.close))) {
            while behind_a_dot(first) {
                first = TokIx(first.0 - 2);
            }
            let closes = |ahead: u32| self.toks.kind(TokIx(last.0 + ahead)) == TokKind::RBrace;
            let after_a_comma = self.toks.kind(TokIx(last.0 + 1)) == TokKind::Comma && closes(2);
            let is_last = closes(1) || after_a_comma;
            if braced[first.ix() - u.open.ix()] {
                self.item(first, last, is_last);
            }
        }
    }

    fn decl(&mut self, d: DeclId) {
        if self.gives_out(self.cst.first_of_a_decl(d)) {
            return;
        }
        let (cst, mut d) = (self.cst, d);
        // (marks are followed by a loop)
        while let Decl::Marked { inner, .. } = cst.decl(d) {
            d = *inner;
        }
        match cst.decl(d) {
            Decl::Fixity(_) | Decl::Unfolding { .. } => {}
            Decl::Bundle { names, last, .. } => {
                if self.toks.kind(*last) == TokKind::RParen {
                    self.group(TokIx(names[0].0 - 1), *last, Some(Sep::Comma), false);
                    for (k, &name) in names.iter().enumerate() {
                        self.item(name, name, k + 1 == names.len());
                    }
                }
            }
            Decl::Use(u) => {
                if let Some(it) = &u.applied {
                    if it.open < cst.expr_toks(it.whole).0 {
                        self.group(it.open, it.close, None, false);
                    }
                    self.expr(it.whole);
                }
                self.use_tree(u, &u.tree)
            }
            Decl::Mod { .. } => {}
            Decl::Open(o) => {
                self.expr(o.value);
                self.using_list(&o.using);
            }
            Decl::Ruleset { list, .. } => self.expr(*list),
            Decl::Sig { levels, ty, .. } => {
                self.level_params(levels.as_ref());
                self.expr(*ty);
            }
            Decl::Def { lhs, body, wh, .. } => {
                self.expr(*lhs);
                self.expr(*body);
                if let Some(b) = wh {
                    self.decl_block(&b.items);
                }
            }
            Decl::Data(dd) => {
                self.ann.toks[dd.cons.kw.ix()].ends_a_head = true;
                self.level_params(dd.levels.as_ref());
                self.binders(&dd.params);
                self.expr(dd.ty);
                for c in &dd.cons.items {
                    match c {
                        ConDecl::Con { ty, .. } => self.expr(*ty),
                        ConDecl::Fixity(_) => {}
                    }
                }
            }
            Decl::Record(rd) => {
                self.ann.toks[rd.fields.kw.ix()].ends_a_head = true;
                self.level_params(rd.levels.as_ref());
                self.binders(&rd.params);
                self.expr(rd.ty);
                for f in &rd.fields.items {
                    match f {
                        FieldDecl::Field { ty, opened, .. } => {
                            self.expr(*ty);
                            let list = opened.as_ref().and_then(|line| line.list.as_ref());
                            list.into_iter().for_each(|list| self.using_list(list));
                        }
                        FieldDecl::Fixity(_) => {}
                    }
                }
            }
            Decl::Mutual(b) => self.decl_block(&b.items),
            Decl::Module {
                underscore,
                own,
                again,
                levels,
                params,
                body,
                ..
            } => {
                again.iter().for_each(|it| self.lam_binder(it));
                self.ann.toks[body.kw.ix()].ends_a_head = underscore.or(*own).is_some();
                self.level_params(levels.as_ref());
                self.binders(params);
                self.decl_block(&body.items);
                if let Some(first) = body.items.first().filter(|_| underscore.is_none()) {
                    self.ann.toks[cst.first_of_a_decl(*first).ix()].blank_before = true;
                }
            }
            Decl::Marked { .. } => unreachable!("followed at the head"),
        }
    }

    fn levels(&mut self, (open, close): (TokIx, TokIx), levels: &[Level]) {
        self.group(open, close, Some(Sep::Comma), false);
        for (k, l) in levels.iter().enumerate() {
            let (first, last) = level_toks(l);
            self.item(first, last, k + 1 == levels.len());
            self.level(l);
        }
    }

    fn level_params(&mut self, l: Option<&LevelParams>) {
        if let Some(l) = l {
            self.group(l.open, l.close, None, false);
            for bound in &l.bounds {
                if let Some((open, close)) = bound.parentheses {
                    self.group(open, close, None, false);
                }
                self.level(&bound.least);
            }
        }
    }

    fn typed_binder(&mut self, t: &TypedBinder) {
        self.group(t.open, t.close, None, false);
        self.expr(t.ty);
    }

    fn binders(&mut self, bs: &[Binder]) {
        for b in bs {
            match b {
                Binder::Typed(t) | Binder::Implicit(t) => self.typed_binder(t),
                Binder::Cof { open, cof, close } => {
                    self.group(*open, *close, None, true);
                    self.cof(cof);
                }
            }
        }
    }

    fn exprs(&mut self, es: &[ExprId]) {
        for &e in es {
            self.expr(e);
        }
    }

    /// A tuple, or a list.
    fn tuple(&mut self, open: TokIx, elems: &[ExprId], close: TokIx) {
        let a_list = self.toks.kind(open) != TokKind::LParen;
        self.group(open, close, Some(Sep::Comma), a_list);
        for (k, &e) in elems.iter().enumerate() {
            let (first, last) = self.cst.expr_toks(e);
            self.item(first, last, k + 1 == elems.len());
            self.expr(e);
        }
    }

    fn expr(&mut self, e: ExprId) {
        if self.gives_out(self.cst.expr_toks(e).0) {
            return;
        }
        let cst = self.cst;
        match cst.expr(e) {
            Expr::Seq(items) => {
                for it in items {
                    self.item_(it);
                }
            }
            Expr::Lam { binders, body, .. } => {
                for b in binders {
                    self.lam_binder(b);
                }
                self.expr(*body);
            }
            Expr::Let {
                lhs, ty, val, body, ..
            } => {
                self.let_head(lhs, ty, *val);
                self.expr(*body);
            }
            Expr::Unfold { body, .. } => self.expr(*body),
            Expr::Do(block) => {
                for s in &block.items {
                    match s {
                        Stmt::Bind { binder, val, .. } => {
                            self.lam_binder(binder);
                            self.expr(*val);
                        }
                        Stmt::Let { lhs, ty, val, .. } => self.let_head(lhs, ty, *val),
                        Stmt::Expr(e) => self.expr(*e),
                    }
                }
            }
            Expr::Pi { binders, cod, .. } => {
                self.binders(binders);
                self.expr(*cod);
            }
            Expr::Arrow { dom, cod, .. } => {
                self.expr(*dom);
                self.expr(*cod);
            }
        }
    }

    fn lam_binder(&mut self, b: &LamBinder) {
        match b {
            LamBinder::Name(_) | LamBinder::Underscore(_) => {}
            LamBinder::Implicit { open, close, .. } => self.group(*open, *close, None, false),
            LamBinder::Typed(t) => self.typed_binder(t),
            LamBinder::Tuple { open, elems, close } => self.tuple(*open, elems, *close),
            LamBinder::Record {
                open,
                fields,
                close,
                ..
            } => self.record_fields(*open, fields, *close),
            LamBinder::Annotated {
                open,
                pat,
                ty,
                close,
                ..
            } => {
                self.group(*open, *close, None, false);
                match pat {
                    AnnotatedPat::Tuple { open, elems, close } => self.tuple(*open, elems, *close),
                    AnnotatedPat::Record {
                        open,
                        fields,
                        close,
                        ..
                    } => self.record_fields(*open, fields, *close),
                }
                self.expr(*ty);
            }
        }
    }

    /// The braces of `record { … }`: a value's, a type's or a pattern's.
    fn record_fields(&mut self, open: TokIx, fields: &[RecField], close: TokIx) {
        self.group(open, close, Some(Sep::Semi), true);
        let rest = self.toks.rest_before(close);
        for (k, f) in fields.iter().enumerate() {
            let last = k + 1 == fields.len() && rest.is_none();
            self.item(f.name, self.cst.expr_toks(f.val).1, last);
            self.expr(f.val);
        }
        if let Some(rest) = rest {
            self.item(rest, rest, true);
        }
    }

    /// `let lhs (: A)? = e`
    fn let_head(&mut self, lhs: &LetLhs, ty: &Option<(TokIx, ExprId)>, val: ExprId) {
        match lhs {
            LetLhs::Name(_) | LetLhs::Instance(_) => {}
            LetLhs::Tuple { open, elems, close } => self.tuple(*open, elems, *close),
            LetLhs::Record {
                open,
                fields,
                close,
                ..
            } => self.record_fields(*open, fields, *close),
        }
        if let Some((_, t)) = ty {
            self.expr(*t);
        }
        self.expr(val);
    }

    fn item_(&mut self, it: &Item) {
        match it {
            Item::Name(_)
            | Item::QName(_)
            | Item::Numeral(_)
            | Item::Text(_)
            | Item::Underscore(_)
            | Item::Hole(_)
            | Item::Syntax { .. }
            | Item::Times(_)
            | Item::I(_)
            | Item::F(_) => {}
            Item::Proj(t) => self.ann.toks[t.ix()].glued = true,
            Item::HoleFilled { open, inner, close } => {
                self.group(*open, *close, None, true);
                if let Some(e) = inner {
                    self.expr(*e);
                }
            }
            Item::SigmaBinder { binder, .. } => self.typed_binder(binder),
            Item::Paren { open, inner, close }
            | Item::Action {
                open, inner, close, ..
            } => {
                self.group(*open, *close, None, false);
                self.expr(*inner);
            }
            Item::Tail(e) => self.expr(*e),
            Item::Tuple { open, elems, close } | Item::List { open, elems, close } => {
                self.tuple(*open, elems, *close)
            }
            Item::CofParen { open, cof, close } => {
                self.group(*open, *close, None, false);
                self.cof(cof);
            }
            Item::CofBrack { open, cof, close } => {
                self.group(*open, *close, None, true);
                self.cof(cof);
            }
            Item::Sys(s) => {
                self.group(s.open, s.close, Some(Sep::Bar), true);
                for (k, f) in s.faces.iter().enumerate() {
                    self.item(
                        cof_toks(&f.cof).0,
                        self.cst.expr_toks(f.body).1,
                        k + 1 == s.faces.len(),
                    );
                    self.cof(&f.cof);
                    self.expr(f.body);
                }
            }
            Item::NamedArg {
                open, val, close, ..
            } => {
                self.group(*open, *close, None, false);
                self.expr(*val);
            }
            Item::InstancePun { open, close, .. } => self.group(*open, *close, None, false),
            Item::Levels {
                open,
                levels,
                close,
            } => self.levels((*open, *close), levels),
            Item::RecordLit {
                open,
                fields,
                close,
                ..
            }
            | Item::RecTy {
                open,
                fields,
                close,
                ..
            } => self.record_fields(*open, fields, *close),
            Item::RecordUpdate {
                of,
                open,
                fields,
                close,
                ..
            } => {
                self.expr(*of);
                self.record_fields(*open, fields, *close);
            }
            Item::Type { level, .. } => self.level(level),
            Item::Coe {
                r, s, line, body, ..
            } => {
                self.exprs(&[*r, *s]);
                self.line(line);
                self.expr(*body);
            }
            Item::Hcom {
                r, s, cap, tubes, ..
            } => {
                self.exprs(&[*r, *s, *cap]);
                self.tubes(tubes);
            }
            Item::Com {
                r,
                s,
                line,
                cap,
                tubes,
                ..
            } => {
                self.exprs(&[*r, *s]);
                self.line(line);
                self.expr(*cap);
                self.tubes(tubes);
            }
            Item::Elim {
                scrut,
                motives,
                cases,
                ..
            } => {
                if let Some(s) = scrut {
                    self.expr(*s);
                }
                if let Some((_, ms)) = motives {
                    self.exprs(ms);
                }
                self.group(cases.open, cases.close, Some(Sep::Bar), true);
                for (k, c) in cases.cases.iter().enumerate() {
                    self.item(
                        self.cst.expr_toks(c.lhs).0,
                        self.cst.expr_toks(c.body).1,
                        k + 1 == cases.cases.len(),
                    );
                    self.expr(c.lhs);
                    self.expr(c.body);
                }
            }
        }
    }

    fn line(&mut self, l: &Line) {
        self.group(l.open, l.close, None, false);
        self.expr(l.body);
    }

    fn tubes(&mut self, t: &Tubes) {
        self.group(t.open, t.close, Some(Sep::Bar), true);
        for (k, tb) in t.tubes.iter().enumerate() {
            self.item(
                cof_toks(&tb.cof).0,
                self.cst.expr_toks(tb.body).1,
                k + 1 == t.tubes.len(),
            );
            self.cof(&tb.cof);
            self.expr(tb.body);
        }
    }

    fn cof(&mut self, c: &Cof) {
        let mut work = vec![c];
        while let Some(c) = work.pop() {
            match c {
                Cof::Eq(..) | Cof::Var(_) => {}
                Cof::Joined(a, _, b) => work.extend([&**b, &**a]),
                Cof::Forall { body, .. } => work.push(body),
                Cof::Paren { open, inner, close } => {
                    self.group(*open, *close, None, false);
                    work.push(inner);
                }
            }
        }
    }

    fn level(&mut self, l: &Level) {
        let mut work = vec![l];
        while let Some(l) = work.pop() {
            match l {
                Level::Num(_) | Level::Var(_) => {}
                Level::Plus(a, _, _) => work.push(a),
                Level::Max(a, _, b) => work.extend([&**b, &**a]),
                Level::Paren { open, inner, close } => {
                    self.group(*open, *close, None, false);
                    work.push(inner);
                }
            }
        }
    }
}

// ------------------------------------------------------------------------------- printing

const BLOCK_INDENT: usize = 2;
const ITEM_INDENT: usize = 2;
const CONT_INDENT: usize = 4;
/// How much further in a piece stands that is broken off a line.
const STEP: usize = 2;
/// Past this margin the pieces of a term stand no further in, so that a deep nest keeps room on its lines.
const DEEPEST: usize = 60;

/// The margin of what is broken off a line whose pieces count from `base`.
fn further(base: usize) -> usize {
    if base + STEP > DEEPEST {
        base
    } else {
        base + STEP
    }
}

/// The most columns by which the formatter indents a line; a text that would be indented further is
/// refused ([`SyntaxErrorKind::ResourceLimit`]). Unbounded, a nest's layout grows with the square of
/// its depth (spec §7.5).
pub const MAX_INDENT: usize = 1000;

/// The refusal of a text whose line that begins with the token at `span` would be indented by
/// `indent` columns.
#[cold]
#[inline(never)]
fn indented_too_far(span: Span, indent: usize) -> SyntaxError {
    let finding = crate::matter::resource_limit::Finding::FormattingWouldIndentTooFar {
        columns: indent,
        most: MAX_INDENT,
    };
    SyntaxError {
        kind: SyntaxErrorKind::ResourceLimit,
        span,
        message: Message::of(finding),
    }
}

/// The error that blames `plugin`, which was asked to lay out the use of `import` at `whole`, for refusing it at no place of the text. (Out of line, as [`not_read_back`] is: the formatter
/// and a plug-in's call each other as deep as uses of syntax nest.)
#[cold]
#[inline(never)]
fn refused_at_no_place(
    whole: Span,
    import: &SyntaxImport,
    plugin: &dyn crate::plugin::Plugin,
    r: &Refusal,
) -> SyntaxError {
    SyntaxError::finds(whole, || {
        crate::matter::parse::Finding::PlugInRefusesToFormatAtNoPlace {
            syntax: crate::token::imported(import),
            plugin: crate::session::as_it_calls_itself(&plugin.describe()),
            start: r.at.start,
            end: r.at.end,
            saying: crate::token::said_of_a_use(r.message.to_string()),
        }
    })
}

/// The error that blames `plugin` for a body, given for the use of `import` at `whole`, that would not be read back as one.
#[cold]
#[inline(never)]
fn not_read_back(
    whole: Span,
    import: &SyntaxImport,
    plugin: &dyn crate::plugin::Plugin,
    why: NotReadBack,
) -> SyntaxError {
    SyntaxError::finds(whole, || {
        crate::matter::parse::Finding::PlugInFormatsABodyThatIsNotReadBack {
            syntax: crate::token::imported(import),
            plugin: crate::session::as_it_calls_itself(&plugin.describe()),
            why,
        }
    })
}

struct OpenGroup {
    ann: GroupAnn,
    /// how it is opened over several lines, if it is a separated group that does not fit on one
    opened: Option<Opens>,
    /// indentation of the output line holding the opener, and that line's [`Printer::base`]
    opener_line_indent: usize,
    base: usize,
    /// its items would stand past [`DEEPEST`]
    deep: bool,
    items_seen: u32,
}

impl OpenGroup {
    fn item_indent(&self) -> usize {
        match self.deep && self.ann.sep != Some(Sep::Bar) {
            true => self.opener_line_indent,
            false => self.opener_line_indent + ITEM_INDENT,
        }
    }

    fn shaped(&self) -> bool {
        self.opened.is_some()
    }
}

/// What a layout block was opened in.
struct Around {
    /// the block item that holds it ([`Printer::decl_indent`], [`Printer::decl_col`])
    decl_indent: usize,
    decl_col: u32,
    base: usize,
    /// how many groups were open
    groups: usize,
    /// `do` opened it, so the item that holds it may go on after it
    of_do: bool,
    /// it stays on `do`'s line, where it fits
    stays: bool,
    /// the source offset of its `do`, if it stays on a line that a plug-in began ([`Printer::ends_a_body`]): its column may be at or left of that of the block around it
    astray: Option<u32>,
}

/// A run of the plan that is broken.
#[derive(Clone, Copy)]
struct Broken {
    /// where its pieces stand
    margin: usize,
    /// the line on which the last of them began
    line: usize,
}

struct Printer<'a> {
    src: &'a str,
    toks: &'a Tokens,
    ann: &'a Ann,
    plan: Plan,
    /// how many runs of the plan have begun, and those that are broken
    begun: usize,
    broken: Vec<Option<Broken>>,
    /// the margin from which pieces count that are broken off the current line ([`further`])
    base: usize,
    /// The current line began behind a `=`, a `:` or their like, or with an operator: the token that follows that, and the margin at which its equals stand, which
    /// are the next operand's operator, the next binder group and the body of a `let`.
    fresh: Option<(TokIx, usize)>,
    /// a chain of operators has taken that margin
    chained: bool,
    /// the last `do` block fits on its line
    stays: bool,
    /// how many lines have been ended, and the column at which the next character will stand
    line: usize,
    column: usize,
    out: String,
    /// for each token, the byte of `out` at which it was written
    written_at: Vec<u32>,
    /// the bytes of `out` that each body of imported syntax takes
    bodies: Vec<std::ops::Range<usize>>,
    /// indentation of the current output line, and whether nothing is on it yet
    line_indent: usize,
    line_empty: bool,
    /// the current output line is the last line of a body of imported syntax, so it begins at a column that the plug-in chose. (Not set behind a body
    /// that this run adds to [`Lines::grown`]: the next run breaks the line otherwise.) So does the first line of a term that stands on such a line, left of [`Place::indent`].
    ends_a_body: bool,
    /// blank lines just emitted (to cap at one)
    blank_lines: u32,
    /// member indentation of each open layout block
    blocks: Vec<usize>,
    /// for each open layout block, what stood around it
    around: Vec<Around>,
    /// a `do` block has closed since the last token was written: its statements' indentation (of
    /// several, the outermost's)
    closed_do: Option<usize>,
    /// the source offset of such a block's `do`, if the block was [`Around::astray`] (of several, the outermost's)
    closed_astray: Option<u32>,
    groups: Vec<OpenGroup>,
    /// the block item (declaration) being printed: its output indentation and source column
    decl_indent: usize,
    decl_col: u32,
    /// the indentation that the block of the last layout keyword counts from: that of the line that holds the keyword, or of the
    /// head's first line ([`TokAnn::ends_a_head`])
    kw_line_indent: usize,
    /// the last real token printed, and whether an inline block comment is the last thing written
    prev: Option<TokIx>,
    after_comment: bool,
    /// trivia carried over to lead the next token (from skipped separators, or comments that
    /// could not stay on their line)
    pending: Vec<Trivium>,
    /// a line comment (or a block comment spanning lines) was just printed: the next token must
    /// start a line
    must_break: bool,
    /// the next real token starts a layout-block item
    item_next: bool,
    first_in_block: bool,
    /// who formats the bodies of imported syntax
    plugins: &'a Plugins,
    stack: antt_terms::StackBudget,
    /// the column at which `out` begins (not 0 for a term formatted by itself)
    start_column: usize,
    /// the indentation of the line that the term starts on; `None` for a file
    term_indent: Option<usize>,
    /// what is printed is the tree of a `use` line by itself, with no token `use`, and `package.` stands before its first token ([`format_use_tree`])
    rooted_tree: bool,
    /// why the text could not be formatted: nothing is printed after it
    refused: Option<SyntaxError>,
    /// the token that the printer is at, where a refusal for the layout itself is placed
    here: Span,
    lines: &'a Lines,
}

impl<'a> Printer<'a> {
    /// A printer of `toks`, whose output will stand at `at`: a whole file's, or one term's or tree's,
    /// which goes on with a line already begun.
    fn new(
        src: &'a str,
        toks: &'a Tokens,
        ann: &'a Ann,
        plugins: &'a Plugins,
        stack: antt_terms::StackBudget,
        at: Place,
        text: Text,
        lines: &'a Lines,
    ) -> Printer<'a> {
        let width = if lines.measuring.get() {
            usize::MAX / 2
        } else {
            lines.width.unwrap_or(WIDTH)
        };
        let plan = plan::plan(src, toks, ann, text, width, lines);
        let file = text == Text::File;
        // (a term that begins its line stands there as the body of a clause stands under its `=`)
        let alone = !file && at.column == at.indent;
        // (what the tokens cover, which for a term is not the text)
        let covered = match (toks.toks.first(), toks.toks.last()) {
            (Some(first), Some(last)) => (last.span.end - first.span.start) as usize,
            _ => 0,
        };
        Printer {
            src,
            toks,
            ann,
            begun: 0,
            broken: vec![None; plan.runs()],
            plan,
            base: at.indent + if alone { 0 } else { STEP },
            fresh: alone.then_some((TokIx(0), at.indent)),
            chained: false,
            stays: false,
            line: 0,
            column: at.column,
            out: String::with_capacity(covered + covered / 8),
            written_at: vec![0; toks.len()],
            bodies: Vec::new(),
            line_indent: at.indent,
            line_empty: file,
            ends_a_body: !file && at.column < at.indent,
            blank_lines: 0,
            blocks: Vec::new(),
            around: Vec::new(),
            closed_do: None,
            closed_astray: None,
            groups: Vec::new(),
            decl_indent: at.indent,
            decl_col: 0,
            kw_line_indent: 0,
            prev: None,
            after_comment: false,
            pending: Vec::new(),
            must_break: false,
            item_next: false,
            first_in_block: false,
            plugins,
            stack,
            start_column: at.column,
            term_indent: (!file).then_some(at.indent),
            rooted_tree: false,
            refused: None,
            here: toks.toks.first().map_or(Span::at(0), |t| t.span),
            lines,
        }
    }

    /// Everything printed, with no newline at the end.
    fn printed(mut self) -> Result<String, SyntaxError> {
        self.run();
        self.finished()
    }

    /// What [`Self::run`] has printed, with no newline at the end.
    fn finished(mut self) -> Result<String, SyntaxError> {
        if let Some(e) = self.refused.take() {
            return Err(e);
        }
        // no trailing whitespace, in block comments either, but in a body of imported syntax, which is its plug-in's
        if (self.out.split('\n')).all(|line| line.len() == line.trim_end().len()) {
            // (there is none: no copy is made of what may be a thousand times the text)
            self.out
                .truncate(self.out.strip_suffix('\n').unwrap_or(&self.out).len());
            return Ok(self.out);
        }
        let (mut bodies, mut at) = (self.bodies.iter().peekable(), 0);
        let trimmed: Vec<&str> = (self.out.lines())
            .map(|line| {
                let end = at + line.len();
                at = end + 1;
                while bodies.next_if(|body| body.end <= end).is_some() {}
                match bodies.peek().is_some_and(|body| body.start <= end) {
                    true => line,
                    false => line.trim_end(),
                }
            })
            .collect();
        Ok(trimmed.join("\n"))
    }

    /// The body `t` of imported syntax, whose opener was just written, as its plug-in formats it.
    fn syntax_body(&mut self, t: TokIx) -> Result<String, SyntaxError> {
        let (open, body, close) = (
            self.toks.span(TokIx(t.0 - 1)),
            self.toks.span(t),
            self.toks.span(TokIx(t.0 + 1)),
        );
        let k = (self.toks.syntax.iter())
            .position(|s| s.opens(open.text(self.src)))
            .expect("the lexer read the opener off this list");
        let import = &self.toks.syntax[k];
        let plugin =
            (self.plugins.of_module(&import.module)).expect("asked before anything is printed");
        let at = Bracket {
            module: &import.module,
            export: &import.export,
            file: None,
            src: self.src,
            written: self.src,
            whole: open.join(close),
            body,
        };
        let mut cx = FmtScope {
            src: self.src,
            syntax: &self.toks.syntax,
            plugins: self.plugins,
            stack: self.stack,
            place: Place {
                column: self.column,
                indent: self.line_indent,
            },
            lines: self.lines,
        };
        let new = plugin
            .format(&at, &mut cx)
            .map_err(|r| match r.at.holds_in(self.src) {
                true => SyntaxError::from(r),
                false => refused_at_no_place(at.whole, import, &**plugin, &r),
            })?;
        let opener = import.opener();
        let from = opener.len();
        let mut again = format!("{opener}{new}");
        let end = again.len();
        again += &import.close;
        // what comes back must read as one body again, or the file would be another file
        let guests = crate::token::Guests::new(self.plugins, self.stack);
        let wrong = if &*import.open == "{"
            && let Some(first @ ('-' | '!')) = new.chars().next()
        {
            Some(NotReadBack::BeginsATokenWithTheBrace {
                first: crate::parse::quoted(first.encode_utf8(&mut [0; 4])),
            })
        } else if let Some(c) = new.chars().find(|&c| antt_text::lexer::is_forbidden(c)) {
            Some(NotReadBack::HoldsAForbiddenCharacter {
                code_point: c as u32,
            })
        } else {
            match crate::plugin::extent(&again, Span::new(0, from), k, &self.toks.syntax, guests) {
                Ok(ends) if ends != end => Some(NotReadBack::EndsEarly {
                    after: ends - from,
                    of: end - from,
                }),
                Err(e) => Some(NotReadBack::Refused {
                    saying: crate::token::said_of_a_use(e.message.finding()),
                }),
                Ok(_) => None,
            }
        };
        let Some(wrong) = wrong else {
            return Ok(new);
        };
        Err(not_read_back(at.whole, import, &**plugin, wrong))
    }

    // ---- output primitives

    fn newline(&mut self, indent: usize) {
        let trimmed = self.out.trim_end_matches(' ').len();
        self.out.truncate(trimmed);
        if !self.out.is_empty() {
            self.out.push('\n');
        }
        if self.line_empty && !self.out.is_empty() {
            self.blank_lines += 1;
        } else {
            self.blank_lines = 0;
        }
        (self.line, self.column, self.fresh) = (self.line + 1, 0, None);
        self.line_indent = indent;
        self.line_empty = true;
        self.ends_a_body = false;
        self.must_break = false;
        self.after_comment = false;
    }

    /// End the current line and leave exactly one blank line.
    fn blank_line(&mut self, indent: usize) {
        if !self.line_empty {
            self.newline(indent);
        }
        if self.blank_lines == 0 && !self.out.is_empty() {
            self.newline(indent);
        }
        self.line_indent = indent;
    }

    /// Start a fresh line unless the current one is still empty.
    fn fresh_line(&mut self, indent: usize) {
        if self.line_empty {
            self.line_indent = indent;
        } else {
            self.newline(indent);
        }
    }

    /// Whether a line may be indented by `indent` columns ([`MAX_INDENT`]). If not, the text is
    /// refused at the token that the printer is at.
    fn fits(&mut self, indent: usize) -> bool {
        if indent > MAX_INDENT && self.refused.is_none() {
            self.refused = Some(indented_too_far(self.here, indent));
        }
        indent <= MAX_INDENT
    }

    fn write(&mut self, s: &str) {
        if self.line_empty {
            if !self.fits(self.line_indent) {
                return;
            }
            for _ in 0..self.line_indent {
                self.out.push(' ');
            }
            self.column = self.line_indent;
            self.line_empty = false;
            self.blank_lines = 0;
        }
        self.out.push_str(s);
        match s.rsplit_once('\n') {
            Some((_, last)) => (self.line, self.column) = (self.line + 1, last.chars().count()),
            None => self.column += s.chars().count(),
        }
    }

    /// [`Self::write`] of the comment at `at`, where a refusal of the line that it begins is placed.
    fn write_comment(&mut self, at: Span, text: &str) {
        let token = std::mem::replace(&mut self.here, at);
        self.write(text);
        self.here = token;
    }

    fn space(&mut self) {
        // (the caller has placed a term's first character)
        if !self.line_empty && !self.out.is_empty() && !self.out.ends_with(' ') {
            self.out.push(' ');
            self.column += 1;
        }
    }

    /// The line so far ends in a tight opener (`(`, `⦃` or a non-record `{`): nothing written right
    /// after it takes a space.
    fn at_tight_open(&self) -> bool {
        !self.line_empty
            && self.out.ends_with(['(', '{', '⦃'])
            && self.prev.is_some_and(|p| {
                matches!(
                    self.toks.kind(p),
                    TokKind::LParen | TokKind::LBrace | TokKind::LInstance
                ) && !self.ann.toks[p.ix()].group.is_some_and(|g| g.spaced)
            })
    }

    // ---- the loop

    fn run(&mut self) {
        // (the caller began a term's first line, so `write` never asks about its indentation)
        self.fits(self.line_indent);
        for i in 0..self.toks.len() {
            if self.refused.is_some() {
                return;
            }
            let t = TokIx(i as u32);
            let tok = *self.toks.get(t);
            self.here = tok.span;
            // A `do` block's column matters only if a later line begins while it is open, so one that its bracket ends is not noted: [`crate::layout`],
            // rule (5).
            if !matches!(tok.kind, TokKind::VOpen | TokKind::VSep | TokKind::VClose)
                && let Some(block) = self.closed_astray.take()
                && !tok.kind.closes_bracket()
                && !self.is_separator_here(tok.kind)
                && !self.lines.measuring.get()
            {
                self.lines.grown.borrow_mut().insert(block);
            }
            match tok.kind {
                TokKind::VOpen => {
                    // members sit two past the line that the keyword counts as standing on (the file's own at the indentation that the printer was given)
                    let indent = if i == 0 {
                        self.decl_indent
                    } else {
                        self.kw_line_indent + BLOCK_INDENT
                    };
                    self.blocks.push(indent);
                    let kw = (self.prev).filter(|&p| self.toks.kind(p) == TokKind::Rw(Rw::Do));
                    let stays = kw.is_some() && self.stays;
                    self.around.push(Around {
                        decl_indent: self.decl_indent,
                        decl_col: self.decl_col,
                        base: self.base,
                        groups: self.groups.len(),
                        of_do: kw.is_some(),
                        stays,
                        astray: kw
                            .filter(|_| stays && self.ends_a_body)
                            .map(|kw| self.toks.span(kw).start),
                    });
                    self.item_next = !stays;
                    self.first_in_block = !stays;
                }
                TokKind::VSep if self.around.last().is_some_and(|a| a.stays) => {
                    self.write(";");
                    self.after_comment = false;
                }
                TokKind::VSep => self.item_next = true,
                TokKind::VClose => {
                    // back in the enclosing block, after the item that held this one
                    let indent = self.blocks.pop().expect("a block was open");
                    let around = self.around.pop().expect("one for each block");
                    if around.of_do {
                        // …or still in that item
                        (self.decl_indent, self.decl_col) = (around.decl_indent, around.decl_col);
                        self.base = around.base;
                        self.closed_do = Some(indent);
                        self.closed_astray = around.astray.or(self.closed_astray);
                    }
                    self.item_next = false;
                    self.first_in_block = false;
                }
                TokKind::Eof => {
                    let mut trivia = std::mem::take(&mut self.pending);
                    trivia.extend_from_slice(self.toks.leading(t));
                    if let Some(indent) = self.term_indent {
                        // (at column 0 a comment would stand outside the declaration that holds the term)
                        self.comments_on_lines(&trivia, indent + CONT_INDENT);
                    } else {
                        let file_col = self.toks.toks[0].col;
                        let trivia = self.hanging_comments(&trivia, file_col, 0);
                        if trivia.iter().any(|x| matches!(x, Trivium::Comment(_))) {
                            self.blank_line(0);
                            self.comments_on_lines(trivia, 0);
                        }
                    }
                    if !self.out.is_empty() {
                        let trimmed = self.out.trim_end_matches([' ', '\n']).len();
                        self.out.truncate(trimmed);
                        self.out.push('\n');
                    }
                }
                _ => self.real(t),
            }
        }
    }

    fn is_separator_here(&self, kind: TokKind) -> bool {
        self.groups
            .last()
            .and_then(|g| g.ann.sep)
            .is_some_and(|s| s.kind() == kind)
    }

    fn real(&mut self, t: TokIx) {
        let tok = *self.toks.get(t);
        let ann = self.ann.toks[t.ix()];

        // the body of imported syntax is not antt's to lay out: it goes right after the opener as
        // its plug-in gives it, and the closer right after it
        if matches!(tok.kind, TokKind::SyntaxBody | TokKind::SyntaxClose) {
            return self.of_syntax(t);
        }

        // a `;` between two statements, of a block that does not stay on its line, is dropped: each
        // statement gets a line of its own, which parts them as the `;` did. (It is the block's if no
        // group was opened since.)
        let new_line_instead = tok.kind == TokKind::Semi
            && (self.around.last())
                .is_some_and(|a| a.of_do && !a.stays && a.groups == self.groups.len());
        self.item_next |= new_line_instead;
        // (in a block that stays, the comments behind a `;` go before it: they belong to the statement that it ends)
        if tok.kind == TokKind::Semi && !new_line_instead && !self.is_separator_here(tok.kind) {
            self.inline_comments(self.toks.trailing(t));
            self.write(";");
            (self.after_comment, self.prev) = (false, Some(t));
            return;
        }

        // separators of separated groups are regenerated, not copied; their comments move on
        if new_line_instead
            || ends_a_bare_list(self.toks, t.ix())
            || matches!(
                tok.kind,
                TokKind::Rw(Rw::Bar) | TokKind::Semi | TokKind::Comma
            ) && self.is_separator_here(tok.kind)
        {
            // comments around a `|` belong to the item after it; a comment after `;`/`,` stays
            // on the previous item's line when it can and nothing is waiting to precede it —
            // otherwise everything leads the next item, in source order
            self.pending.extend_from_slice(self.toks.leading(t));
            let inline_ok = tok.kind != TokKind::Rw(Rw::Bar)
                && !self.must_break
                && !self
                    .pending
                    .iter()
                    .any(|x| matches!(x, Trivium::Comment(_)));
            if inline_ok {
                self.inline_comments(self.toks.trailing(t));
            } else {
                self.pending.extend_from_slice(self.toks.trailing(t));
            }
            return;
        }

        let mut trivia = std::mem::take(&mut self.pending);
        trivia.extend_from_slice(self.toks.leading(t));
        let has_comment = trivia.iter().any(|x| matches!(x, Trivium::Comment(_)));

        let closes_shaped = tok.kind.closes_bracket()
            && self
                .groups
                .last()
                .is_some_and(|g| g.shaped() && g.ann.close == t);

        if self.item_next {
            // a layout-block item (declaration, constructor, field, statement)
            self.item_next = false;
            let indent = *self.blocks.last().expect("inside a block");
            let trivia = self.hanging_comments(&trivia, tok.col, indent);
            if ann.blank_before && !self.first_in_block {
                self.blank_line(indent);
            } else {
                self.fresh_line(indent);
            }
            self.first_in_block = false;
            self.comments_on_lines(trivia, indent);
            self.fresh_line(indent);
            self.decl_indent = indent;
            self.decl_col = tok.col;
            self.base = indent + STEP;
        } else if closes_shaped {
            let g = self.groups.last().expect("closing an open group");
            let (item_indent, opener_indent) = (g.item_indent(), g.opener_line_indent);
            self.base = g.base;
            if has_comment {
                self.fresh_line(item_indent);
                self.comments_on_lines(&trivia, item_indent);
            }
            self.fresh_line(opener_indent);
        } else if ann.item_start && self.groups.last().is_some_and(|g| g.shaped()) {
            // an item of a multi-line separated group: its own line
            let g = self.groups.last_mut().expect("inside a group");
            let (indent, sep) = (g.item_indent(), g.ann.sep);
            let filled = g.opened == Some(Opens::Filled) && g.items_seen > 0;
            g.items_seen += 1;
            if filled && !self.plan.must_begin_a_line(t) && self.plan.fits_from(self.room(1), t) {
                self.space();
            } else {
                self.fresh_line(indent);
                self.comments_on_lines(&trivia, indent);
                self.fresh_line(indent);
            }
            if sep == Some(Sep::Bar) {
                self.write("| ");
            }
            self.base = match sep {
                Some(Sep::Bar) => indent + STEP,
                _ => further(indent),
            };
        } else {
            // inside a line, or at the head of a continuation line; on one line only `|` is
            // written between items (`;` and `,` went at the end of the previous item)
            let sep_before = if ann.item_start {
                let g = self.groups.last_mut().expect("inside a group");
                let first = g.items_seen == 0;
                g.items_seen += 1;
                if first { None } else { g.ann.sep }
            } else {
                None
            };
            let must = self.plan.must_begin_a_line(t)
                || self.must_break
                || (has_comment && self.prev.is_some() && self.line_breaking_comment(&trivia));
            let joint = self.broken_at(t, must);
            let is_where = tok.kind == TokKind::Rw(Rw::Where);
            if must || joint.is_some() || (is_where && !ann.ends_a_head) {
                let indent = match joint {
                    _ if is_where => self.decl_indent + BLOCK_INDENT,
                    Some((_, margin)) => margin,
                    None => further(self.base),
                };
                // what goes on after a `do` block must not be read as part of its last statement
                // (at the statements' own column it ends the block: a `where`, an `in`, a `let`'s `=`,
                // an `open`'s `use` by §2.2 (5c), a closer by (5b); a name has to stand left of it)
                let left = usize::from(tok.kind == TokKind::Name);
                let indent = self.closed_do.map_or(indent, |c| indent.min(c - left));
                self.fresh_line(indent);
                self.comments_on_lines(&trivia, indent);
                self.fresh_line(indent);
                if sep_before == Some(Sep::Bar) {
                    self.write("| ");
                }
                if let Some((shape, _)) = joint {
                    self.begins_a_piece(t, shape, indent);
                }
            } else {
                if sep_before == Some(Sep::Bar) {
                    self.space();
                    self.write("|");
                }
                // block comments with no line break around them stay inline
                self.inline_comments(&trivia);
                if self.must_break {
                    // …unless one spanned lines: then this token starts a continuation line
                    let indent = further(self.base);
                    self.fresh_line(indent);
                    let rest = std::mem::take(&mut self.pending);
                    self.comments_on_lines(&rest, indent);
                    self.fresh_line(indent);
                } else if self.wants_space_before(t) {
                    self.space();
                }
            }
        }

        let begins_its_line = self.line_empty;
        // (the line's indentation, if the token begins the line)
        self.write("");
        self.begin_runs(t, begins_its_line);
        let column = self.room(0);
        // (the lexer leaves `package.` out of the path's token right behind `use`)
        let kind = |p: TokIx| self.toks.get(p).kind;
        let before = (self.prev)
            .and_then(|p| p.0.checked_sub(u32::from(kind(p) == TokKind::LParen)))
            .map(TokIx);
        let behind_use = before.is_some_and(|p| matches!(kind(p), TokKind::Rw(Rw::Use | Rw::From)));
        if (behind_use && crate::token::behind_package(self.src, tok.span))
            || (self.prev.is_none() && self.rooted_tree)
        {
            self.write("package.");
        }
        self.written_at[t.ix()] = self.out.len() as u32;
        self.write(&spelled(self.src, self.toks, self.ann, t));
        self.after_comment = false;
        if let Some(g) = ann.group {
            self.groups.push(OpenGroup {
                ann: g,
                opened: g.sep.and_then(|_| self.plan.opened(column, t, g.close)),
                opener_line_indent: self.line_indent,
                // (not at the column of the block's own items)
                deep: self.line_indent + ITEM_INDENT > DEEPEST
                    && self.line_indent > self.decl_indent,
                base: self.base,
                items_seen: 0,
            });
        } else if tok.kind.closes_bracket() && self.groups.last().is_some_and(|g| g.ann.close == t)
        {
            self.groups.pop();
        } else {
            debug_assert!(
                !tok.kind.opens_bracket(),
                "an opener the annotator did not register"
            );
        }
        if let TokKind::Rw(r) = tok.kind
            && r.opens_block()
        {
            // (Breaking a head does not move its block: a `where` that ends a head at the end of a continuation line counts as
            // standing on the head's first line. One on a line of its own counts as that line.)
            self.kw_line_indent = match ann.ends_a_head && !begins_its_line {
                true => self.decl_indent,
                false => self.line_indent,
            };
            self.stays = r == Rw::Do && self.plan.fits_from(column, t);
        }
        self.prev = Some(t);
        self.written(t);
    }

    /// The body or the closer `t` of a use of imported syntax.
    #[inline(never)]
    fn of_syntax(&mut self, t: TokIx) {
        let tok = *self.toks.get(t);
        match tok.kind {
            TokKind::SyntaxBody => match self.syntax_body(t) {
                Ok(body) => {
                    // (on several lines, inside what is being laid out on one: [`settled`])
                    let several = body.contains('\n');
                    let grown = several
                        && (self.around.iter().any(|a| a.stays)
                            || (self.groups.iter()).any(|g| g.ann.sep.is_some() && !g.shaped()));
                    if self.lines.measuring.get() {
                        let width = (!several).then(|| body.chars().count());
                        self.lines.bodies.borrow_mut().insert(tok.span.start, width);
                    } else if grown {
                        self.lines.grown.borrow_mut().insert(tok.span.start);
                    }
                    self.write(&body);
                    (self.bodies).push(self.out.len().saturating_sub(body.len())..self.out.len());
                    if several {
                        self.ends_a_body = !grown;
                    }
                }
                Err(e) => self.refused = Some(e),
            },
            _ => self.write(tok.span.text(self.src)),
        }
        self.after_comment = false;
        self.prev = Some(t);
        self.written(t);
    }

    /// What follows every token written, whoever laid it out.
    #[inline(always)]
    fn written(&mut self, t: TokIx) {
        self.closed_do = None;
        let ann = self.ann.toks[t.ix()];
        // the end of a field, component or list element: its `;`/`,` goes here, before any
        // trailing comment — always in the multi-line shape, between items on one line
        if ann.item_end
            && let Some(g) = self.groups.last()
            && let Some(sep @ (Sep::Semi | Sep::Comma)) = g.ann.sep
            && (g.shaped() || !ann.last_item)
        {
            self.write(if sep == Sep::Semi { ";" } else { "," });
        }
        self.inline_comments(self.toks.trailing(t));
    }

    /// [`Plan::room`] of the current line, `more` columns further on.
    fn room(&self, more: usize) -> Option<usize> {
        self.plan.room(self.line_indent, self.column + more)
    }

    /// The shape of the run that is broken before `t`, and the margin at which `t` then stands. `must`: `t` begins a line in any case.
    fn broken_at(&self, t: TokIx, must: bool) -> Option<(Shape, usize)> {
        let run = self.plan.joint(t)?;
        let broken = self.broken[run]?;
        // (where pieces fill the lines, one that follows a piece of several lines begins its own)
        let goes_on =
            !must && broken.line == self.line && self.plan.goes_on(self.room(0), broken.margin, t);
        (!goes_on).then_some((self.plan.shape(run), broken.margin))
    }

    /// `t` begins a line, at `margin`, as a piece of a run of this shape.
    fn begins_a_piece(&mut self, t: TokIx, shape: Shape, margin: usize) {
        (self.base, self.fresh) = match shape {
            Shape::Head | Shape::Body | Shape::Bound | Shape::Opened => (margin, Some((t, margin))),
            Shape::Chain => (further(margin), Some((TokIx(t.0 + 1), further(margin)))),
            Shape::Spine | Shape::Row => (margin, None),
        };
        self.chained = false;
    }

    /// Decides of each run that begins with `t` whether it is broken.
    fn begin_runs(&mut self, t: TokIx, begins_its_line: bool) {
        if let Some(run) = self.plan.joint(t)
            && let Some(broken) = &mut self.broken[run]
        {
            broken.line = self.line;
        }
        while let Some(run) = self.plan.begins(self.begun, t) {
            self.begun += 1;
            let shape = self.plan.shape(run);
            let level = self.fresh.filter(|&(first, margin)| match shape {
                Shape::Chain => first == t && !self.chained,
                Shape::Row | Shape::Body => first == t,
                Shape::Bound => margin == self.line_indent,
                Shape::Head | Shape::Opened | Shape::Spine => false,
            });
            let leads = begins_its_line || self.fresh.is_some_and(|(first, _)| first == t);
            if shape == Shape::Opened && leads {
                continue;
            }
            let lambda = shape == Shape::Head && self.toks.kind(t) == TokKind::Rw(Rw::Lambda);
            // (on a line that an operator leads, the body of a λ counts from the operator, so that a chain of continuations drifts by one step for each; but not out of a bracket)
            let bare = |(first, _): (TokIx, usize)| !self.toks.kind(first).opens_bracket();
            let base = match lambda && self.fresh.is_some_and(bare) {
                true => self.base.min(self.line_indent),
                false => self.base,
            };
            let margin = level.map_or(further(base), |(_, margin)| margin);
            if self.plan.is_broken(run, self.room(0), margin) {
                let line = self.line;
                self.broken[run] = Some(Broken { margin, line });
                self.base = margin;
                self.chained |= shape == Shape::Chain;
            }
        }
    }

    /// Print comments within the current line: a block comment one space out, a line comment
    /// two spaces out. Nothing can follow a line comment, or a block comment that spans lines,
    /// so once one is written the rest wait in `pending` to lead the next token on its own line
    /// — the same path they take when the output is formatted again.
    fn inline_comments(&mut self, trivia: &[Trivium]) {
        for &tr in trivia {
            let Trivium::Comment(sp) = tr else { continue };
            if self.must_break {
                self.pending.push(tr);
                continue;
            }
            let text = sp.text(self.src);
            if text.starts_with("--") {
                if self.out.is_empty() {
                    // a term's first character; right behind `{` or a name of the caller's, `--` would not begin a comment
                    if self.term_indent.is_some_and(|i| i < self.start_column) {
                        self.write(" ");
                    }
                } else if !self.line_empty {
                    self.write(if self.at_tight_open() { " " } else { "  " });
                }
                self.write_comment(sp, text.trim_end());
                self.must_break = true;
            } else {
                if !self.at_tight_open() {
                    self.space();
                }
                self.write_comment(sp, text);
                self.after_comment = true;
                self.must_break = text.contains('\n');
            }
        }
    }

    /// Comments on their own lines between two block items, indented deeper than the item they
    /// precede, read as hanging off the item before ("-- …continued" under a clause's trailing
    /// comment): print that prefix of `trivia` now — as continuation lines of the previous item
    /// if they were also deeper than it, else at its own indentation — and return the rest,
    /// which leads the next item, at `next_indent`.
    fn hanging_comments<'t>(
        &mut self,
        trivia: &'t [Trivium],
        next_col: u32,
        next_indent: usize,
    ) -> &'t [Trivium] {
        // nothing hangs before the first item of a file or block: a comment right after
        // `where` introduces what follows
        if self.prev.is_none() || self.first_in_block {
            return trivia;
        }
        // (Statements behind a `;` begin at any column. In one block a comment hangs only if it is deeper than both items: at their indentation it would lead the next.)
        let next_col = match self.decl_indent > next_indent {
            true => next_col,
            false => next_col.max(self.decl_col),
        };
        // blank lines among them neither stop the run nor survive it (they are inside the previous
        // declaration, where user blank lines are dropped); trailing ones front the next item
        let run = trivia
            .iter()
            .take_while(|tr| match tr {
                Trivium::Comment(sp) => self.source_col(sp.start) > next_col,
                Trivium::Blank(_) => true,
            })
            .count();
        let hanging = trivia[..run]
            .iter()
            .rposition(|tr| matches!(tr, Trivium::Comment(_)))
            .map_or(0, |k| k + 1);
        for tr in &trivia[..hanging] {
            let Trivium::Comment(sp) = *tr else { continue };
            let indent = if self.source_col(sp.start) > self.decl_col {
                self.decl_indent + CONT_INDENT
            } else {
                self.decl_indent
            };
            self.comments_on_lines(std::slice::from_ref(tr), indent);
        }
        &trivia[hanging..]
    }

    /// 0-based code-point column of a byte offset in the source.
    fn source_col(&self, off: u32) -> u32 {
        let before = &self.src[..off as usize];
        let line_start = before.rfind('\n').map_or(0, |k| k + 1);
        before[line_start..].chars().count() as u32
    }

    /// Does this trivia hold a line comment (which must stand on its own line when it does not
    /// trail a token)? Used only when no line break precedes.
    fn line_breaking_comment(&self, trivia: &[Trivium]) -> bool {
        trivia
            .iter()
            .any(|tr| matches!(tr, Trivium::Comment(sp) if sp.text(self.src).starts_with("--")))
    }

    /// Print the comments of `trivia` each on its own line at `indent`; a blank-line run the
    /// user left *after* a comment survives as one blank line, one before the first does not
    /// (the blank-line rule between declarations has already spoken).
    fn comments_on_lines(&mut self, trivia: &[Trivium], indent: usize) {
        let mut seen_comment = false;
        for tr in trivia {
            match *tr {
                Trivium::Comment(sp) => {
                    self.fresh_line(indent);
                    let text = sp.text(self.src).trim_end();
                    self.write_comment(sp, text);
                    self.newline(indent);
                    seen_comment = true;
                }
                Trivium::Blank(_) if seen_comment => self.blank_line(indent),
                Trivium::Blank(_) => {}
            }
        }
    }

    /// One space between adjacent tokens on a line, except inside parentheses and argument
    /// braces, before `,` `;` and a dot, and between the dot and the brace of `use a.b.{c}`.
    fn wants_space_before(&self, t: TokIx) -> bool {
        if self.line_empty {
            return false;
        }
        // (a term's first token: only a comment can stand before it on its line)
        let Some(p) = self.prev else {
            return self.after_comment;
        };
        space_between(self.src, self.toks, self.ann, p, t, self.after_comment)
    }
}

/// Whether the token `k` is the comma behind the last name of a list that has no braces. The formatter drops it.
pub(crate) fn ends_a_bare_list(toks: &Tokens, k: usize) -> bool {
    toks.toks[k].kind == TokKind::Comma
        && matches!(
            toks.toks[k + 1].kind,
            TokKind::VSep | TokKind::VClose | TokKind::Eof
        )
}

/// Whether a space stands between the tokens `p` and `t` on one line. `after_comment`: a block comment stands between them.
fn space_between(
    src: &str,
    toks: &Tokens,
    ann: &Ann,
    p: TokIx,
    t: TokIx,
    after_comment: bool,
) -> bool {
    let prev = toks.get(p);
    let cur = toks.get(t);
    let prev_ann = ann.toks[p.ix()];
    let cur_ann = ann.toks[t.ix()];
    let (prev_text, cur_text) = (prev.span.text(src), cur.span.text(src));
    // (text that is written as it stands brings its own white space)
    if (prev_ann.as_it_stands && prev_text.ends_with(char::is_whitespace))
        || (cur_ann.as_it_stands && cur_text.starts_with(char::is_whitespace))
    {
        return false;
    }
    // `{` glued to a name beginning `!` or `-` would re-lex as `{!` or `{-`, and a name
    // ending `!` glued to `}` as `!}` inside a hole: those keep their space even inside braces.
    // (A name ending `-` may touch its `}`: these are a file's own tokens, so none of them is inside a comment.)
    let digraph = (prev.kind == TokKind::LBrace
        && cur_text.starts_with(antt_text::show::open_brace_needs_a_space_before))
        || (cur.kind == TokKind::RBrace && prev_text.ends_with('!'));
    // an EMPTY group closes up even when spaced: `record {}`, the zero-field record literal
    let empty_group = prev.kind == TokKind::LBrace
        && cur.kind == TokKind::RBrace
        && prev_ann.group.is_some_and(|g| g.close == t);
    let tight_open = (matches!(
        prev.kind,
        TokKind::LParen | TokKind::LBrace | TokKind::LInstance
    ) && !prev_ann.group.is_some_and(|g| g.spaced)
        && !after_comment)
        || empty_group;
    let tight_close = matches!(
        cur.kind,
        TokKind::RParen | TokKind::RBrace | TokKind::RInstance
    ) && !cur_ann.spaced_closer;
    let attach_left =
        matches!(cur.kind, TokKind::Comma | TokKind::Semi | TokKind::Dot) || cur_ann.glued;
    digraph || !(tight_open || tight_close || attach_left)
}

/// The token `t` as it is written.
fn spelled<'a>(src: &'a str, toks: &Tokens, ann: &Ann, t: TokIx) -> Cow<'a, str> {
    match ann.toks[t.ix()].as_it_stands {
        true => toks.span(t).text(src).into(),
        false => in_its_one_spelling(src, toks, t),
    }
}

/// The token `t`, one of antt's, as the formatter writes it.
pub(crate) fn in_its_one_spelling<'a>(src: &'a str, toks: &Tokens, t: TokIx) -> Cow<'a, str> {
    let tok = toks.get(t);
    let text = tok.span.text(src);
    if tok.kind == TokKind::Text {
        // (a quoted text has one spelling)
        let spelled = antt_text::quoted::read(text).expect("the lexer read it");
        antt_text::quoted::write(&spelled).into()
    } else if tok.kind == TokKind::Comma {
        // (it may stand at a `∷`: [`lists`])
        ",".into()
    } else if tok.kind == TokKind::SyntaxOpen {
        // (an opener has one spelling: one space after its word, `quote {`)
        let import = (toks.syntax.iter()).find(|s| s.opens(text));
        (import
            .expect("the lexer read the opener off this list")
            .opener())
        .into()
    } else if tok.kind == TokKind::Name && text.contains([' ', '(', '{']) {
        // (on a `use` line, the name of a syntax that stands behind a word, which has one spelling too: `quote {◌}`)
        crate::token::syntax_name_spelled(text).into()
    } else if let Some(rest) = text.strip_prefix('\'')
        && (rest.is_empty() || rest.starts_with('.'))
        && matches!(tok.kind, TokKind::Name | TokKind::QName)
    {
        // (behind the name `b'` and one space the bare name `'` would close a byte literal)
        format!("«'»{rest}").into()
    } else {
        // (Every other token is written as it stands. A numeral is one of them: its base, its `_`s, its leading zeros and the case of its hexadecimal digits are its writer's.)
        text.into()
    }
}
