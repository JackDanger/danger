// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The normal form of a term: one that the text has, or one that is read at a hole or in a new declaration.

use super::{Edit, Surface, SurfaceAnalysis, cut_by, recovery};
use crate::elab::InfoKind;
use crate::scope::ResKind;
use crate::session::{CheckOptions, Computing, TermAsked};
use crate::span::Span;

/// What [`Surface::normal_form`] gives.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NormalForm {
    /// the term that was computed, if the text has it
    pub of: Option<antt_ide::Span>,
    /// Written for the term's place. A term that reads differently in the cases that its clause covers has its forms between ` ∣ `.
    pub text: String,
    /// if `text` is only a beginning
    pub cut: Option<antt_ide::Cut>,
    /// some proof was left as it stands ([`Computing::proofs`])
    pub proofs_left: bool,
}

impl Surface {
    /// The normal form of `typed`, read at the hole that touches `at`, or else at the end of the `module _` block around `at`, or of the text. Without `typed`: of the term in that hole, or of the term
    /// that `at` chooses, as in [`antt_ide::Analysis::type_of`], or of the definition whose name is there. `seen` is this front end's analysis of `text`. It costs a check of the text,
    /// and at times a second, over the cache's records as under [`Surface::types_within`]; with [`Computing::abstract_definitions`] the check loads its imports whole. `Err`: why there is none, in words.
    pub fn normal_form(
        &self,
        file: (&str, &str),
        seen: &SurfaceAnalysis,
        at: antt_ide::Span,
        typed: Option<&str>,
        how: Computing,
    ) -> Result<NormalForm, String> {
        let text = file.1;
        let chosen = Span::new(at.start as usize, at.end as usize);
        if !chosen.holds_in(text) {
            return Err(NO_TERM.to_owned());
        }
        let hole = seen.hole_at(chosen.start).map(|it| it.0);
        let hole = hole.filter(|hole| typed.is_some() || chosen.end <= hole.end);
        if hole.is_some() || seen.touches_a_hole(text, chosen.start) {
            seen.written_hole_at(chosen.start)?;
        }
        let plain = recovery::without_comments(text);
        let last = end_of_the_block(&plain, chosen.start as usize);
        if let Some(term) = typed {
            let place = hole.map_or(last, Place::Hole);
            let pad = format!("\n{}", place.indentation(text));
            let term = recovery::without_comments(term).replace('\n', &pad);
            return self.of_a_new_term(file, place, (&term, None), how)?.1;
        }
        let mut chosen = seen.chosen_by(chosen);
        let braces = hole.filter(|hole| plain[hole.start as usize..].starts_with("{!"));
        let inside = braces.map(|it| Span::new(it.start as usize + 2, it.end as usize - 2));
        if hole.is_some() {
            let written = inside.map(|it| trimmed(&plain, it));
            let Some((inside, written)) = inside.zip(written.filter(|it| it.start < it.end)) else {
                return Err("this hole is empty. Write a term in it, as in `{! f x !}`".to_owned());
            };
            if !written.covers(trimmed(&plain, chosen)) {
                chosen = inside;
            }
        }
        if (seen.comment_at(chosen.start)).is_some_and(|it| chosen.end <= it.end) {
            return Err(NO_TERM.to_owned());
        }
        let unchanged = Edit {
            span: Span::at(chosen.start as usize).into(),
            text: String::new(),
        };
        let tokens = trimmed(&plain, chosen);
        let in_place = self.computed(file, &unchanged, (chosen, tokens, None), how);
        let named = (seen.refs_at(chosen.start).first()).filter(|it| it.kind == ResKind::Def);
        let (at, it) = match (in_place, inside.zip(hole), named) {
            (Ok(it), ..) if inside.is_none_or(|inside| inside.covers(it.0)) => it,
            // (a term that does not fit its hole has a type of its own)
            (_, Some((inside, hole)), _) => {
                let (place, term) = (Place::Hole(hole), inside.text(&plain));
                let of = |part| self.of_a_new_term(file, place, (term, part), how);
                let part = Part::Chosen(moved(chosen, inside.start, 0));
                let part = (tokens != trimmed(&plain, inside)).then(|| of(Some(part)).ok());
                let (at, it) = part.flatten().map_or_else(|| of(None), Ok)?;
                (moved(at, 0, inside.start), it)
            }
            // (a name on its signature, or on a `use` line)
            (Err(why), _, Some(name)) => {
                let at = name.occurrence;
                let mut after = plain[at.end as usize..].split([' ', '\n', ',', '}']);
                let mut next = || after.find(|it| !it.is_empty());
                let alias = (next() == Some("as")).then(next).flatten();
                // (at the head of a call, before its implicit arguments are filled in)
                let term = format!("{} ?", alias.unwrap_or(at.text(text)));
                let term = (&*term, Some(Part::NamedAt(at.start)));
                let it = self.of_a_new_term(file, last, term, how);
                (at, it.map_err(|_| why)?.1)
            }
            (it, ..) => it?,
        };
        let of = Some(seen.whole(at).into());
        it.map(|it| NormalForm { of, ..it })
    }

    /// [`Self::computed`] of `term`, which has no comments, and which a `let` binds at `place`. Places count from the beginning of `term`.
    fn of_a_new_term(
        &self,
        (path, text): (&str, &str),
        place: Place,
        (term, part): (&str, Option<Part>),
        how: Computing,
    ) -> Result<Computed, String> {
        use crate::token::TokKind::{LParen, RParen};
        let all = trimmed(term, Span::new(0, term.len()));
        let lexed = crate::token::lex(term).map_or(Vec::new(), |it| it.toks);
        let open = lexed.iter().try_fold(0u32, |open, t| match t.kind {
            LParen => Some(open + 1),
            RParen => open.checked_sub(1),
            _ => Some(open),
        });
        if all.start == all.end {
            return Err("there's no term to compute".to_owned());
        } else if open != Some(0) {
            return Err(NOT_PARSED.to_owned());
        }
        let free = |it: &str| !text.contains(it) && !term.contains(it);
        let x = super::split::fresh("asked", &free);
        // (apart from the last declaration, which may not parse)
        let (end, text) = (text.len(), format!("{text}\n\n"));
        // (a term of several lines begins a line, so that its lines keep their columns)
        let column = match term.contains('\n') {
            true => format!("\n{}", place.indentation(&text)),
            false => String::new(),
        };
        let (bound, named) = (
            format!("let {x}' = ({column}"),
            format!(") in let {x}'' = "),
        );
        let (span, before, after) = match place {
            Place::Hole(hole) => (hole, format!("({bound}"), " in ?)"),
            Place::Last(at, column) => {
                let (at, pad) = (if at == end { text.len() } else { at }, " ".repeat(column));
                let before = format!("{pad}{x} : Type 1\n{pad}{x} = {bound}");
                (Span::at(at), before, " in Type 0\n")
            }
        };
        let from = span.start + before.len() as u32;
        let edit = Edit {
            span: span.into(),
            text: format!("{before}{term}{named}{x}'{after}"),
        };
        let variable = from as usize + term.len() + named.len();
        let variable = Span::new(variable, variable + x.len() + 1);
        let asked = match part {
            None => (variable, variable, None),
            Some(Part::Chosen(it)) => (moved(it, 0, from), moved(trimmed(term, it), 0, from), None),
            Some(Part::NamedAt(at)) => {
                let name = moved(Span::new(0, term.len() - 2), 0, from);
                (name, name, Some([at, from]))
            }
        };
        match self.computed((path, &text), &edit, asked, how)? {
            (at, it) if at == variable => Ok((all, it)),
            (at, it) if from <= at.start => Ok((moved(at, from, 0), it)),
            _ => Err(NO_TERM.to_owned()),
        }
    }

    /// The normal form of what antt puts for a bare `_` in the place of `hole`.
    pub(super) fn of_a_blank_for(&self, file: (&str, &str), hole: Span) -> Option<String> {
        let (span, text) = (hole.into(), "_".to_owned());
        let blank = Span::new(hole.start as usize, hole.start as usize + 1);
        let asked = (blank, blank, None);
        let found = self.computed(file, &Edit { span, text }, asked, Computing::default());
        let (at, it) = found.ok()?;
        (it.ok().filter(|it| at == blank && it.cut.is_none())).map(|it| it.text)
    }

    /// The term that `chosen` and `tokens` tell ([`TermAsked`]) in the text with `edit` made. `alike`: where two names begin that are to lead to one declaration. `Err`: why no such term was read.
    fn computed(
        &self,
        file: (&str, &str),
        edit: &Edit,
        (chosen, tokens, alike): (Span, Span, Option<[u32; 2]>),
        how: Computing,
    ) -> Result<Computed, String> {
        let asked = TermAsked {
            chosen,
            tokens,
            how,
        };
        let asking = |opts: CheckOptions| CheckOptions {
            normal_form_of: Some(asked),
            implicits_shown: self.options.implicits_shown,
            // (its declaration is elaborated, and no types are printed)
            types_within: Some(Span::at(tokens.start as usize)),
            session_wanted: how.abstract_definitions,
            by_statement: opts.by_statement && !how.abstract_definitions,
            ..opts
        };
        let noted = |why| antt_text::with_editor_note(why, self.options.limits.arena_capacity());
        let checked = self.check_under(file, &mut vec![edit.clone()], asking);
        let checked = checked.map_err(|why| match why == super::WOULD_NOT_PARSE {
            true => NOT_PARSED.to_owned(),
            false => why,
        })?;
        let site = |at| Some(super::rows_at(&checked.resolutions, at).first()?.site);
        if alike.is_some_and(|[one, other]| site(one) != site(other)) {
            return Err(NO_TERM.to_owned());
        }
        let answers = || {
            use InfoKind::{NoNormalForm, NormalForm, NormalFormButForProofs};
            (checked.info.iter())
                .filter(|it| matches!(it.kind, NormalForm | NormalFormButForProofs | NoNormalForm))
        };
        let Some(best) = answers().min_by_key(|it| asked.rank(it.span)) else {
            let mut errors = checked.decls.iter().flat_map(|d| &d.errors);
            let its = errors.find(|e| edit.written().contains(&e.span.start));
            let why = its.or_else(|| edit.refused(&checked));
            let why = why.map(|it| noted(crate::report::abridged(&it.words())));
            return Err(why.unwrap_or(NO_TERM.to_owned()));
        };
        let all = Vec::from_iter(answers().filter(|it| it.span == best.span));
        if let Some(none) = all.iter().find(|it| it.kind == InfoKind::NoNormalForm) {
            return Ok((best.span, Err(noted(none.ty.clone()))));
        }
        let mut texts = Vec::new();
        for it in &all {
            if !texts.contains(&&*it.ty) {
                texts.push(&it.ty);
            }
        }
        let text = texts.join(" ∣ ");
        let whole = text.strip_suffix(antt_text::print::CUT_MARKER);
        let it = NormalForm {
            of: None,
            text: whole.unwrap_or(&text).trim_end().to_owned(),
            cut: all.iter().find_map(|it| it.cut).map(cut_by),
            proofs_left: (all.iter()).any(|it| it.kind == InfoKind::NormalFormButForProofs),
        };
        Ok((best.span, Ok(it)))
    }
}

/// Where a term stands, and its normal form, or why it has none.
type Computed = (Span, Result<NormalForm, String>);

/// `at`, which counts from `from`, counted from `to`.
fn moved(at: Span, from: u32, to: u32) -> Span {
    let (start, end) = (at.start - from + to, at.end - from + to);
    Span { start, end }
}

/// What is asked of a new term, if not its normal form alone.
enum Part {
    /// that of a part of it
    Chosen(Span),
    /// that of the name with which it begins, which is to mean what the name there means
    NamedAt(u32),
}

const NO_TERM: &str = "there's no term here";
const NOT_PARSED: &str = "this doesn't parse. Fix the syntax error first";

/// Where a new term is read.
#[derive(Clone, Copy)]
enum Place {
    Hole(Span),
    /// in a new declaration, at this byte and column
    Last(usize, usize),
}

impl Place {
    /// Blanks as far as the term's lines begin.
    fn indentation(self, text: &str) -> String {
        let column = match self {
            Place::Hole(it) => column_of(text, it.start as usize),
            Place::Last(_, column) => column,
        };
        " ".repeat(column + 2)
    }
}

fn column_of(text: &str, at: usize) -> usize {
    text[..at]
        .rsplit('\n')
        .next()
        .map_or(0, |it| it.chars().count())
}

/// The end of the innermost block, `module _` or named, around `offset`, or of the text. It goes by the lines' indentation. `plain`: the text without its comments.
fn end_of_the_block(plain: &str, offset: usize) -> Place {
    let at = |part: &str| part.as_ptr() as usize - plain.as_ptr() as usize;
    let written = |line: &&str| !line.trim().is_empty();
    let indented = |line: &str| line.len() - line.trim_start_matches(' ').len();
    let begins = plain[..offset].rfind('\n').map_or(0, |it| it + 1);
    let mut least = plain[begins..].lines().find(written).map_or(0, indented);
    for line in plain[..begins].rsplit('\n').filter(written) {
        let words = plain[at(line)..].split_whitespace();
        let mut words = words.skip_while(|it| *it == "pub");
        if indented(line) < least
            && matches!(
                [words.next(), words.next()],
                [Some("module"), Some("_")] | [Some("mod"), _]
            )
            && let Some(head) = words.find(|it| *it == "where").filter(|it| at(it) < begins)
        {
            let mut lines = plain[at(head)..].lines().skip(1).filter(written);
            let column = lines.next().map_or(0, indented);
            let end = lines.find(|line| indented(line) < column);
            return Place::Last(end.map_or(plain.len(), at), column);
        }
        least = least.min(indented(line));
    }
    Place::Last(plain.len(), 0)
}

/// `text` with a declaration that uses `name`, at the end of the block around `offset`.
pub(super) fn using(text: &str, name: &str, offset: usize) -> String {
    let offset = (0..=offset.min(text.len())).rfind(|it| text.is_char_boundary(*it));
    let last = end_of_the_block(&recovery::without_comments(text), offset.unwrap_or(0));
    let Place::Last(at, column) = last else {
        unreachable!("the end of a block")
    };
    let (x, pad) = (
        super::split::fresh("asked", &|it| !text.contains(it)),
        " ".repeat(column),
    );
    let (before, after) = text.split_at(at);
    format!("{before}\n\n{pad}{x} : Type 1\n{pad}{x} = let {x}' = {name} in Type 0\n{after}")
}

/// `at` without the blanks and parentheses at its ends.
fn trimmed(text: &str, at: Span) -> Span {
    let round = |c: char| c.is_whitespace() || c == '(' || c == ')';
    let rest = at.text(text).trim_start_matches(round);
    let start = at.end as usize - rest.len();
    Span::new(start, start + rest.trim_end_matches(round).len())
}

impl SurfaceAnalysis {
    /// Whether `offset` touches a hole, or lies between `{!` and `!}`, by the tokens alone.
    pub(super) fn touches_a_hole(&self, text: &str, offset: u32) -> bool {
        let holes = (self.tokens.iter()).filter(|t| t.kind == antt_ide::TokenKind::Hole);
        let mut open = 0;
        for t in holes.take_while(|t| t.span.start <= offset) {
            let word = &text[t.span.start as usize..t.span.end as usize];
            open += i32::from(word == "{!") - i32::from(word == "!}");
            if offset <= t.span.end {
                return true;
            }
        }
        open > 0
    }

    /// What a caret chooses: the parentheses or the token that it touches. A stretch chooses itself.
    fn chosen_by(&self, at: Span) -> Span {
        if at.start < at.end {
            return at;
        }
        if let Some(&(open, close)) = self.parens.get(&at.start) {
            return Span::new(open as usize, close as usize + 1);
        }
        let next = self.tokens.partition_point(|t| t.span.start <= at.start);
        let touched = self.tokens[..next]
            .last()
            .filter(|t| at.start <= t.span.end);
        touched.map_or(at, |t| {
            Span::new(t.span.start as usize, t.span.end as usize)
        })
    }
}
