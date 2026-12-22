// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The case split at a hole. antt is asked about the text with `elim x [ ]` for the hole, and its refusal lists the cases that are to be written.

use super::{SidesOf, Surface, SurfaceAnalysis, recovery};
use crate::elab::error::ElabError;
use crate::matter::matches::{Missing, Skeleton, SkeletonHolds};
use crate::matter::overlapping_clauses::Finding::MatchOverlap;
use crate::matter::{Matter, NamedItem, missing_cases::Finding};
use crate::report::{Goal, Obligation};
use crate::session::Checked;
use std::collections::BTreeSet;
use std::ops::Range;

/// `text` is to stand in the place of `span`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Edit {
    pub span: antt_ide::Span,
    pub text: String,
}

impl Edit {
    /// Where `text` stands once the edit is made.
    pub(super) fn written(&self) -> Range<u32> {
        self.span.start..self.span.start + self.text.len() as u32
    }

    /// The first error that `checked`, a check with the edit made, has in what it wrote or in the declaration around that.
    pub(super) fn refused<'c>(&self, checked: &'c Checked) -> Option<&'c ElabError> {
        refused_at(&self.written(), checked)
    }
}

/// In words, the first blank that `checked` reports as unsolved in the text `new` that fills a hole, or among those that waited for its `goals`.
pub(super) fn left_open(new: &Range<u32>, goals: &[Goal], checked: &Checked) -> Option<String> {
    let its = checked.decls.iter().rfind(|d| d.span.start <= new.start);
    let waited = |open: &&Obligation| {
        (goals.iter().flat_map(|g| &g.decides)).any(|it| it.origin.describe == open.origin.describe)
    };
    let mut all = checked.decls.iter().flat_map(|d| &d.obligations);
    let open = (all.find(|it| new.contains(&it.span.start)))
        .or_else(|| its?.obligations.iter().find(waited))?;
    let write = (open.decided_by.first())
        .map_or("it out, or state the type first".to_owned(), |it| {
            format!("`{}`, where ▢ has type `{}`", it.edit, it.slot_type.glued)
        });
    let what = &open.origin.describe;
    Some(format!(
        "this edit leaves {what} undetermined. Write {write}"
    ))
}

/// [`Edit::refused`], of an edit that wrote `new`.
pub(super) fn refused_at<'c>(new: &Range<u32>, checked: &'c Checked) -> Option<&'c ElabError> {
    let its = checked.decls.iter().rfind(|d| d.span.start <= new.start);
    let all = checked.decls.iter().flat_map(|d| &d.errors);
    (checked.stopped.iter())
        .chain(its.into_iter().flat_map(|d| &d.errors))
        .chain(all.filter(|e| new.contains(&e.span.start)))
        .next()
}

/// `text` with `edits` made, which are sorted and disjoint, and where each then stands.
pub(super) fn with_edits(text: &str, edits: &[Edit]) -> (String, Vec<Range<u32>>) {
    let (mut all, mut written, mut end) = (String::new(), Vec::new(), 0);
    for edit in edits {
        all += &text[end..edit.span.start as usize];
        written.push(all.len() as u32..(all.len() + edit.text.len()) as u32);
        all += &edit.text;
        end = edit.span.end as usize;
    }
    (all + &text[end..], written)
}

/// How often antt is asked for the cases that are still missing.
const ROUNDS: usize = 16;

/// What the cases replace.
#[derive(Clone, Copy, PartialEq)]
enum Form {
    /// the clause whose right side the hole is
    Clauses,
    /// the case of an `elim` whose value the hole is
    Cases,
    /// the hole, as an `elim`
    Elim,
}

impl Surface {
    /// The edit that matches on `variable` at the hole that touches `offset`. Where the hole is the whole right side of a clause, or of a case of an `elim`, that
    /// binds `variable`, that is replaced by one for each case; else the hole is replaced by an `elim`. `seen` is this front end's analysis of `text`. It
    /// mostly costs two checks, the last of the edited text, and one more for each case that a clause above takes. `Err`: why there is none, in words.
    pub fn split(
        &self,
        (path, text): (&str, &str),
        seen: &SurfaceAnalysis,
        offset: u32,
        variable: &str,
    ) -> Result<Edit, String> {
        let cannot = |why: &str| format!("can't split `{variable}`: {why}");
        let hole = seen.written_hole_at(offset).map_err(|why| cannot(&why))?.0;
        if seen.is_in_a_probe(hole) {
            return Err(cannot(super::IN_A_PROBE));
        }
        let plain = recovery::without_comments(text);
        let written = &text[hole.start as usize..hole.end as usize];
        let around = seen.sides_of(&plain, hole);
        let right = around.map_or(hole, |it| it.right);
        let (from, to) = (right.start as usize, right.end as usize);
        let left = around.map_or(from, |it| it.left as usize)..from;
        let binds = (seen
            .bound
            .iter()
            .filter(|it| it.is_a_variable && it.name == variable))
        .map(|it| it.at as usize)
        .find(|at| left.contains(at));
        let form = match around.map(|it| it.of).filter(|_| binds.is_some()) {
            Some(SidesOf::Clause) => Form::Clauses,
            Some(SidesOf::Case) => Form::Cases,
            Some(SidesOf::ClauseWithWhere) => {
                return Err(cannot(
                    "this clause has a `where` block. Write the cases by hand",
                ));
            }
            None => Form::Elim,
        };
        let elim = |cases: &str| match around {
            Some(_) => format!("elim {variable} [{cases} ]"),
            None => format!("(elim {variable} [{cases} ])"),
        };
        let begins = if form == Form::Elim { from } else { left.start };
        if text[begins..to] != plain[begins..to] {
            return Err(cannot(
                "a comment in this clause would be lost. Move it first",
            ));
        }
        // (what the left side writes before and after the variable)
        let beside = binds.map_or(("", ""), |at| {
            let after = plain[at + variable.len()..from].trim_end();
            let after = after.trim_end_matches(['=', '↦']).trim_end();
            (&plain[left.start..at], after)
        });
        if form == Form::Cases && beside.1.trim_start().starts_with('→') {
            return Err(cannot(
                "its induction hypothesis is named. Remove the `→` and that name first, or write the cases by hand",
            ));
        }
        let names = seen.names_at(hole.start);
        if names.contains(&(variable.to_owned(), antt_ide::TokenKind::Constructor)) {
            return Err(cannot("it's a constructor. Split a variable instead"));
        }
        let mut taken = BTreeSet::from_iter(names.into_iter().map(|it| it.0));
        taken.remove(variable);
        // (`?a` is copied as `?`, without its name)
        let again = if written.starts_with('?') {
            "?"
        } else {
            written
        };
        let mut edit = Edit {
            span: antt_ide::Span::new(from, to),
            text: elim(""),
        };
        let before = &plain[plain[..begins].rfind('\n').map_or(0, |it| it + 1)..begins];
        let (sign, next) = match form {
            Form::Clauses => ("=", format!("\n{before}")),
            // (on lines of their own, if this case has one)
            Form::Cases if before.trim() == "|" => ("↦", format!("\n{before}")),
            Form::Cases | Form::Elim => ("↦", " | ".to_owned()),
        };
        let (mut lefts, mut sides) = (BTreeSet::new(), Vec::<String>::new());
        let (mut split, mut above) = (Vec::<(Skeleton, usize)>::new(), false);
        // (the case of a path constructor is listed once those before it are there)
        for round in 0..ROUNDS {
            let checked = self
                .check((path, text), &edit)
                .map_err(|why| cannot(&why))?;
            let Some(error) = edit.refused(&checked) else {
                return Ok(edit);
            };
            let had = sides.len();
            let (cases, of_the_probe) = match error.message.matter() {
                Some(Matter::MissingCases(finding)) => match &**finding {
                    Finding::MatchElimWithNoCasesIsMissingACase { cases, .. } => {
                        (&cases[..], round == 0)
                    }
                    Finding::MatchMissingCase { cases, .. } => (&cases[..], false),
                    _ => (&[][..], false),
                },
                // (a clause above takes one of the cases)
                Some(Matter::OverlappingClauses(finding)) if form != Form::Elim => {
                    let MatchOverlap { clauses, .. } = &**finding;
                    let mut at = begins;
                    sides.retain(|side| {
                        let its = at as u32;
                        at += side.len() + next.len();
                        !(clauses[0].at.start < begins as u32 && clauses[1].at.start == its)
                    });
                    (&[][..], false)
                }
                _ => (&[][..], false),
            };
            let here = edit.written().contains(&error.span.start);
            // (If a clause above matches on `x`, antt checks `elim x [ ]` as a term in each case that this clause covers, and lists the constructors for the first.)
            let alone = of_the_probe && here && cases.iter().all(|it| it.split.is_none());
            above |= alone && form != Form::Elim;
            let taken_above = matches!(
                error.message.matter(),
                Some(Matter::OverlappingClauses(_) | Matter::UnreachableClause(_))
            );
            if above
                && (alone && !are_all(cases, &checked.globals) || taken_above && sides.len() == had)
            {
                return Err(cannot(
                    "a clause above or an index already fixes part of its value. Write the cases by hand",
                ));
            }
            let of_clauses = form == Form::Clauses && !alone;
            if form == Form::Elim && !here
                || cases.iter().any(|it| it.case.head.is_some() != of_clauses)
            {
                return Err(cannot(&crate::report::abridged(&error.words())));
            }
            for one in cases {
                let told = one.split.filter(|_| round == 0);
                split.extend(told.map(|at| (one.case.clone(), at as usize)));
                let at = match form == Form::Elim || alone {
                    true => Some(0),
                    false => place_in(&one.case, &split),
                };
                let Some((new, empty)) = named(one, at, (variable, &taken), &checked.globals)
                else {
                    return Err(cannot(
                        "one of its constructors can't be written in this file",
                    ));
                };
                let (left, right) = match (form, at) {
                    (Form::Elim, _) => (new, again),
                    (_, Some(at)) => {
                        let bare = is_an_operand(&one.case, at) && !beside.0.contains('◌');
                        (between(beside, variable, (&new, bare)), again)
                    }
                    // (a case that was missing before the split)
                    (_, None) => (new, "?"),
                };
                let right = empty.map_or_else(|| right.to_owned(), |y| format!("elim {y} [ ]"));
                // (a variable on the left can cover several cases, so one left side can come twice)
                if lefts.insert(left.clone()) {
                    sides.push(format!("{left} {sign} {right}"));
                }
            }
            if sides.len() == had || sides.is_empty() {
                return Err(cannot(&crate::report::abridged(&error.words())));
            }
            let all = sides.join(&next);
            edit.span = antt_ide::Span::new(begins, to);
            edit.text = match form {
                Form::Elim => elim(&format!(" {all}")),
                _ => all,
            };
        }
        Err(cannot("it has too many cases. Write them by hand"))
    }
}

/// The place of the split variable in `case`, if `case` differs from one of `split` only there.
fn place_in(case: &Skeleton, split: &[(Skeleton, usize)]) -> Option<usize> {
    fn around(of: &Skeleton, at: usize) -> Option<Vec<(u32, Option<&str>)>> {
        let is_con = matches!(of.places.get(at)?.holds, SkeletonHolds::Con { .. });
        let others = of.places[..at].iter().chain(&of.places[of.after(at)..]);
        let shapes = others.map(|it| match &it.holds {
            SkeletonHolds::Con { constructor, .. } => {
                (it.holds.parts(), Some(constructor.spelled()))
            }
            other => (other.parts(), None),
        });
        is_con.then(|| shapes.collect())
    }
    let mut split = split.iter().rev();
    split.find_map(|(its, at)| (around(case, *at)? == around(its, *at)?).then_some(*at))
}

/// Whether the place `at` holds no operator and is an argument of one, as `suc m` in `suc m + n`.
fn is_an_operand(case: &Skeleton, at: usize) -> bool {
    let is_operator = |at: usize| {
        matches!(
            case.places[at].holds,
            SkeletonHolds::Con { operator: true, .. }
        )
    };
    let above = (0..at).rfind(|it| at < case.after(*it));
    !is_operator(at) && above.map_or(case.operator, is_operator)
}

/// A left side with the pattern `new` where it writes `variable`. `bare`: an application needs no parentheses there.
fn between((before, after): (&str, &str), variable: &str, (new, bare): (&str, bool)) -> String {
    let is_mark = |c: char| "(){}⦃⦄,;".contains(c);
    let ends = |c: char| is_mark(c) || c.is_whitespace();
    let (left, right) = (before.trim_end(), after.trim_start());
    let left = (left.rmatches(is_mark).next()).filter(|_| left.ends_with(is_mark));
    let right = (right.matches(is_mark).next()).filter(|_| right.starts_with(is_mark));
    let left = left.or(before.trim_end().rsplit(ends).next());
    let right = right.or(after.trim_start().split(ends).next());
    match (left.unwrap_or(""), right.unwrap_or("")) {
        ("{" | "⦃", _) => format!("{before}{variable} = {new}{after}"),
        ("=", "}" | ";" | "⦄") | ("(" | "," | "[", ")" | "," | "]") | ("", "") => {
            format!("{before}{new}{after}")
        }
        _ if new.contains(' ') && !bare => format!("{before}({new}){after}"),
        _ => format!("{before}{new}{after}"),
    }
}

/// The first of `stem`, `stem₁`, … that is a name and is `free`; `x` replaces a stem that can't take a number.
pub(super) fn fresh(stem: &str, free: &dyn Fn(&str) -> bool) -> String {
    let low = |digit: char| char::from_u32('₀' as u32 + digit as u32 - '0' as u32);
    let numbered = |stem: &str, n: u32| {
        let digits = n.to_string();
        let below = digits.chars().filter(|_| n > 0).filter_map(low);
        stem.chars().chain(below).collect::<String>()
    };
    let is_a_name = |it: &str| {
        let one = |it: &crate::token::Token| it.kind == crate::token::TokKind::Name;
        crate::token::lex(it).is_ok_and(|it| matches!(&it.toks[..], [name, _] if one(name)))
    };
    let stem = if is_a_name(&numbered(stem, 1)) {
        stem
    } else {
        "x"
    };
    let all = (0..).map(|n| numbered(stem, n));
    (all.filter(|it| is_a_name(it)).find(|it| free(it))).expect("the numbers do not end")
}

/// The pattern at place `at` of `one`, or all of `one`, and the variable in it whose type is empty, if any. Implicit arguments are left out. An explicit field with no name gets one that is not
/// `taken`: the field's own, else one made from `variable`, or `x`, or `i` for a dimension. `None`: this file can't write it.
fn named(
    one: &Missing,
    at: Option<usize>,
    (variable, taken): (&str, &BTreeSet<String>),
    globals: &antt_terms::Globals,
) -> Option<(String, Option<String>)> {
    let mut case = one.case.clone();
    if let Some(at) = at {
        (case.head, case.arguments) = (None, 1);
        case.places = case.places[at..case.after(at)].to_vec();
        case.places[0].implicit = None;
    }
    (!case.holds_what_cannot_be_written()).then_some(())?;
    let (empty, mut has_none) = (one.empty.as_ref().map(NamedItem::spelled), None);
    let is_taken = |it: &NamedItem| at.is_some() && taken.contains(it.spelled());
    for (at, place) in case.places.iter_mut().enumerate() {
        if let SkeletonHolds::Variable { name } | SkeletonHolds::Dimension { name } =
            &mut place.holds
        {
            let is_empty = empty.is_some() && name.as_ref().map(NamedItem::spelled) == empty;
            has_none = has_none.or(is_empty.then_some(at));
            name.take_if(|it| is_taken(it) || place.implicit.is_some() && !is_empty);
        }
    }
    let places = &case.places;
    let mut names = vec![None; places.len()];
    let mut given = BTreeSet::from_iter(places.iter().filter_map(|it| match &it.holds {
        SkeletonHolds::Variable { name } | SkeletonHolds::Dimension { name } => {
            Some(name.as_ref()?.spelled().to_owned())
        }
        _ => None,
    }));
    for (at, place) in places.iter().enumerate() {
        let SkeletonHolds::Con {
            constructor, parts, ..
        } = &place.holds
        else {
            continue;
        };
        let fields = fields_of(constructor, globals);
        let mut part = at + 1;
        for k in 0..*parts as usize {
            if let Some(it) = places.get(part).filter(|it| it.implicit.is_none())
                && let SkeletonHolds::Variable { name: None }
                | SkeletonHolds::Dimension { name: None } = it.holds
            {
                let one_of = variable.strip_suffix('s').filter(|it| !it.is_empty());
                let stem = match fields.get(k) {
                    Some((Some(declared), _)) => declared,
                    Some((None, true)) => variable,
                    Some((None, false)) => one_of.unwrap_or("x"),
                    None => "i",
                };
                let name = fresh(stem, &|it| !taken.contains(it) && !given.contains(it));
                given.insert(name.clone());
                names[part] = Some(name);
            }
            part = case.after(part);
        }
    }
    let renamed = has_none.and_then(|at| names[at].as_deref());
    let empty = renamed.or(empty.filter(|_| has_none.is_some() || at.is_none()));
    let empty = empty.map(str::to_owned);
    Some((case.written_naming(&|at| names[at].as_deref()), empty))
}

/// Whether `cases` are one for each constructor of a type.
#[expect(
    clippy::disallowed_methods,
    reason = "read after the check, for an edit that is offered: nothing that is saved goes by it"
)]
fn are_all(cases: &[Missing], globals: &antt_terms::Globals) -> bool {
    let listed = Vec::from_iter(cases.iter().map(|one| match &one.case.places[0].holds {
        SkeletonHolds::Con { constructor, .. } => constructor.whole(),
        _ => None,
    }));
    let datas = globals.datas();
    (0..datas.len()).filter_map(|d| datas.get(d)).any(|d| {
        let first = d
            .cons
            .iter()
            .find(|con| listed.first() == Some(&Some(&*con.name)));
        let mut its = (d.cons.iter()).filter(|con| Some(con.sort) == first.map(|it| it.sort));
        first.is_some() && its.all(|con| listed.contains(&Some(&*con.name)))
    })
}

/// Of each field of `constructor`: the name that it is declared under, if any, and whether it is recursive.
#[expect(
    clippy::disallowed_methods,
    reason = "read after the check, only to suggest names: nothing that is saved goes by it"
)]
fn fields_of(
    constructor: &NamedItem,
    globals: &antt_terms::Globals,
) -> Vec<(Option<String>, bool)> {
    let datas = globals.datas();
    let mut all = (0..datas.len()).flat_map(|d| datas.get(d).map_or(&[][..], |d| &d.cons));
    let Some(con) = all.find(|con| Some(&*con.name) == constructor.whole()) else {
        return Vec::new();
    };
    let field = |(k, kind): (usize, &antt_terms::data::FieldKind)| {
        let name = globals
            .terms()
            .name_str(globals.terms().field(con.fields, k).0);
        let name = (&*name != "_").then(|| crate::names::shown(&name).into_owned());
        (name, !matches!(kind, antt_terms::data::FieldKind::Ext))
    };
    con.kinds.iter().enumerate().map(field).collect()
}
