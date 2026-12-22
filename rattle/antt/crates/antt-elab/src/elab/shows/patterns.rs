// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A group's text with each pattern that a definition heads written out, as the compiler of matches reads it.

use super::error::EResult;
use super::kcx::Reader;
use super::written_out::{Part, StandsFor, WrittenOut};
use super::{Cx, Elab};
use crate::ast::{ArgPat, Case, GlobalId, Pat, PatHead, Tm};
use crate::matter::scope::NoPattern;
use crate::scope::{ClauseLhs, Scoped, ScopedKind, Toks};
use crate::session::instances::name_the_fields;
use crate::span::Span;
use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

impl Elab<'_> {
    /// `group` with each pattern that a definition heads written out. `line`: what it unfolds.
    pub(crate) fn with_patterns_written_out(
        mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        group: &Scoped,
        line: &[(Span, GlobalId)],
    ) -> EResult<WrittenOut> {
        let guard = |&(_, g)| match self.seen.row(g).opens_by() {
            Some(c) => self.guard_of(c),
            None => Vec::new(),
        };
        let mut guard = Vec::from_iter(line.iter().flat_map(guard));
        let cx = self.under_symbols(cx, st, &mut guard).unwrap_or(cx.clone());
        let mut known: BTreeMap<GlobalId, StandsFor> = BTreeMap::new();
        let mut write_out = |g: GlobalId, at: Span, pats: &mut Vec<ArgPat>| -> EResult<Pat> {
            if let Entry::Vacant(unknown) = known.entry(g) {
                unknown.insert(self.what_it_stands_for(&cx, st, g, at)?);
            }
            self.at_its_arguments((g, &known[&g]), at, pats)
        };
        let mut whole = group.clone();
        let (mut groups, mut todo) = (vec![&mut whole], Vec::new());
        while let Some(Scoped { ast, kind, .. }) = groups.pop() {
            for tm in ast.terms_mut() {
                let Tm::Elim { cases, .. } = tm else { continue };
                for Case {
                    con,
                    con_span,
                    pats,
                    ..
                } in cases
                {
                    if let PatHead::Def(g) = *con {
                        let mut whole = write_out(g, *con_span, pats)?;
                        if let Pat::Con {
                            con: its,
                            pats: under,
                            ..
                        } = &mut whole
                        {
                            (*con, *pats) = (its.clone(), std::mem::take(under));
                        }
                    }
                    todo.extend(pats.iter_mut().map(pattern_of));
                }
            }
            match kind {
                ScopedKind::Function { clauses, .. } => {
                    for clause in clauses {
                        if let ClauseLhs::Patterns { pats, .. } = &mut clause.lhs {
                            todo.extend(pats.iter_mut().map(pattern_of));
                        }
                        groups.extend(&mut clause.where_);
                    }
                }
                ScopedKind::Mutual(members) => groups.extend(members),
                _ => {}
            }
        }
        while let Some(p) = todo.pop() {
            if let Pat::Con {
                con: PatHead::Def(g),
                span,
                pats,
            } = p
            {
                *p = write_out(*g, *span, pats)?;
            }
            match p {
                Pat::Con { pats, .. } => todo.extend(pats.iter_mut().map(pattern_of)),
                Pat::Tuple(parts) | Pat::Record(.., parts) => todo.extend(parts),
                Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..) => {}
            }
        }
        // (the longer first, and else by name: ids go by the order in which modules came in)
        let mut known: Vec<StandsFor> = known.into_values().collect();
        let name = |it: &StandsFor| self.def_read(it.def).map(|def| def.name.to_string());
        known.sort_by_cached_key(|it| (std::cmp::Reverse(it.parts.len()), name(it)));
        Ok((whole, known.into()))
    }

    /// Notes the variables that the patterns of `group`, as written, bind for arguments of definitions.
    pub(crate) fn note_the_arguments_in(&mut self, group: &Scoped) {
        let (mut groups, mut todo) = (vec![group], Vec::new());
        while let Some(Scoped { ast, kind, .. }) = groups.pop() {
            for tm in ast.terms() {
                let Tm::Elim { cases, .. } = tm else { continue };
                todo.extend(cases.iter().map(|it| (Some(&it.con), &it.pats[..])));
            }
            match kind {
                ScopedKind::Function { clauses, .. } => {
                    for clause in clauses {
                        if let ClauseLhs::Patterns { pats, .. } = &clause.lhs {
                            todo.push((None, pats));
                        }
                        groups.extend(&clause.where_);
                    }
                }
                ScopedKind::Mutual(members) => groups.extend(members),
                _ => {}
            }
        }
        while let Some((head, pats)) = todo.pop() {
            if let Some(&PatHead::Def(g)) = head
                && let Some(it) = self.known(g).cloned()
            {
                let places = it.given.iter().enumerate().filter(|it| *it.1);
                for ((place, _), arg) in places.zip(pats) {
                    if let Pat::Var(x) | Pat::Hyp(x, _) = arg.pattern() {
                        (self.arguments_of_patterns).push((self.binder_id(*x), it.def, place));
                    }
                }
            }
            let mut within = Vec::from_iter(pats.iter().map(ArgPat::pattern));
            while let Some(p) = within.pop() {
                match p {
                    Pat::Con { con, pats, .. } => todo.push((Some(con), pats)),
                    Pat::Tuple(parts) | Pat::Record(.., parts) => within.extend(parts),
                    Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..) => {}
                }
            }
        }
    }

    fn at_its_arguments(
        &self,
        (g, it): (GlobalId, &StandsFor),
        at: Span,
        pats: &mut Vec<ArgPat>,
    ) -> EResult<Pat> {
        let explicit = |p: ArgPat| match &mut { p } {
            ArgPat::Explicit(p) => Some(Some(std::mem::replace(p, Pat::Tuple(Vec::new())))),
            ArgPat::Named(..) => None,
        };
        let args: Option<Vec<_>> = pats.drain(..).map(explicit).collect();
        (args.filter(|args| args.len() == it.takes()))
            .and_then(|args| at_these(&it.parts, args, (at, Some(self))))
            .map(|whole| written_from(g, whole, at))
            .ok_or_else(|| {
                let arguments = it.takes() as u32;
                self.no_pattern(g, at, NoPattern::Takes { arguments })
            })
    }
}

/// `parts` at `args`, with its constructors at `span`; `None` if an `(x → h)` would stand in a tuple. `read_by`: who will read a clause's body under it. Then an empty record in the value is matched as one,
/// and the fields in `⦃ ⦄` are named; else they are blanks.
pub(super) fn at_these(
    parts: &[Part],
    mut args: Vec<Option<Pat>>,
    (span, read_by): (Span, Option<&Elab<'_>>),
) -> Option<Pat> {
    let (mut done, opens): (Vec<Pat>, _) = (Vec::new(), read_by.is_some());
    for part in parts.iter().rev() {
        let mut last = |n: usize| done.drain(done.len() - n..).rev().collect::<Vec<_>>();
        let made = match part {
            Part::Argument(k) => args[*k].take().expect("each once"),
            Part::Again(_) => Pat::Tuple(Vec::new()),
            Part::Tuple(0) if opens => Pat::Con {
                con: PatHead::Con(Vec::new()),
                span,
                pats: Vec::new(),
            },
            Part::Tuple(n) => {
                let no_hypothesis = |ps: &Vec<Pat>| !ps.iter().any(|p| matches!(p, Pat::Hyp(..)));
                Pat::Tuple(Some(last(*n)).filter(no_hypothesis)?)
            }
            Part::Con(_, con, fields) => {
                let (con, under) = (PatHead::Con(vec![*con]), last(fields.len()));
                let mut pats = under.into_iter().map(ArgPat::Explicit).collect();
                if let Some(el) = read_by {
                    let fields = |c| &el.seen.row(c).telescope[..];
                    let tk = Toks::new(el.src, el.toks);
                    name_the_fields((&con, span), &mut pats, tk, &fields);
                }
                Pat::Con { con, span, pats }
            }
        };
        done.push(made);
    }
    done.pop()
}

/// `whole`, marked as what `g` was written out to: at its constructor, or, if it has none, by a node round it at `span`.
pub(crate) fn written_from(g: GlobalId, mut whole: Pat, span: Span) -> Pat {
    if let Pat::Con { con, .. } = &mut whole
        && let PatHead::Con(its) = con
        && !its.is_empty()
    {
        *con = PatHead::As(g, std::mem::take(its));
        return whole;
    }
    let (con, pats) = (PatHead::As(g, Vec::new()), vec![ArgPat::Explicit(whole)]);
    Pat::Con { con, span, pats }
}

fn pattern_of(p: &mut ArgPat) -> &mut Pat {
    let (ArgPat::Explicit(p) | ArgPat::Named(_, p)) = p;
    p
}
