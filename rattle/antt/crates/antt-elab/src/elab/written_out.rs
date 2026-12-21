// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a definition at the head of a pattern stands for (spec §4.10).

use std::sync::Arc;

use antt_terms::syntax::{ConRef, DefId};

use antt_matches::sem::Types;
use antt_matches::text::{CallArg, Kids, Labels};

use crate::ast::{ArgPat, GlobalId, Pat, PatHead};
use crate::scope::{Scoped, Toks};
use crate::session::instances::name_the_fields;
use crate::span::Span;

/// A group with its patterns written out, and its [`super::shows::Elab::patterns`].
pub(crate) type WrittenOut = (Scoped, Arc<[StandsFor]>);

/// What the call of a definition computes to.
#[derive(Clone, Debug)]
pub(crate) struct StandsFor {
    pub(crate) def: DefId,
    /// it has level parameters
    pub(crate) at_levels: bool,
    /// of each of its arguments: whether a pattern gives it
    pub(crate) given: Vec<bool>,
    /// outermost first
    pub(crate) parts: Vec<Part>,
}

#[derive(Clone, Debug)]
pub(crate) enum Part {
    /// the argument of that number, among those that a pattern gives
    Argument(usize),
    Tuple(usize),
    /// that argument, where it stands again
    Again(usize),
    /// a constructor, its row, and the numbers of its explicit fields
    Con(ConRef, GlobalId, Vec<u32>),
}

impl StandsFor {
    pub(crate) fn takes(&self) -> usize {
        self.given.iter().filter(|given| **given).count()
    }

    /// Its call at `args` as the text of a recursive call's argument: what [`at_these`] is to a pattern.
    pub(crate) fn spelled<T: Types<Con = ConRef>>(&self, args: &[CallArg<T>]) -> CallArg<T> {
        let mut done: Vec<CallArg<T>> = Vec::new();
        for part in self.parts.iter().rev() {
            let mut last = |n: usize| done.drain(done.len() - n..).rev().collect::<Vec<_>>();
            let made = match part {
                Part::Argument(k) => args[*k].clone(),
                Part::Again(k) => CallArg::Again(vec![args[*k].clone()].into()),
                Part::Tuple(0) => CallArg::Blank,
                Part::Tuple(n) => CallArg::Tuple(last(*n).into(), Labels::places()),
                Part::Con(c, _, fields) => CallArg::Con {
                    cons: vec![*c],
                    explicit: last(fields.len()).into(),
                    named: Kids::none(),
                },
            };
            done.push(made);
        }
        done.pop().expect("it has a head")
    }
}

/// What stands at a place of a case, for [`StandsFor::arguments_at`].
pub(crate) enum Holds<P> {
    /// with its explicit fields
    Con(ConRef, Vec<P>),
    Tuple(Vec<P>),
    /// a variable, for which a pattern may write more
    Anything,
    /// something else, at which only an argument may stand
    Itself,
}

impl StandsFor {
    /// The place of each argument in the case at `root`, if the two agree; no place for an argument that lies beneath a variable of the case.
    pub(crate) fn arguments_at<P: Copy>(
        &self,
        root: P,
        at: &dyn Fn(P) -> Holds<P>,
    ) -> Option<Vec<Option<P>>> {
        let (mut todo, mut args) = (vec![Some(root)], vec![None; self.takes()]);
        for part in &self.parts {
            let place = todo.pop()?;
            let under = match (part, place.map_or(Holds::Anything, at)) {
                (Part::Argument(k), _) => {
                    args[*k] = place;
                    continue;
                }
                (Part::Tuple(0) | Part::Again(_), _) => continue,
                (Part::Tuple(n), Holds::Anything) => vec![None; *n],
                (Part::Con(.., explicit), Holds::Anything) => vec![None; explicit.len()],
                (Part::Tuple(n), Holds::Tuple(under)) if under.len() == *n => {
                    under.into_iter().map(Some).collect()
                }
                (Part::Con(c, ..), Holds::Con(its, under)) if *c == its => {
                    under.into_iter().map(Some).collect()
                }
                _ => return None,
            };
            todo.extend(under.into_iter().rev());
        }
        Some(args)
    }

    /// Its pattern, with a blank for each argument.
    pub(crate) fn at_blanks(&self) -> Pat {
        let blanks = vec![Some(Pat::Tuple(Vec::new())); self.takes()];
        at_these(&self.parts, blanks, (Span::default(), None)).expect("a blank stands anywhere")
    }
}

/// `parts` at `args`, with its constructors at `span`; `None` if an `(x → h)` would stand in a tuple. `read_by`: who will read a clause's body under it. Then an empty record in the value is matched as one,
/// and the fields in `⦃ ⦄` are named; else they are blanks.
pub(crate) fn at_these(
    parts: &[Part],
    mut args: Vec<Option<Pat>>,
    (span, read_by): (Span, Option<&super::shows::Elab<'_>>),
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
