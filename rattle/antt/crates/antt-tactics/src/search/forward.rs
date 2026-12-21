// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What later means put at hand: the fields of records, and facts that are made forward.

use super::proof::{Beside, By, Making, Proof};
use super::seeker::{Hypothesis, ONE_LOOK, Seeker};
use crate::added::*;
use crate::fields::{self, Missed};
use crate::rules::{Given, Rules};
use crate::tc::Tc;
use antt_values::{Tag, Val};
use std::cell::Cell;
use std::collections::VecDeque;

/// What the walk over the fields came to.
pub(super) struct Walked {
    /// how many fields it has put at hand
    pub tried: usize,
    /// the first field that is a function and is not listed
    pub a_function: Option<Val>,
    pub missed: Missed,
}

/// How many facts were made, and the `WalkStoppedAt` if the walk stopped short.
pub(super) type Yielded = (usize, Option<&'static str>);

impl Rules {
    /// Takes away the fields and made facts, from the one at `place` on.
    pub(super) fn takes_back_from(&mut self, place: usize) -> Vec<(Given, Beside)> {
        let givens = self.has.givens.drain(self.search.listed + place..);
        givens.zip(self.search.beside.drain(place..)).collect()
    }

    pub(super) fn puts_at_hand(&mut self, more: Vec<(Given, Beside)>) {
        for (given, beside) in more {
            self.has.givens.push(given);
            self.search.beside.push(beside);
        }
    }
}

impl Seeker<'_, '_, '_> {
    /// Puts the fields of the listed terms and of the hypotheses at hand.
    pub(super) fn lays_out_fields(&mut self) -> Walked {
        let mut roots = Vec::from_iter((0..self.listed()).map(|k| self.given_at(k)));
        roots.extend(self.unlisted());
        let typed = Vec::from_iter(roots.iter().map(|it| (it.0.val, it.1)));
        let found = fields::of(self.tc, self.cx.depth, &typed);
        let mut a_function = None;
        for it in &found.fields {
            if a_function.is_none() && self.tc.m.force(it.ty).tag() == Tag::Pi {
                let (listed, known) = (&typed[..self.listed()], self.tc.as_known(it.value));
                let is_it = |x: &(Val, Val)| self.tc.as_known(x.0) == known;
                a_function = (!listed.iter().any(is_it)).then_some(it.value);
            }
            let field = Making::Field(roots[it.root].0, found.path(it));
            let field = self.keep(it.value, field);
            self.puts_beside(field, it.ty, None);
        }
        Walked {
            tried: found.fields.len(),
            a_function,
            missed: found.missed,
        }
    }

    pub(super) fn given_at(&self, k: usize) -> (Proof, Val) {
        let it = &self.rules.has.givens[k];
        let (val, by) = (it.val, By::Given(k));
        (Proof { val, by }, it.ty)
    }

    /// The hypotheses that the list does not name, the last bound first.
    fn unlisted(&self) -> Vec<(Proof, Val)> {
        let listed = &self.rules.has.givens[..self.listed()];
        let other = |it: &&Hypothesis| !listed.iter().any(|x| x.variable == Some(it.level));
        let all = self.hypotheses.iter().rev().filter(other);
        all.map(|it| (it.proof(), it.ty)).collect()
    }

    fn puts_beside(&mut self, it: Proof, ty: Val, made_by: Option<usize>) {
        let (by, left_out) = (it.by, Cell::new(false));
        let beside = Beside {
            by,
            made_by,
            left_out,
        };
        let given = Given::new(it.val, ty, None);
        self.rules.puts_at_hand(vec![(given, beside)]);
    }

    /// Puts at hand what the listed lemmas of one premise yield: `most` facts at most, `depth` lemmas deep.
    /// Of what comes of one term only the first fact of each type counts, so a lemma that goes round yields nothing new.
    pub(super) fn runs_forward(&mut self, depth: u32, most: usize) -> Yielded {
        let all = 0..self.rules.has.facts.len();
        let lemmas = Vec::from_iter(all.filter_map(|n| Some((n, self.opened_forward(n)?))));
        if lemmas.is_empty() {
            return (0, None);
        }
        let mut roots = Vec::from_iter((0..self.rules.has.givens.len()).map(|k| self.given_at(k)));
        roots.extend(self.unlisted());
        let mut types = Vec::from_iter(roots.iter().map(|it| vec![(it.1, false)]));
        let mut left = VecDeque::from_iter(roots.into_iter().enumerate().map(|it| (it.1, it.0, 0)));
        let mut yielded = 0;
        while let Some((term, root, deep)) = left.pop_front() {
            for (n, lemma) in &lemmas {
                if self.tc.steps() > self.rules.give_up_at {
                    return (yielded, Some("Steps"));
                }
                let made = match term.0.by {
                    By::Given(k) if deep > 0 => self.looks_at(k, |seeker| {
                        let noted = seeker.shown_by(lemma, term.1)?;
                        seeker.applied_to(lemma, term, &noted)
                    }),
                    _ => self.shown_by(lemma, term.1).and_then(|noted| {
                        let entry = self.rules.has.facts[*n].of.entry;
                        self.one_look(entry, |seeker| seeker.applied_to(lemma, term, &noted))?
                    }),
                };
                let Some((fact, ty)) = made.filter(|it| self.is_new(it.1, &mut types[root])) else {
                    continue;
                };
                if deep == depth || yielded == most {
                    return (yielded, Some(if deep == depth { "Depth" } else { "Count" }));
                }
                yielded += 1;
                let by = &self.rules.has.facts[*n];
                by.fitted.set(true);
                self.puts_beside(fact, ty, Some(by.of.entry));
                let at = self.rules.has.givens.len() - 1;
                left.push_back((self.given_at(at), root, deep + 1));
            }
        }
        (yielded, None)
    }

    /// Whether the type is none of these, to which it is then added. Types that are dear to tell apart are marked, count as two, and are not compared again.
    fn is_new(&mut self, ty: Val, had: &mut Vec<(Val, bool)>) -> bool {
        let (depth, mut dear) = (self.cx.depth as usize, false);
        for (it, its) in had.iter_mut() {
            let same = |tc: &mut Tc| tc.one_former(*it, ty) && tc.m.conv_ty(depth, *it, ty);
            let same = match *its || dear {
                true => Some(*it == ty),
                false => self.tc.a_look(ONE_LOOK, same),
            };
            if same == Some(true) {
                return false;
            }
            (*its, dear) = (*its || same.is_none(), dear || same.is_none());
        }
        had.push((ty, dear));
        true
    }
}
