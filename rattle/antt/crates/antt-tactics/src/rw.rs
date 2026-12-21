// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `rw` and `rw⁻¹` (s4 §4.13): each equation of the list in turn carries the goal, or the type of a term, along a line of types.

mod family;
mod givens;
mod head;
mod list;
pub mod open;
mod path;
mod place;
mod settle;
mod told;

use crate::no::{Class, Part};
use crate::simp::Closes;
use crate::{Given, Made, No, Res, Tc};
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{Binder, Cx, DefId, Level, Node, Sort, Tm, Val};
use list::List;

/// A call, between two of its equations.
struct Call {
    tactic: &'static str,
    /// it is `rw⁻¹`
    inverse: bool,
    /// it is `L at h`
    at_h: bool,
    /// it is `L t`
    has_a_rest: bool,
    /// the goal, or the type of `h`, as the equations so far have left it
    whole: Val,
    /// `whole` has not been checked for blanks yet, or the last equation has put in something open
    may_be_open: bool,
    list: List,
    /// a place was found by levels alone, or by the matcher's last try
    by_a_last_try: bool,
}

/// What an equation has done.
struct Step {
    /// a term of the call's context under one dimension
    line: Tm,
    level: Level,
    /// the right side was rewritten, so the type before stands at 1
    right: bool,
}

/// Runs `rw`, or `rw⁻¹` if `back`.
pub fn rw(tc: &mut Tc, given: Given, back: bool) -> Res<Made> {
    let tactic = if back { "rw⁻¹" } else { "rw" };
    let h = given.subjects.first().map(|it| tc.opened(it));
    let mut call = Call {
        tactic,
        inverse: back,
        at_h: h.is_some(),
        has_a_rest: !given.rests.is_empty(),
        whole: h.as_ref().map_or(tc.goal, |it| it.ty),
        may_be_open: true,
        list: List::read(tc, &given, tactic)?,
        by_a_last_try: false,
    };
    let made = call.made(tc, h.map(|it| it.term), given.rests.first().copied());
    told::at_the_end(tc, &mut call, made)
}

impl Call {
    fn made(&mut self, tc: &mut Tc, h: Option<Tm>, rest: Option<TmId>) -> Res<Made> {
        let mut steps = Vec::new();
        for k in 0..self.list.equations.len() {
            if !self.list.has_filled(k) {
                let path = settle::settled(tc, self, k)?;
                steps.push(family::step(tc, self, k, &path)?);
            }
        }
        let ends = [tc.mk(Node::Zero), tc.mk(Node::One)];
        // (from the type before the step to the type after it)
        let onward = |it: &Step| [ends[usize::from(it.right)], ends[usize::from(!it.right)]];
        if let Some(mut term) = h {
            for it in &steps {
                let [r, s] = onward(it);
                term = coerced(tc, None, [r, s, it.line, term]);
            }
            let ty = Some(self.whole);
            return Ok(Made { term, ty });
        }
        let mut term = match rest {
            Some(text) => tc.rest(text, Some(self.whole)),
            None => {
                self.levels_have_closed(tc)?;
                tc.closed(self.tactic, self.whole)?
            }
        };
        for it in steps.iter().rev() {
            let [s, r] = onward(it);
            let line = tc.m.shifted(it.line, u32::from(rest.is_some()), 1);
            term = coerced(tc, Some(it.level), [r, s, line, term]);
        }
        Ok(Made::of(term))
    }
}

/// Tests of an argument's type.
pub trait Conditions {
    /// Whether it is a universe or waits for a blank: no listed term is taken for an argument of such a type.
    fn takes_no_given(&mut self, ty: Val) -> bool;
}

impl Conditions for Tc<'_, '_> {
    fn takes_no_given(&mut self, ty: Val) -> bool {
        let ty = self.m.force(ty);
        ty.as_universe().is_some() || self.undetermined(ty)
    }
}

/// The coercion of `t` from `r` to `s` along `line`, which binds a dimension. Given the level of the types, it is written as a call of the
/// prelude's definition, so that two copies are compared by their arguments; else, and while the prelude is checked, as a bare `coe`.
pub fn coerced(tc: &mut Tc, level: Option<Level>, [r, s, line, t]: [Tm; 4]) -> Tm {
    let i = tc.m.name("i");
    match level.zip(tc.looks.prim()) {
        Some((level, prim)) => {
            let d = tc.m.def_id(prim.coerced);
            let (f, line) = (tc.def(d, &[level]), tc.m.out().lam(i, Binder::Dim, line));
            tc.app(f, &[r, s, line, t])
        }
        None => tc.m.out().named(Node::Coe([r, s, line, t]), &[i]),
    }
}

/// A coercion needs types of a universe: the level of `ty`, or the refusal of a pretype. `of_a_hypothesis`: for the words.
pub fn kan_goal(tc: &mut Tc, tactic: &'static str, of_a_hypothesis: bool, ty: Val) -> Res<Level> {
    let sort = match tc.m.sort_of(tc.cx.depth, ty) {
        Sort::Open(_) => {
            let stated = tc.m.quote(tc.cx, ty);
            tc.sort(tc.cx, stated).unwrap_or(Sort::Pre)
        }
        it => it,
    };
    sort.level().map_err(|_| {
        let code = "tactic-rewrites-into-a-pretype";
        No::new(Kind::RewriteIntoPretype, Class::CallIllFormed, code, tc.at)
            .with("tactic", Part::Word(tactic))
            .with("rewrites", told::rewrites(of_a_hypothesis))
            .with("whole", Part::Val(tc.cx, ty))
    })
}

/// Advice for an author who may have listed a definition to have it computed.
pub fn to_compute_with(listed: Option<(TmId, DefId)>) -> Part {
    listed.map_or(Part::Absent, |(text, d)| {
        let fields = vec![("name", Part::Text(text)), ("definition", Part::Ref(d.0))];
        Part::Form("to-compute-with", fields)
    })
}

/// Advice for `n + 1` in `sum` against a successor in `other`; antt-elab looks whether they are there.
pub fn one_more(cx: Cx, sum: Val, other: Val) -> Part {
    let fields = vec![("sum", Part::Val(cx, sum)), ("other", Part::Val(cx, other))];
    Part::Form("one-more-if", fields)
}
