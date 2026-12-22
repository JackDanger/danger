// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Showing a need, whose proof may rest on other needs.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::kept::Kept;
use crate::callees::bounds::sharing::Shared;
use crate::callees::bounds::{Called, Need};
use crate::callees::by_lifetimes::ForAll;
use crate::callees::generic::{Given, GivenTo, ImplMethod, Weakened};
use crate::callees::higher_ranked::Ranked;
use crate::callees::relaxed::Span;
use crate::items::Member;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use crate::terms::refusals::Flaw;
use crate::walks::{Fold, Visit};

/// Each has the arguments of the function that `begin_goal` calls.
#[derive(Drop)]
pub(crate) enum Goal<'a> {
    All(Called<'a>, Option<Span<'a>>),
    AllBeside(Called<'a>, Span<'a>, Kept<'a>),
    Shown(Expr<'a>),
    Need(Need<'a>),
    /// This rule takes the need's proof.
    By(Expr<'a>, Need<'a>),
    Method(Type<'a>, Member<'a>, Span<'a>),
    MethodBy(Type<'a>, Member<'a>, Span<'a>, Expr<'a>),
    ByRule(Type<'a>, Member<'a>, Option<Ranked<'a>>, Span<'a>),
    AsWritten(Called<'a>, Span<'a>),
    Exactly(Called<'a>, Span<'a>, Option<Expr<'a>>),
    Relaxed(Need<'a>, Span<'a>),
    /// This rule takes the need's proof, which is relaxed unless it is of a part.
    RelaxedBy(Expr<'a>, Need<'a>, Span<'a>),
    ForAll(Need<'a>, u32, Span<'a>),
    Ranked(Ranked<'a>, Span<'a>),
    Fixed(Type<'a>, Member<'a>, Vec<Expr<'a>>, Span<'a>),
    InCycle(Need<'a>, Span<'a>),
    WithGiven(
        Expr<'a>,
        GivenTo,
        Vec<(Need<'a>, Span<'a>)>,
        Vec<Option<Ranked<'a>>>,
        Vec<bool>,
    ),
    Given(Need<'a>, Span<'a>, GivenTo),
    /// A `clone` that a generic method is given for an `ExactClone` bound.
    GivenExact(Type<'a>, Member<'a>, Span<'a>),
    Entailed(Need<'a>, Span<'a>, Given<'a>),
    /// With a proof of a plain method's bounds, and that method.
    GenericMethodBy(Type<'a>, Member<'a>, Span<'a>, (Expr<'a>, Called<'a>)),
    ByImpl(Type<'a>, Member<'a>, Span<'a>, Expr<'a>),
    NotGiven(Called<'a>, Span<'a>, Vec<bool>),
}

/// What becomes of the proofs that a goal waits for.
#[derive(Drop)]
pub(crate) enum Then<'a> {
    Apply(Expr<'a>),
    /// By this rule, which then takes `refl`.
    Fact(&'static str),
    RelaxedFact,
    /// This takes them, and gives the logic's `Evidence`.
    Evidence(Expr<'a>),
    All(Vec<Shared<'a>>),
    /// They are this method's bounds.
    MethodBy(Type<'a>, Member<'a>, Span<'a>),
    PointerMethod(Expr<'a>),
    InCycle(Called<'a>, &'a goals::Planned),
    /// This and the next have the need's provisos.
    ForAll(ForAll, Option<Expr<'a>>),
    RelaxedForAll(ForAll, Option<Expr<'a>>),
    EachCall(ForAll, Member<'a>),
    /// By this rule, which takes them as one list.
    Each(Expr<'a>),
    WithGiven(Expr<'a>),
    Weaken(Weakened<'a>),
    /// A rule whose result says what it is applied to.
    PromisingLess(Expr<'a>),
    ImplMethod(ImplMethod<'a>),
    KeepAlone(Type<'a>, Member<'a>),
    EntailedMethod(Expr<'a>),
}

#[derive(Drop)]
pub(crate) enum Next<'a> {
    Shown(Expr<'a>),
    After(Vec<Goal<'a>>, Then<'a>),
}

pub(crate) type Showing<'a> = Result<Next<'a>, Unsupported>;

impl<'a> Builder<'a> {
    pub(crate) fn show_goal(&mut self, goal: Goal<'a>) -> Result<Expr<'a>, Unsupported> {
        let outer = self.reused.is_for_a_call;
        self.reused.is_for_a_call = matches!(
            goal,
            Goal::All(_, None) | Goal::WithGiven(_, GivenTo::Method, ..)
        );
        let shown = self.show_with_parts(goal);
        self.reused.is_for_a_call = outer;
        shown
    }

    fn show_with_parts(&mut self, goal: Goal<'a>) -> Result<Expr<'a>, Unsupported> {
        let (mut fold, mut visit) = (Fold::new(), Visit::Enter(goal));
        loop {
            let next = match visit {
                Visit::Enter(goal) => self.begin_goal(&goal),
                Visit::Leave(then, shown) => self.end_goal(&then, &shown),
                Visit::Done(proof) => return Ok(proof),
            };
            visit = match next {
                Ok(Next::Shown(proof)) => fold.value(proof),
                Ok(Next::After(goals, then)) => fold.after(goals, then),
                Err(cause) => return Err(self.abandon_goals(fold, cause)),
            };
        }
    }

    fn begin_goal(&mut self, goal: &Goal<'a>) -> Showing<'a> {
        match goal {
            Goal::All(called, span) => self.show_all(called, *span, &[]),
            Goal::AllBeside(method, span, kept) => self.show_all_beside(method, *span, kept),
            Goal::Shown(proof) => Ok(Next::Shown(*proof)),
            Goal::Need(need) => self.show_need(need),
            Goal::By(rule, need) => Ok(Next::After(
                vec![Goal::Need(need.clone())],
                Then::Apply(*rule),
            )),
            Goal::Method(witness, member, span) => self.show_method(witness, *member, *span),
            Goal::MethodBy(witness, member, span, bounds) => self.show_method_by(
                witness,
                *member,
                *span,
                Some(*bounds),
            ),
            Goal::Exactly(method, span, bounds) => self.show_exactly(
                method.clone(),
                *span,
                *bounds,
            ),
            Goal::ByRule(witness, member, ranked, span) => self.show_by_rule(
                witness, *member, ranked, *span,
            ),
            Goal::AsWritten(method, span) => self.show_as_written(method.clone(), *span, None),
            Goal::Relaxed(need, span) => self.show_relaxed(need, *span),
            Goal::RelaxedBy(rule, need, span) => Ok(match need {
                Need::Part(..) => Next::After(
                    vec![Goal::By(*rule, need.clone())],
                    Then::RelaxedFact,
                ),
                _ => Next::After(vec![Goal::Relaxed(need.clone(), *span)], Then::Apply(*rule)),
            }),
            Goal::ForAll(need, taken, span) => self.show_for_all(need, *taken, *span),
            Goal::InCycle(need, span) => self.need_in_cycle(need, *span),
            Goal::Ranked(it, span) => self.show_ranked(it, *span),
            Goal::Fixed(witness, member, fixed, span) => self.show_fixed(
                witness, *member, fixed, *span,
            ),
            Goal::WithGiven(own, to, given, ranked, are_exact) => self.show_with_given(
                *own, *to, given, ranked, are_exact,
            ),
            Goal::Given(need, span, to) => self.show_given(need, *span, *to),
            Goal::GivenExact(witness, member, span) => self.show_weakened(
                witness,
                *member,
                &[],
                *span,
                GivenTo::Method,
                true,
            ),
            Goal::Entailed(need, span, given) => self.entailed(need, *span, given),
            Goal::GenericMethodBy(witness, member, span, shared) => self.show_generic_method(
                witness,
                *member,
                *span,
                Some(shared),
            ),
            Goal::ByImpl(witness, member, span, serves) => self.show_by_impl(
                witness, *member, *span, *serves, None,
            ),
            Goal::NotGiven(called, span, are_given) => self.show_all(
                called,
                Some(*span),
                are_given,
            ),
        }
    }

    fn end_goal(&mut self, then: &Then<'a>, shown: &[Expr<'a>]) -> Showing<'a> {
        let x = self.exprs;
        Ok(Next::Shown(match then {
            Then::Apply(rule) => x.apply(*rule, shown),
            Then::Fact(rule) => x.apply(x.call(rule, shown), &[x.refl()]),
            Then::RelaxedFact => self.relaxed_fact(shown),
            Then::Evidence(rule) => self.by_evidence(x.apply(*rule, shown)),
            Then::All(shared) => self.shown_with_shared(shared, shown),
            Then::MethodBy(witness, member, span) => {
                return self.show_method_by(witness, *member, *span, shown.first().copied());
            }
            Then::PointerMethod(rule) => self.shown_pointer_method(*rule, shown),
            Then::InCycle(method, planned) => self.shown_in_cycle(method, planned, shown),
            Then::ForAll(all, provisos) => self.shown_for_all(*all, *provisos, shown)?,
            Then::RelaxedForAll(all, provisos) => {
                let each = self.shown_for_all(*all, *provisos, shown)?;
                x.call("relaxed_for_all", &[x.number(all.taken), x.refl(), each])
            }
            Then::EachCall(all, member) => self.shown_for_each_call(*all, *member, shown)?,
            Then::Each(rule) => x.apply(*rule, &[self.each_shown(shown)]),
            Then::WithGiven(own) => {
                let mut all = vec![*own];
                all.extend_from_slice(shown);
                self.each_shown(&all)
            }
            Then::Weaken(method) => return self.weaken(method),
            Then::PromisingLess(rule) => x.apply(*rule, &self.by_own_evidence(shown)),
            Then::ImplMethod(method) => self.shown_by_impl(*method, shown),
            Then::KeepAlone(witness, member) => {
                let proof = self.found(shown.first().copied(), Flaw::IllTyped)?;
                self.keep_alone(witness, *member, proof).unwrap_or(proof)
            }
            Then::EntailedMethod(rule) => x.apply(*rule, &[self.each_entailed(shown)]),
        }))
    }

    fn abandon_goals(
        &mut self,
        mut fold: Fold<Goal<'a>, Then<'a>, Expr<'a>>,
        mut cause: Unsupported,
    ) -> Unsupported {
        while let Some(then) = fold.abandon() {
            if let Then::ForAll(all, _)
            | Then::RelaxedForAll(all, _)
            | Then::EachCall(all, _) = then
                && let Err(other) = self.end_for_all(all)
            {
                cause = other;
            }
        }
        cause
    }
}
