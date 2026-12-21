// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Showing all of a function's needs.
//!
//! Each method of an impl needs that impl's bounds, and a subtrait's impl needs them again. So they are shown
//! once for the whole call, innermost first, or else a proof would grow exponentially with the depth of a type.
//! An impl that meets a `for<'a>` bound has them shown at `'static`, and `kept.rt` cites those at each `'a`.

use super::kept::Kept;
use super::reused::Met;
use super::{Called, Need};
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::higher_ranked::{Ranked, are_ranked_alike};
use crate::callees::pointer_methods::as_closure;
use crate::callees::recursion::Reached;
use crate::callees::relaxed::Span;
use crate::callees::showing::{Goal, Next, Showing, Then};
use crate::terms::expr::{Binder, Expr, Exprs, Node, count};
use crate::terms::instances::Type;
use crate::walks::Preorder;
use statements::{Constraint, Terms, Value, constraints_of};
use types::{Head, HeadRef};

/// A proof of some bounds, which the later needs can cite.
#[derive(Clone, Drop)]
pub(crate) struct Shared<'a> {
    /// It lacks that proof, and what cites it.
    rule: Expr<'a>,
    binder: Binder<'a>,
    /// The same as the logic's `Kept`, if a `for<'a>` bound cites it.
    kept: Option<Binder<'a>>,
    /// The method's contract and generics, if another call could cite this proof.
    reusable: Option<(Expr<'a>, Expr<'a>)>,
    methods: Vec<Met<'a>>,
    /// Where its goals are.
    first: usize,
    end: usize,
}

/// An impl's method that meets a need, and itself needs methods.
#[derive(Drop)]
struct Method<'a> {
    owner: Head,
    called: Called<'a>,
    needs: Vec<(Need<'a>, Span<'a>, u32)>,
    ranked: Vec<Option<Ranked<'a>>>,
    /// Whether those say all about its constraints, so that another impl's can be compared.
    is_plain: bool,
}

/// Such a method, for the need at this position.
#[derive(Drop)]
struct Nested<'a> {
    position: usize,
    /// The logic's `Relaxing`.
    relaxing: Expr<'a>,
    span: Span<'a>,
    method: Method<'a>,
}

/// One function's needs.
#[derive(Drop)]
struct Asked<'a> {
    needs: Vec<(Need<'a>, Span<'a>, u32)>,
    ranked: Vec<Option<Ranked<'a>>>,
    /// The positions of those that ask for a rule.
    with_rules: Vec<usize>,
    /// Whether the function meets a bound, and isn't the callee itself.
    is_relaxed: bool,
    /// Those whose bounds have no proof yet.
    nested: Vec<Nested<'a>>,
    /// The position of each of the others, with that proof and its method.
    cited: Vec<(usize, Expr<'a>, Called<'a>)>,
    /// The positions of those that have a proof already.
    shown: Vec<(usize, Expr<'a>)>,
    /// Those that an impl's method meets, and that another call could cite.
    methods: Vec<Met<'a>>,
}

impl<'a> Builder<'a> {
    /// The logic's `Shown`. There is a span if the function meets a bound, and isn't the callee itself.
    /// A generic method's leaves out the needs that it is given.
    pub(crate) fn show_all(
        &mut self,
        called: &Called<'a>,
        outer: Option<Span<'a>>,
        are_given: &[bool],
    ) -> Showing<'a> {
        let asked = self.asked_by(called, outer, are_given, None)?;
        if outer.is_none() && are_given.is_empty() {
            self.reused.of_call = asked.methods.clone();
        }
        self.show_asked(asked)
    }

    /// The same for an impl's method, at the lifetimes that a call picks.
    pub(crate) fn show_all_beside(
        &mut self,
        method: &Called<'a>,
        span: Span<'a>,
        kept: &Kept<'a>,
    ) -> Showing<'a> {
        let mut asked = self.asked_by(method, Some(span), &[], None)?;
        let shown = self.shown_by_kept(kept, &asked.needs, &asked.ranked)?;
        for it in std::mem::replace(&mut asked.nested, Vec::new()) {
            if proof_at(&shown, it.position).is_none() {
                asked.nested.push(it);
            }
        }
        asked.shown.extend(shown);
        self.show_asked(asked)
    }

    fn show_asked(&mut self, mut current: Asked<'a>) -> Showing<'a> {
        let (x, mut goals) = (self.exprs, Vec::new());
        let mut shared: Vec<Shared<'a>> = Vec::new();
        let (mut waiting, mut done) = (Vec::new(), Vec::new());
        loop {
            if let Some(it) = current.nested.pop() {
                if let Some(index) = position_like(&it, &done)
                    && let Some(bounds) = shared.get_mut(index)
                {
                    current.cite(x, &it, bounds);
                } else {
                    let inner = self.asked_by(
                        &it.method.called,
                        Some(it.span),
                        &[],
                        Some(it.relaxing),
                    )?;
                    waiting.push((current, it));
                    current = inner;
                }
                continue;
            }

            let first = goals.len();
            current.add_goals(&mut goals);
            let Some((mut asking, it)) = waiting.pop() else {
                return Ok(Next::After(goals, Then::All(shared)));
            };
            let mut bounds = self.shared_bounds(&it, first, goals.len());
            bounds.methods = current.methods.clone();
            asking.cite(x, &it, &mut bounds);
            done.push(it);
            shared.push(bounds);
            current = asking;
        }
    }

    fn shared_bounds(&mut self, it: &Nested<'a>, first: usize, end: usize) -> Shared<'a> {
        let (x, called) = (self.exprs, &it.method.called);
        let generics = self.limited_generics(called);
        let (contract, is_reusable) = (self.contract(called.function), self.may_reuse(it.span));
        let rule = if is_reusable {
            x.after_reusable_bounds()
        } else {
            x.library("after_bounds")
        };
        Shared {
            rule: x.apply(rule, &[it.relaxing, contract, generics]),
            reusable: is_reusable.then_some((contract, generics)),
            methods: Vec::new(),
            binder: x.fresh("bounds"),
            kept: None,
            first,
            end,
        }
    }

    /// `shown` has the proofs for each of the shared bounds, and then those of the function's own needs.
    pub(crate) fn shown_with_shared(
        &mut self,
        shared: &[Shared<'a>],
        shown: &[Expr<'a>],
    ) -> Expr<'a> {
        let Some(last) = shared.last() else {
            return self.each_shown(shown);
        };

        let mut noted = Vec::new();
        for it in shared {
            if let Some(method) = it.reusable
                && let Some(proofs) = shown.get(it.first..it.end)
                && let Some(position) = self.note_bounds(
                    method,
                    self.each_shown(proofs),
                    &noted,
                    &it.methods,
                )
            {
                noted.push((it.binder, position));
            }
        }

        let (x, mut left) = (self.exprs, shown.to_vec());
        let own = statements::take_from(&mut left, last.end);
        let mut all = x.call("for_each", &[self.each_evidence(&own)]);
        for it in shared.iter().rev() {
            let each = self.each_evidence(&statements::take_from(&mut left, it.first));
            if let Some(kept) = it.kept {
                let value = x.call("keep_shown", &[x.bound(it.binder)]);
                all = x.add(Node::Let(kept, value, all));
            }
            all = x.apply(it.rule, &[each, x.lambda(it.binder, all)]);
        }
        x.all_shown(all)
    }

    /// Whether a generic method needs just what a plain one does, apart from what it is given.
    pub(crate) fn needs_the_same(
        &mut self,
        generic: &Called<'a>,
        are_given: &[bool],
        plain: &Called<'a>,
    ) -> Result<bool, Unsupported> {
        let own = not_given(self.needs_and_spans(generic, Span::TheCall)?, are_given);
        Ok(are_identical_needs(&own, &self.needs_and_spans(plain, Span::TheCall)?))
    }

    /// `within` is how the function's bounds are relaxed, unless they are the ones that were asked for.
    fn asked_by(
        &mut self,
        called: &Called<'a>,
        outer: Option<Span<'a>>,
        are_given: &[bool],
        within: Option<Expr<'a>>,
    ) -> Result<Asked<'a>, Unsupported> {
        let all = self.needs_and_spans(called, outer.unwrap_or(Span::TheCall))?;
        let needs = not_given(all, are_given);
        let ranked = not_given(self.ranked_needs(called)?, are_given);
        let mut terms = self.scope_of(called.function)?;
        let constraints = not_given(self.stated(constraints_of(&mut terms))?, are_given);

        let (mut with_rules, mut nested, mut seen) = (Vec::new(), Vec::new(), Vec::new());
        let (mut shown, mut methods) = (Vec::new(), Vec::new());
        for (position, constraint) in constraints.iter().enumerate() {
            if self.asks_rule(&mut terms, constraint) {
                with_rules.push(position);
            } else if let Some((need, span, 0)) = needs.get(position)
                && ranked_at(&ranked, position).is_none()
                && let Some(proof) = self.shown_earlier(need, *span, position, &mut methods)
            {
                shown.push((position, proof));
            } else if let Some((need, span, 0)) = needs.get(position)
                && let Some(method) = self.nested_method(need, &ranked_at(&ranked, position))
            {
                let lasting = self.lasting_subject(&mut terms, constraint);
                let adds_one = lasting.is_some();
                let first = first_like(&mut seen, position, lasting, *span);
                nested.push(Nested {
                    position,
                    relaxing: self.relaxing(called, within, first, adds_one),
                    span: *span,
                    method,
                });
            }
        }

        Ok(Asked {
            needs,
            ranked,
            with_rules,
            is_relaxed: outer.is_some(),
            nested,
            cited: Vec::new(),
            shown,
            methods,
        })
    }

    /// A method's `Self`, if it has to hold for longer than the call. That decides how it is relaxed.
    fn lasting_subject(
        &self,
        terms: &mut Terms<'a>,
        constraint: &Constraint<'a>,
    ) -> Option<Value<'a>> {
        self.declared_span(terms, constraint)?;
        self.subject_of(terms, constraint)
    }

    /// For the function's constraint at this position, which may add a relaxation.
    fn relaxing(
        &mut self,
        called: &Called<'a>,
        within: Option<Expr<'a>>,
        position: usize,
        adds_one: bool,
    ) -> Expr<'a> {
        let (x, number) = (self.exprs, self.exprs.number(count(position)));
        match within {
            None => x.call("as_asked", &[number]),
            Some(outer) if adds_one => {
                let generics = self.limited_generics(called);
                x.call(
                    "and_as_asked",
                    &[outer, self.contract(called.function), generics, number],
                )
            }
            Some(outer) => outer,
        }
    }

    /// Under a `for<'a>`, sharing pays only if an impl meets another such bound inside.
    fn nested_method(
        &mut self,
        need: &Need<'a>,
        ranked: &Option<Ranked<'a>>,
    ) -> Option<Method<'a>> {
        let Some(outer) = ranked else {
            return self.impl_method(need);
        };
        let at_static = self.ranked_at_static(outer)?;
        let (method, mut has_another) = (self.impl_method(&at_static)?, false);
        for it in &method.ranked {
            if let Some(inner) = it {
                has_another |= inner.is_met_by_an_impl();
            }
        }
        if has_another { Some(method) } else { None }
    }

    fn impl_method(&mut self, need: &Need<'a>) -> Option<Method<'a>> {
        let Need::Method(witness, member) = need else {
            return None;
        };
        if !matches!(witness.named, HeadRef::Impl(_))
            || as_closure(witness).is_some()
            || self.position_of_need(need).is_some()
        {
            return None;
        }

        let called = self.method_of(witness, *member)?;
        let needs = self.needs_and_spans(&called, Span::TheCall).ok()?;
        if matches!(self.reach_of(called.function).ok()?, Reached::Cycle(_))
            || !needs.iter().any(|it| matches!(it.0, Need::Method(..)))
            || self.narrowing(&called, *member).ok()?.is_some()
        {
            return None;
        }

        let is_plain = needs.iter().all(|it| it.1 == Span::TheCall && it.2 == 0);
        let ranked = self.ranked_needs(&called).ok()?;
        Some(Method {
            owner: witness.head,
            called,
            needs,
            ranked,
            is_plain,
        })
    }
}

impl<'a> Asked<'a> {
    fn cite(&mut self, x: &'a Exprs, it: &Nested<'a>, bounds: &mut Shared<'a>) {
        let method = it.method.called.clone();
        let Some(Some(ranked)) = self.ranked.get_mut(it.position) else {
            self.cited
                .push((it.position, x.bound(bounds.binder), method));
            return;
        };

        let binder = match bounds.kept {
            Some(binder) => binder,
            None => x.fresh("kept"),
        };
        bounds.kept = Some(binder);
        ranked.kept = Some(Kept {
            proof: x.bound(binder),
            method,
            span: it.span,
        });
    }

    fn add_goals(&self, goals: &mut Vec<Goal<'a>>) {
        for (position, (need, span, taken)) in self.needs.iter().enumerate() {
            goals.push(self.goal(position, need, *span, *taken));
        }
    }

    /// A rule comes first, and then a rank.
    fn goal(&self, position: usize, need: &Need<'a>, span: Span<'a>, taken: u32) -> Goal<'a> {
        if let Some(proof) = proof_at(&self.shown, position) {
            return Goal::Shown(proof);
        }
        let ranked = ranked_at(&self.ranked, position);
        if let Need::Method(witness, member) = need
            && self.with_rules.contains(&position)
        {
            return Goal::ByRule(witness.clone(), *member, ranked, span);
        }
        if let Some(it) = ranked {
            return Goal::Ranked(it, span);
        }

        match need {
            _ if taken > 0 => Goal::ForAll(need.clone(), taken, span),
            Need::Method(witness, member) if let Some(bounds) = self.cited_at(position) =>
                Goal::MethodBy(witness.clone(), *member, span, bounds),
            Need::GenericMethod(witness, member)
                if let Some(plain) = self.cited_beside(witness, span) => Goal::GenericMethodBy(
                witness.clone(),
                *member,
                span,
                plain,
            ),
            Need::Method(..)
            | Need::GenericMethod(..)
            | Need::FamilyMethod(..)
            | Need::TypeLives(_) => Goal::Relaxed(need.clone(), span),
            _ if self.is_relaxed => Goal::Relaxed(need.clone(), span),
            _ => Goal::Need(need.clone()),
        }
    }

    fn cited_at(&self, position: usize) -> Option<Expr<'a>> {
        Some(self.cited.iter().find(|it| it.0 == position)?.1)
    }

    /// The proof that a plain method of this witness cites, and that method.
    fn cited_beside(&self, witness: &Type<'a>, span: Span<'a>) -> Option<(Expr<'a>, Called<'a>)> {
        for (position, bounds, method) in &self.cited {
            if let Some((Need::Method(its, _), its_span, _)) = self.needs.get(*position)
                && *its_span == span
                && is_identical(its, witness)
            {
                return Some((*bounds, method.clone()));
            }
        }
        None
    }
}

fn not_given<T: Drop>(all: Vec<T>, are_given: &[bool]) -> Vec<T> {
    let mut others = Vec::new();
    for (position, it) in all.into_iter().enumerate() {
        if are_given.get(position) != Some(&true) {
            others.push(it);
        }
    }
    others
}

fn proof_at<'a>(shown: &[(usize, Expr<'a>)], position: usize) -> Option<Expr<'a>> {
    Some(shown.iter().find(|it| it.0 == position)?.1)
}

pub(super) fn ranked_at<'a>(ranked: &[Option<Ranked<'a>>], position: usize) -> Option<Ranked<'a>> {
    ranked.get(position)?.clone()
}

/// The position of the first method that is relaxed as this one is.
fn first_like<'a>(
    seen: &mut Vec<(usize, Option<Value<'a>>, Span<'a>)>,
    position: usize,
    subject: Option<Value<'a>>,
    span: Span<'a>,
) -> usize {
    for (first, its_subject, its_span) in seen.iter() {
        if *its_span == span && is_same_subject(&subject, its_subject) {
            return *first;
        }
    }
    seen.push((position, subject, span));
    position
}

fn is_same_subject<'a>(one: &Option<Value<'a>>, other: &Option<Value<'a>>) -> bool {
    match (one, other) {
        (Some(a), Some(b)) => a.is(b),
        _ => one.is_none() && other.is_none(),
    }
}

fn position_like<'a>(one: &Nested<'a>, done: &[Nested<'a>]) -> Option<usize> {
    for (position, other) in done.iter().enumerate() {
        if one.relaxing == other.relaxing
            && one.span == other.span
            && have_the_same_bounds(&one.method, &other.method)
        {
            return Some(position);
        }
    }
    None
}

fn have_the_same_bounds<'a>(one: &Method<'a>, other: &Method<'a>) -> bool {
    for (a, b) in one.ranked.iter().zip(other.ranked.iter()) {
        if !are_ranked_alike(a, b) {
            return false;
        }
    }
    (one.owner == other.owner || one.is_plain && other.is_plain)
        && are_identical_needs(&one.needs, &other.needs)
}

pub(crate) fn are_identical_needs<'a>(
    one: &[(Need<'a>, Span<'a>, u32)],
    other: &[(Need<'a>, Span<'a>, u32)],
) -> bool {
    if one.len() != other.len() {
        return false;
    }
    for (a, b) in one.iter().zip(other.iter()) {
        if a.1 != b.1 || a.2 != b.2 || !is_identical_need(&a.0, &b.0) {
            return false;
        }
    }
    true
}

/// Unlike `is_same_need`, this compares lifetimes.
pub(super) fn is_identical_need<'a>(one: &Need<'a>, other: &Need<'a>) -> bool {
    match (one, other) {
        (Need::OutlivedBy(a, b), Need::OutlivedBy(c, d)) => a == c && b == d,
        (Need::SelfOutlives(a, b), Need::SelfOutlives(c, d)) => {
            is_identical(a, c) && is_identical(b, d)
        }
        (Need::Lasts(a), Need::Lasts(b)) => a == b,
        (Need::TypeLives(a), Need::TypeLives(b)) => is_identical(a, b),
        (Need::HiddenLasts(a), Need::HiddenLasts(b)) => a == b,
        (Need::FindsAlive(a), Need::FindsAlive(b)) => a == b,
        (Need::MeetLasts(a), Need::MeetLasts(b))
        | (Need::CanCall(a), Need::CanCall(b))
        | (Need::IsCopy(a), Need::IsCopy(b))
        | (Need::IsUnpin(a), Need::IsUnpin(b))
        | (Need::IsFnPtr(a), Need::IsFnPtr(b))
        | (Need::IsPlain(a), Need::IsPlain(b)) => is_identical(a, b),
        (Need::Fits(a, i), Need::Fits(b, j)) => i == j && is_identical(a, b),
        (Need::IsMarked(i, a), Need::IsMarked(j, b)) => i == j && is_identical(a, b),
        (Need::Constant(a, i), Need::Constant(b, j)) => i.index == j.index && is_identical(a, b),
        (Need::Part(a, i), Need::Part(b, j)) => i == j && is_identical(a, b),
        (Need::Method(a, i), Need::Method(b, j))
        | (Need::GenericMethod(a, i), Need::GenericMethod(b, j)) => {
            i.index == j.index
                && i.assumes == j.assumes
                && i.provisos == j.provisos
                && is_identical(a, b)
        }
        (Need::FamilyFact(a, i, m), Need::FamilyFact(b, j, n))
        | (Need::FamilyMethod(a, i, m), Need::FamilyMethod(b, j, n)) => {
            i == j && m == n && is_identical(a, b)
        }
        _ => false,
    }
}

pub(crate) fn is_identical<'a>(one: &Type<'a>, other: &Type<'a>) -> bool {
    let (mut parts, mut other_parts) = (Preorder::of(one), Preorder::of(other));
    while let Some(a) = parts.next()
        && let Some(b) = other_parts.next()
    {
        if a.head != b.head || a.lifetimes != b.lifetimes || a.parts.len() != b.parts.len() {
            return false;
        }
        if !Type::ptr_eq(a, b) {
            parts.enter(&a.parts);
            other_parts.enter(&b.parts);
        }
    }
    true
}
