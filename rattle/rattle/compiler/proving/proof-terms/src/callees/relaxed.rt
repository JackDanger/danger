// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound's methods, which a callee may ask to run after the call.
//!
//! The logic's rules read the relaxations off the constraint. A proof differs only by their lifetime.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::provisos::Supposed;
use crate::callees::bounds::{Called, Need};
use crate::callees::pointer_methods::as_closure;
use crate::callees::recursion::{ANOTHER_IMPL, Reached};
use crate::callees::showing::{Goal, Next, Showing, Then};
use crate::handles::Ty;
use crate::items::Member;
use crate::terms::expr::{Expr, Exprs, Node, count, plus, sum};
use crate::terms::instances::Type;
use crate::terms::refusals::Flaw;
use crate::terms::rewrite::Rewrite;
use crate::walks::Pending;
use goals::{Library, Planned};
use statements::{Constraint, Region, Terms, Value, all_constraints};
use std::ops::Range;
use types::{Head, Lifetime, Parameter, TraitRef};

/// How long a bound has to hold.
#[derive(Clone, Copy, PartialEq)]
#[total]
pub(crate) enum Span<'a> {
    TheCall,
    /// A meet of lifetimes.
    Throughout(Expr<'a>),
}

impl<'a> Span<'a> {
    /// For a need of an impl that meets a bound for `outer`.
    pub(crate) fn within(self, outer: Span<'a>) -> Span<'a> {
        match self {
            Span::TheCall => outer,
            Span::Throughout(_) => self,
        }
    }
}

/// One of the caller's lifetimes that is the same in all of its calls.
#[derive(Clone, Copy, PartialEq)]
#[total]
pub(crate) enum OwnLifetime {
    InSlot(usize),
    /// An opened `dyn`'s.
    WithKey(u32),
    /// The one that its bounds hold for.
    OfBounds,
    /// A local key again, at a position that isn't fixed. Only those are known to be alive.
    Alive(u32),
}

/// What the call that is being described needs of lifetimes, besides its callee's own.
#[derive(Drop)]
pub(crate) struct CallLifetimes<'a> {
    /// The regions that the derivation gives. The caller's own lifetimes come after those.
    given: Vec<Expr<'a>>,
    own: Vec<OwnLifetime>,
    /// Each lifetime that a bound which the call uses mentions, and its position.
    pub(crate) in_bound: Vec<(Region, Expr<'a>)>,
    /// The same for the caller's own among those, each as the derivation gives it.
    given_own: Vec<(Expr<'a>, Expr<'a>)>,
    /// Pairs of positions that its witnesses need, in which the second outlives the first.
    pub(crate) bounds: Vec<Expr<'a>>,
    /// How many lifetimes the need that is being shown is for all of.
    pub(crate) arguments: u32,
    /// What it may suppose of those, outermost first.
    pub(crate) supposed: Vec<Supposed<'a>>,
    /// The pairs that each `for<'a>` around that need implies, after the variable that shows them.
    pub(crate) related: Vec<(Expr<'a>, Vec<(Expr<'a>, Expr<'a>)>)>,
    /// Whether its proofs have `lasts`, which says that each of these is alive.
    pub(crate) are_alive: bool,
    /// For a pointer's code: the lifetime of a call, and the types' tokens that `tokens` has for that long.
    pub(crate) pointer_tokens: Option<(Expr<'a>, Vec<Expr<'a>>)>,
}

impl<'a> CallLifetimes<'a> {
    pub(crate) fn new(given: &[Expr<'a>]) -> Self {
        CallLifetimes {
            given: given.to_vec(),
            own: Vec::new(),
            in_bound: Vec::new(),
            given_own: Vec::new(),
            bounds: Vec::new(),
            arguments: 0,
            supposed: Vec::new(),
            related: Vec::new(),
            are_alive: true,
            pointer_tokens: None,
        }
    }

    /// Whether the call works at any lifetimes that meet its callee's own bounds.
    pub(crate) fn is_plain(&self) -> bool {
        self.bounds.is_empty() && self.own.is_empty()
    }

    pub(crate) fn of_bound(&self, region: Region) -> Option<Expr<'a>> {
        Some(self.in_bound.iter().find(|it| it.0 == region)?.1)
    }

    /// Those that the bound is for all of. It may not mention each.
    pub(crate) fn higher_ranked(&self, x: &'a Exprs) -> Vec<Expr<'a>> {
        let mut length = 0u32;
        for (region, _) in &self.in_bound {
            if let Region::Bound { depth: 0, index } = *region {
                length = length.max(index.saturating_add(1));
            }
        }

        let mut picked = Vec::new();
        for index in 0..length {
            picked.push(
                self.of_bound(Region::Bound { depth: 0, index })
                    .unwrap_or(x.list(&[])),
            );
        }
        picked
    }
}

/// Adds the lifetimes that have a position in `lifetimes_in`, in the same order.
pub(crate) fn list_regions(ty: &Value<'_>, all: &mut Vec<Region>) {
    let mut pending = Pending::of((ty.clone(), 0u32));
    while let Some((value, outer)) = pending.next() {
        let (inner, mut at) = (value.binders_inside(outer), value.arguments());
        for region in &at.regions {
            all.extend(outside(*region, inner));
        }
        while let Some(part) = at.values.pop() {
            if !takes_a_witness(&value, at.values.len()) {
                pending.enter_one((part, inner));
            }
        }
    }
}

fn takes_a_witness(ty: &Value<'_>, index: usize) -> bool {
    let Some(data) = ty.as_data() else {
        return false;
    };
    matches!(data.item().generics().parameters().get(index), Some(Parameter::Witness(_)))
}

/// As it is written outside these binders, unless one of them binds it.
pub(crate) fn outside(region: Region, binders: u32) -> Option<Region> {
    match region {
        Region::Bound { depth, index } => Some(Region::Bound {
            depth: depth.checked_sub(binders)?,
            index,
        }),
        _ => Some(region),
    }
}

/// It goes into every form that a cited type can have.
pub(crate) fn substituted<'a>(
    x: &'a Exprs,
    expr: Expr<'a>,
    pairs: &[(Expr<'a>, Expr<'a>)],
) -> Expr<'a> {
    let mut rewrite = Rewrite::of(x, expr);
    while let Some(part) = rewrite.next() {
        match (pairs.iter().find(|it| it.0 == part), x.node(part)) {
            (Some(pair), _) => rewrite.put(pair.1),
            (
                None,
                Node::Apply(..)
                | Node::Pair(..)
                | Node::Lambda(..)
                | Node::Project(..)
                | Node::Record(..)
                | Node::Let(..),
            ) => rewrite.enter(),
            _ => rewrite.put(part),
        }
    }
    rewrite.result()
}

pub(crate) fn says_it_lasts(constraint: &Constraint<'_>, region: Region) -> bool {
    matches!(constraint, Constraint::LastsTheCall(slot) if Region::Slot(slot.index) == region)
}

impl<'a> Builder<'a> {
    /// A method's `Self`.
    pub(crate) fn subject_of(
        &self,
        terms: &mut Terms<'a>,
        constraint: &Constraint<'a>,
    ) -> Option<Value<'a>> {
        let (Constraint::Method(witness, ..)
        | Constraint::GenericMethod(witness, ..)
        | Constraint::FamilyMethod(witness, ..)) = constraint
        else {
            return None;
        };
        Some(self.trait_and_subject(terms, witness)?.1)
    }

    fn trait_and_subject(
        &self,
        terms: &mut Terms<'a>,
        witness: &Value<'a>,
    ) -> Option<(TraitRef<'a>, Value<'a>)> {
        match terms.scope.bound_of(witness) {
            Ok((of, at)) => Some((of, at.values[0].clone())),
            Err(error) => self.tried(Err(error)),
        }
    }

    /// A method holds throughout the meet of these, if for longer than the call.
    pub(crate) fn declared_span(
        &self,
        terms: &mut Terms<'a>,
        constraint: &Constraint<'a>,
    ) -> Option<Vec<Region>> {
        if let Constraint::TypeLives(_, Some(life)) = constraint {
            return Some(vec![*life]);
        }
        let (Constraint::Method(witness, ..)
        | Constraint::GenericMethod(witness, ..)
        | Constraint::FamilyMethod(witness, ..)) = constraint
        else {
            return None;
        };
        self.tried(terms.span_of(witness))?
    }

    /// `outer` is the span of the bound that it meets.
    pub(crate) fn needs_and_spans(
        &mut self,
        called: &Called<'a>,
        outer: Span<'a>,
    ) -> Result<Vec<(Need<'a>, Span<'a>, u32)>, Unsupported> {
        let (terms, all) = self.constrained_scope_of(called.function)?;
        self.needs_among(terms, all.as_slice(), called, outer)
    }

    pub(crate) fn needs_in_scope(
        &mut self,
        mut terms: Terms<'a>,
        called: &Called<'a>,
        outer: Span<'a>,
    ) -> Result<Vec<(Need<'a>, Span<'a>, u32)>, Unsupported> {
        let all = self.stated(all_constraints(&mut terms, self.plan.summaries()))?;
        self.needs_among(terms, all.as_slice(), called, outer)
    }

    fn needs_among(
        &mut self,
        mut terms: Terms<'a>,
        all: &[Constraint<'a>],
        called: &Called<'a>,
        outer: Span<'a>,
    ) -> Result<Vec<(Need<'a>, Span<'a>, u32)>, Unsupported> {
        let mut needs = Vec::new();
        for constraint in all {
            let taken = terms.lifetimes_taken(constraint);
            let span = match &self.declared_span(&mut terms, constraint) {
                Some(all) => Span::Throughout(self.span_at(&mut terms, all, Some(called))?),
                None => outer,
            };
            needs.push((self.need_of(&mut terms, constraint, called)?, span, taken));
        }
        Ok(needs)
    }

    pub(crate) fn show_method(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        span: Span<'a>,
    ) -> Showing<'a> {
        self.check_is_promised(witness, member)?;
        match &self.drop_by_impl(witness) {
            Some(by_impl) => self.show_method_by(by_impl, member, span, None),
            None => self.show_method_by(witness, member, span, None),
        }
    }

    /// The same, perhaps with a proof of its impl's bounds.
    pub(crate) fn show_method_by(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        span: Span<'a>,
        bounds: Option<Expr<'a>>,
    ) -> Showing<'a> {
        let (given, own) = (
            self.assumed_by_bound(witness, member)?,
            self.assumed_by_code(witness, member)?,
        );
        if let Some(rule) = self.by_implied(member, &given, &own)? {
            let member = self.assuming(member, &own);
            let goal = match bounds {
                Some(shown) => Goal::MethodBy(witness.clone(), member, span, shown),
                None => Goal::Method(witness.clone(), member, span),
            };
            return Ok(Next::After(vec![goal], Then::Apply(rule)));
        }

        if let Some(pointer) = &as_closure(witness) {
            return self.show_pointer_method(pointer, member, span);
        }
        if self.is_blind(witness) {
            return self.unsupported(
                "passing on an opened `dyn`'s `Clone` beside ghost members, or its bound with clauses on a type that it gives",
            );
        }

        let need = Need::Method(witness.clone(), member);
        self.check_no_rule(&need)?;
        if let Some((position, constraint)) = self.own_constraint(&need) {
            return match &self.own_instance(position, &need) {
                _ if self.is_of_opened_future(witness) => Ok(Next::Shown(self.show_opened_future(
                    position,
                    &constraint,
                    witness,
                    span,
                )?)),
                None if self.is_restated(witness, member) => {
                    let shown = self.show_own(position, &constraint, span)?;
                    let promised = self.own_callable(position, &need);
                    Ok(Next::Shown(self.plain_when_opened(member, promised, shown)))
                }
                _ => Ok(Next::Shown(self.show_own_at(position, &constraint, &need, span)?)),
            };
        }
        if self.root_of(witness).is_some() {
            let (goal, method) = self.method_of_family(witness, member, span)?;
            return Ok(Next::After(vec![goal], Then::Apply(method.rule)));
        }
        let Some(method) = self.method_of(witness, member) else {
            return self.unsupported("a bound whose method is built in or has a default body");
        };

        match &self.narrowing(&method, member)? {
            Some(it) => Ok(self.show_narrowed(method, it, span)),
            None => self.show_as_written(method, span, bounds),
        }
    }

    /// An impl's method, with the lifetimes that it has itself.
    pub(crate) fn show_as_written(
        &mut self,
        method: Called<'a>,
        span: Span<'a>,
        bounds: Option<Expr<'a>>,
    ) -> Showing<'a> {
        match self.ensuring_less(&method) {
            Some(rule) => Ok(Next::After(
                vec![Goal::Exactly(method, span, bounds)],
                Then::Apply(rule),
            )),
            None => self.show_exactly(method, span, bounds),
        }
    }

    /// The same, with its whole contract.
    pub(crate) fn show_exactly(
        &mut self,
        method: Called<'a>,
        span: Span<'a>,
        bounds: Option<Expr<'a>>,
    ) -> Showing<'a> {
        let x = self.exprs;
        self.check_is_plain(method.function)?;
        self.check_unconditional(&method)?;
        let function = [
            self.contract(method.function),
            self.limited_generics(&method),
        ];
        let reach = self.reach_of(method.function)?;
        if !reach.is_lower() {
            self.rule_out_debts();
        }
        let is_lower = reach.is_lower();
        let how = match reach {
            Reached::Lower => x.library("a_lower_method"),
            Reached::Partial => x.call("a_partial_method", &[self.never_total()]),
            Reached::Cycle(planned) => return self.show_in_cycle(method, planned, span),
        };

        let (roams, same) = (self.may_roam(method.function), self.identity());
        let used = self.is_called(method.function, function[0], is_lower);
        let used = x.apply(how, &[used]);
        let rule = x.apply(x.call("from_method", &function), &[used, same, same, roams]);
        Ok(match bounds {
            Some(bounds) => Next::Shown(self.by_evidence(x.apply(rule, &[bounds]))),
            None => Next::After(vec![Goal::All(method, Some(span))], Then::Evidence(rule)),
        })
    }

    /// Its only bounds are the caller's own.
    fn show_in_cycle(
        &mut self,
        method: Called<'a>,
        planned: &'a Planned,
        span: Span<'a>,
    ) -> Showing<'a> {
        let goals = self.needs_in_cycle(&method, span)?;
        Ok(Next::After(goals, Then::InCycle(method, planned)))
    }

    pub(crate) fn need_in_cycle(&mut self, need: &Need<'a>, span: Span<'a>) -> Showing<'a> {
        if let Need::FindsAlive(local) = need {
            let (x, proof) = (self.exprs, self.finds_alive(local)?);
            return Ok(Next::Shown(x.call("alive_in_cycle", &[x.refl(), proof])));
        }
        let is_code = matches!(
            need,
            Need::Method(..)
                | Need::GenericMethod(..)
                | Need::FamilyMethod(..)
                | Need::CanCall(_)
                | Need::CanCallPointer(_)
        );
        match &self.own_constraint(need) {
            Some((position, own)) if is_code || self.own_instance(*position, need).is_some() => Ok(
                Next::Shown(self.own_in_cycle(*position, own, span)?),
            ),
            None if matches!(need, Need::CanCallPointer(ty) if !self.is_own_total_pointer(ty)) =>
                Ok(Next::Shown(self.exprs.call("pointer_in_cycle", &[self.exprs.refl()]))),
            None if is_code => self.unsupported(ANOTHER_IMPL),
            _ => Ok(Next::After(
                vec![Goal::Relaxed(need.clone(), span)],
                Then::Fact("fact_in_cycle"),
            )),
        }
    }

    pub(crate) fn shown_in_cycle(
        &mut self,
        method: &Called<'a>,
        planned: &Planned,
        each: &[Expr<'a>],
    ) -> Expr<'a> {
        let (x, shown) = (self.exprs, self.all_in_cycle(each));
        let size = self.at_levels_of(method.function, planned.cite(Library::Goals, "size"));
        let rule = x.call(
            "relaxed_in_cycle",
            &[
                self.contract(method.function),
                self.generics_of(method),
                size,
            ],
        );
        x.apply(
            rule,
            &[
                x.refl(),
                x.refl(),
                self.is_offered(method.function),
                self.may_roam(method.function),
                shown,
            ],
        )
    }

    /// A need of an impl's method.
    pub(crate) fn show_relaxed(&mut self, need: &Need<'a>, span: Span<'a>) -> Showing<'a> {
        let x = self.exprs;
        Ok(Next::Shown(match (need, &self.own_constraint(need)) {
            (Need::Method(witness, member), _) => return self.show_method(witness, *member, span),
            (Need::GenericMethod(witness, member), _) => {
                return self.show_generic_method(witness, *member, span, None);
            }
            (Need::FamilyMethod(..), Some((position, constraint))) => self.show_own(
                *position, constraint, span,
            )?,
            (Need::FamilyMethod(witness, index, position), None) => {
                return self.show_family(witness, *index, *position, span);
            }
            (Need::Lasts(_), Some((position, constraint))) if span == Span::TheCall =>
                self.show_own(*position, constraint, span)?,
            (Need::Lasts(meet), _) if self.exprs.split(*meet, "meet_of").is_some() =>
                self.show_parts_last(self.parts_in(*meet), span)?,
            (Need::Lasts(lifetime), _) => self.show_lasts(*lifetime, span)?,
            (Need::HiddenLasts(slot), _) if matches!(span, Span::Throughout(..)) => {
                let own = self.own_region(
                    &self.terms(),
                    Region::Slot(*slot),
                    &self.first_variables(),
                );
                self.show_lasts(own, span)?
            }
            (Need::FindsAlive(_), _) if self.is_as_stated(span) => return self.show_need(need),
            (Need::FindsAlive(local), _) => x.call(
                "relaxed_alive",
                &[x.refl(), self.finds_alive(local)?],
            ),
            (Need::MeetLasts(witness), _) => self.show_meet_lasts(witness, span)?,
            (Need::TypeLives(ty), _) => return self.show_lives(ty, span),
            (Need::HiddenLasts(_) | Need::CanCall(_), Some((position, constraint))) =>
                self.show_own(*position, constraint, span)?,
            (
                Need::Fits(..)
                | Need::IsCopy(_)
                | Need::IsUnpin(_)
                | Need::IsFnPtr(_)
                | Need::IsMarked(..)
                | Need::IsPlain(_)
                | Need::Part(..)
                | Need::ErasedPart(..)
                | Need::Constant(..)
                | Need::FamilyFact(..)
                | Need::OutlivedBy(..)
                | Need::SelfOutlives(..),
                _,
            ) => {
                if self.is_as_stated(span) {
                    return self.show_need(need);
                }
                return Ok(Next::After(vec![Goal::Need(need.clone())], Then::RelaxedFact));
            }
            (Need::CanCallPointer(_), _) => {
                let rule = self.exprs.call("relaxed_pointer", &[self.exprs.refl()]);
                return Ok(Next::After(vec![Goal::Need(need.clone())], Then::Apply(rule)));
            }
            (Need::CanCall(ty), None) => {
                let lasts = self.show_lasts(self.outer_lifetime(ty)?, span)?;
                x.call("relaxed_can_call", &[x.refl(), lasts])
            }
            _ => return self.show_need(need),
        }))
    }

    /// The function's own lifetime that has this position.
    pub(crate) fn own_at_position(&self, lifetime: Expr<'a>) -> Option<OwnLifetime> {
        let described = &self.calling.described;
        for (offset, own) in described.own.iter().enumerate() {
            if self.at_position("regions", sum(described.given.len(), offset)) == lifetime {
                return Some(*own);
            }
        }
        None
    }

    /// The checker tests it at the call, and `outlive` has the proofs.
    pub(crate) fn witness_bound(&mut self, shorter: Expr<'a>, longer: Expr<'a>) -> Expr<'a> {
        self.check_not_picked(shorter);
        self.check_not_picked(longer);

        let (x, mut rest) = (self.exprs, self.exprs.the("outlive"));
        for _ in 0..self.calling.described.bounds.len() {
            rest = x.field(rest, "1");
        }

        self.calling.described.bounds.push(x.pair(
            self.position_of(shorter),
            self.position_of(longer),
        ));
        x.field(rest, "0")
    }

    /// Of a call's lifetimes, those with the same region share a position, since an impl may need them equal.
    pub(crate) fn call_lifetime(&self, position: usize) -> Expr<'a> {
        let CallLifetimes {
            given,
            given_own,
            ..
        } = &self.calling.described;
        let region = given.get(position).copied();
        if let Some(own) = given_own.iter().find(|it| Some(it.0) == region) {
            return own.1;
        }
        if region == Some(self.exprs.list(&[])) {
            return self.exprs.list(&[]);
        }
        match given.iter().position(|it| Some(*it) == region) {
            Some(first) => self.at_position("regions", first),
            None => self.at_position("regions", position),
        }
    }

    pub(crate) fn call_lifetimes(&self, positions: Range<usize>) -> Vec<Expr<'a>> {
        let mut lifetimes = Vec::new();
        for position in positions {
            lifetimes.push(self.call_lifetime(position));
        }
        lifetimes
    }

    /// A bound like `I: Iterator<Item = &'a T>` holds only at `'a`, so a call that uses it can't vary that.
    pub(crate) fn fix_bound_lifetimes(&mut self, given: &[Ty<'a>]) {
        let table = self.function.table();
        let mut pending: Vec<(Ty<'a>, bool)> = given.iter().map(|ty| (*ty, false)).collect();

        while let Some((ty, is_in_bound)) = pending.pop() {
            if let Head::Parameter(index) = table.head(ty)
                && let Some(bound) = self.function.bound_of(index)
            {
                pending.push((bound, true));
            }
            for part in &table.children(ty) {
                pending.push((*part, is_in_bound));
            }
            for lifetime in table.lifetimes(ty) {
                if is_in_bound {
                    self.fix_lifetime(*lifetime);
                }
            }
        }
    }

    /// The callee's generics, or a proof about them, with each such lifetime in place of its position.
    pub(crate) fn at_bound_lifetimes(&self, term: Expr<'a>) -> Expr<'a> {
        let mut pairs = Vec::new();
        for &(region, position) in &self.calling.described.in_bound {
            if matches!(region, Region::Slot(_)) {
                let lifetime = self.terms().lifetime(region);
                pairs.push((
                    position,
                    self.import_stated(lifetime, &self.first_variables()),
                ));
            }
        }
        if pairs.is_empty() {
            term
        } else {
            substituted(self.exprs, term, &pairs)
        }
    }

    /// If this is the position of such a lifetime, the function's own constraint that it lasts.
    pub(crate) fn own_lasting(&self, lifetime: Expr<'a>) -> Option<(Expr<'a>, Constraint<'a>)> {
        let in_bound = &self.calling.described.in_bound;
        self.lasting_constraint(in_bound.iter().find(|it| it.1 == lifetime)?.0)
    }

    /// The same for any of the function's own lifetimes.
    pub(crate) fn lasting_constraint(&self, region: Region) -> Option<(Expr<'a>, Constraint<'a>)> {
        let mut terms = self.own_scope.clone();
        let constraints = self
            .stated(all_constraints(&mut terms, self.plan.summaries()))
            .ok()?;
        for (position, constraint) in constraints.into_iter().enumerate() {
            if says_it_lasts(&constraint, region) {
                return Some((self.exprs.number(count(position)), constraint));
            }
        }
        None
    }

    fn fix_lifetime(&mut self, lifetime: Lifetime) {
        let (x, terms) = (self.exprs, self.terms());
        let Ok(region) = self.stated(terms.scope.own().region(lifetime)) else {
            return;
        };

        if let Region::Slot(slot) = region
            && self.calling.described.of_bound(region).is_none()
        {
            let position = self.own_lifetime_in_call(slot);
            let given = x.list(&[x.number(self.key_of(&terms, region))]);
            self.calling.described.in_bound.push((region, position));
            self.calling.described.given_own.push((given, position));
        }
    }

    /// The keys and the position of each lifetime that this call can't vary.
    pub(crate) fn lifetimes_of_bounds(&self) -> Vec<(Expr<'a>, Expr<'a>)> {
        self.calling.described.given_own.clone()
    }

    /// The keys that this call has at a position. A span that is cut short has those too.
    pub(crate) fn region_in_call(&self, span: Expr<'a>) -> Expr<'a> {
        let (x, lifetime) = (self.exprs, self.whole_span(span));
        if let Node::Apply(_, index) = x.node(lifetime)
            && let Node::Number(position) = x.node(index)
            && let Some(region) = self.calling.described.given.get(position as usize)
        {
            return *region;
        }
        match self
            .calling
            .described
            .given_own
            .iter()
            .find(|it| it.1 == lifetime)
        {
            Some(it) => it.0,
            None => x.list(&[]),
        }
    }

    /// Gives one of the function's early or hidden lifetimes a position.
    pub(crate) fn own_lifetime_in_call(&mut self, slot: usize) -> Expr<'a> {
        self.position_in_own(OwnLifetime::InSlot(slot))
    }

    pub(crate) fn position_in_own(&mut self, own: OwnLifetime) -> Expr<'a> {
        let described = &mut self.calling.described;
        let offset = described.own.iter().take_while(|it| **it != own).count();
        if offset == described.own.len() {
            described.own.push(own);
        }
        let position = described.given.len() + offset;
        self.at_position("regions", position)
    }

    /// For a call through one of the function's own bounds. The method has `first` lifetimes of its own.
    pub(crate) fn place_bound_lifetimes(
        &mut self,
        witness: &Type<'a>,
        first: usize,
    ) -> Result<(), Unsupported> {
        let ((mut terms, value, _), mut regions) = (self.in_own_scope(witness)?, Vec::new());
        let (_, mut at) = self.stated(terms.scope.bound_of(&value))?;
        at.values.pop();
        for argument in &at.values {
            list_regions(argument, &mut regions);
        }

        // The trait's own come first among the method's.
        for (position, region) in at.regions.iter().enumerate() {
            if let Region::Bound { .. } = *region {
                let lifetime = self.call_lifetime(position);
                self.calling.described.in_bound.push((*region, lifetime));
            }
        }
        for (position, region) in regions.iter().enumerate() {
            let lifetime = match *region {
                Region::Slot(slot) => self.own_lifetime_in_call(slot),
                Region::Bound { .. } => self.call_lifetime(sum(first, position)),
                _ => continue,
            };
            self.calling.described.in_bound.push((*region, lifetime));
        }
        Ok(())
    }

    /// The certificate's `dangling`.
    pub(crate) fn dangling_lifetimes(&self) -> Expr<'a> {
        let (x, terms, mut pairs) = (self.exprs, self.terms(), Vec::new());
        for (index, key) in &self.dangling_parameters() {
            let Some(slot) = terms.scope.slots().iter().position(|it| {
                it.sort == statements::Sort::Lifetime && it.path.first() == Some(index)
            })
            else {
                return self.no_term(Flaw::NoSlot);
            };
            let lifetime = terms.lifetime(Region::Slot(slot));
            pairs.push(x.pair(*key, self.import_stated(lifetime, &self.first_variables())));
        }
        x.list(&pairs)
    }

    /// The positions of the caller's own lifetimes, each with that lifetime.
    pub(crate) fn fixed_lifetimes(&self) -> Expr<'a> {
        let (x, terms, mut pairs) = (self.exprs, self.terms(), Vec::new());
        let mut position = count(self.calling.described.given.len());
        for own in &self.calling.described.own {
            position = plus(position, 1);
            let lifetime = match *own {
                OwnLifetime::InSlot(slot) => self.import_stated(
                    terms.lifetime(Region::Slot(slot)),
                    &self.first_variables(),
                ),
                OwnLifetime::WithKey(key) => self.lifetime_with_key(key),
                OwnLifetime::OfBounds => self.bounds_lifetime(),
                OwnLifetime::Alive(_) => continue,
            };
            pairs.push(x.pair(x.number(position), lifetime));
        }
        x.list(&pairs)
    }

    /// Those of the caller's own lifetimes that have positions, which come after the given ones.
    pub(crate) fn own_lifetime_keys(&self) -> Vec<u32> {
        let (terms, mut keys) = (self.terms(), Vec::new());
        for own in &self.calling.described.own {
            keys.push(match *own {
                OwnLifetime::InSlot(slot) => self.key_of(&terms, Region::Slot(slot)),
                OwnLifetime::WithKey(key) | OwnLifetime::Alive(key) => key,
                OwnLifetime::OfBounds => self.bounds_key(),
            });
        }
        keys
    }

    /// Ends the description. It completes the `CalleeInfo`, and the step's regions.
    pub(crate) fn with_own_lifetimes(
        &mut self,
        info: Expr<'a>,
        regions: &mut Vec<Expr<'a>>,
    ) -> Expr<'a> {
        let (x, keys, mut pairs) = (self.exprs, self.own_lifetime_keys(), Vec::new());
        let ended = std::mem::replace(&mut self.calling.described, CallLifetimes::new(&[]));
        for (own, key) in ended.own.iter().zip(keys) {
            let key = x.number(key);
            regions.push(x.list(&[key]));
            if !matches!(*own, OwnLifetime::Alive(_)) {
                pairs.push(x.pair(x.number(count(regions.len())), key));
            }
        }
        if pairs.is_empty() {
            info
        } else {
            x.call("with_fixed", &[x.list(&pairs), info])
        }
    }

    pub(crate) fn key_of(&self, terms: &Terms<'a>, region: Region) -> u32 {
        match region {
            Region::OfCall(index) => plus(index, 1),
            Region::Slot(slot) if let Some(key) = self.hidden_key(slot) => key,
            Region::Slot(slot) if let Ok(index) = self.lifetime_in_slot(terms, slot) => {
                self.parameter_key(plus(index, 1))
            }
            _ => 0,
        }
    }
}
