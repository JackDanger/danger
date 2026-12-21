// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a call needs of its callee's bounds, and whether their methods end or panic.

mod allowances;
pub(crate) mod defaults;
mod erasing;
mod evidence;
pub(crate) mod implied;
pub(crate) mod kept;
mod lasting;
mod lemmas;
mod open_types;
mod outliving;
mod own;
pub(crate) mod parts;
pub(crate) mod passing_on;
pub(crate) mod provisos;
pub(crate) mod reused;
mod rules;
pub(crate) mod sharing;
pub(crate) mod tokens;
mod traits;
mod translating;
pub(crate) mod unconditional;
pub(crate) mod unpromised;

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::generic::owner_of_generic;
use crate::callees::recursion::Reached;
use crate::callees::relaxed::Span;
use crate::callees::showing::{Goal, Next, Showing, Then};
use crate::items::{Callable, Member, members_of};
use crate::terms::expr::{Expr, Node, count, plus};
use crate::terms::forms::lang_of;
use crate::terms::instances::{Instance, Type};
use crate::terms::refusals::Flaw;
use goals::{Offer, Reach, Use};
use statements::{Constraint, Form, Region, Sort, Terms, Value, all_constraints};
use types::{Head, LangItem};

/// A function at its generic arguments.
#[derive(Clone)]
pub(crate) struct Called<'a> {
    pub(crate) function: Callable<'a>,
    pub(crate) lifetimes: Vec<Expr<'a>>,
    pub(crate) arguments: Vec<Type<'a>>,
    /// For a trait's method, the caller's own witness and the method's index.
    pub(crate) bound: Option<(Type<'a>, u32)>,
}

/// It isn't derived, so that a proof sees one call and not each field's drop.
impl<'a> Drop for Called<'a> {
    fn drop(&mut self);
}

/// A `Constraint`, at some arguments.
#[derive(Clone, Drop)]
pub(crate) enum Need<'a> {
    /// The second outlives the first.
    OutlivedBy(Expr<'a>, Expr<'a>),
    Lasts(Expr<'a>),
    /// The hidden lifetime in one of the function's own slots.
    HiddenLasts(usize),
    /// A witness's, which has several parts.
    MeetLasts(Type<'a>),
    /// A witness, and the type that outlives its hidden lifetime.
    SelfOutlives(Type<'a>, Type<'a>),
    TypeLives(Type<'a>),
    /// The methods of a `dyn`.
    CanCall(Type<'a>),
    CanCallPointer(Type<'a>),
    /// A const argument is below this limit, or with none fits a `usize`.
    Fits(Type<'a>, Option<u64>),
    IsCopy(Type<'a>),
    IsUnpin(Type<'a>),
    IsFnPtr(Type<'a>),
    /// `Sync` if it is set, and otherwise `Send`.
    IsMarked(bool, Type<'a>),
    IsPlain(Type<'a>),
    Part(Type<'a>, u32),
    /// The same at other lifetimes, with the rule that moves it to those.
    ErasedPart(Expr<'a>, Type<'a>, u32),
    Constant(Type<'a>, types::ConstantRef<'a>),
    Method(Type<'a>, Member<'a>),
    GenericMethod(Type<'a>, Member<'a>),
    FamilyFact(Type<'a>, u32, u32),
    FamilyMethod(Type<'a>, u32, u32),
    FindsAlive(types::FullName),
}

/// The function's own constraints, in order.
pub(crate) type OwnNeeds<'a> = Vec<(Need<'a>, Constraint<'a>)>;

impl<'a> Builder<'a> {
    // Witnesses

    pub(crate) fn itself(&self) -> Called<'a> {
        let mut arguments = Vec::new();
        for index in 0..plus(
            count(self.function.generics().parameters().len()),
            self.picked_count(),
        ) {
            arguments.push(Instance::parameter(index, &[]));
        }
        let mut lifetimes = self.by_position("regions", self.function.generics().lifetimes().len());
        self.add_picked_lifetimes(&mut lifetimes);
        Called {
            function: self.own,
            lifetimes,
            arguments,
            bound: None,
        }
    }

    /// In the order of its contract.
    pub(crate) fn needs_of(&mut self, called: &Called<'a>) -> Result<Vec<Need<'a>>, Unsupported> {
        let ((mut terms, all), mut needs) = (
            self.constrained_scope_of(called.function)?,
            Vec::new(),
        );
        for constraint in all.iter() {
            needs.push(self.need_of(&mut terms, constraint, called)?);
        }
        Ok(needs)
    }

    pub(crate) fn need_of(
        &mut self,
        terms: &mut Terms<'a>,
        constraint: &Constraint<'a>,
        called: &Called<'a>,
    ) -> Result<Need<'a>, Unsupported> {
        if terms.lifetimes_taken(constraint) == 0 {
            return self.need_at(terms, constraint, called);
        }
        let opened = self.at_next_lifetimes(called)?;
        self.need_at(terms, constraint, &opened)
    }

    fn need_at(
        &mut self,
        terms: &mut Terms<'a>,
        constraint: &Constraint<'a>,
        called: &Called<'a>,
    ) -> Result<Need<'a>, Unsupported> {
        Ok(match constraint {
            Constraint::LastsTheCall(slot) if slot.sort == Sort::HiddenLifetime => {
                let witness = self.hidden_owner(terms, &slot.path, called)?;
                match self.narrowed_life(terms, slot.index, called) {
                    Some(life) => Need::Lasts(life),
                    None => self.hidden_need(&witness)?,
                }
            }
            Constraint::LastsTheCall(slot) => Need::Lasts(self.translate_region(
                terms,
                terms.lasting_region(slot),
                called,
                &[],
            )),
            Constraint::TypeLives(it, _) => Need::TypeLives(self.at_path(
                terms,
                &it.slot.path,
                called,
            )?),
            Constraint::SelfOutlives(bound) => {
                let witness = self.at_arguments(terms, bound, called);
                let subject = self.part_of_witness(&witness, 0);
                Need::SelfOutlives(witness, self.normalized(&subject))
            }
            Constraint::CanCall(_, index) => Need::CanCall(self.at_path(terms, &[*index], called)?),
            Constraint::Fits(_, index, limit) => {
                Need::Fits(self.argument_at(&called.arguments, *index), *limit)
            }
            Constraint::CanCallPointer(slot) => {
                let (scope, own) = (terms.scope.clone(), terms.scope.own());
                let pointer = self.stated(terms.pointer_at(&scope, &slot.path, &own))?;
                Need::CanCallPointer(self.at_arguments(terms, &pointer, called))
            }
            Constraint::OutlivedBy(shorter, longer) => Need::OutlivedBy(
                self.life_at(terms, *shorter, called)?,
                self.life_at(terms, *longer, called)?,
            ),
            Constraint::MeetOutlivedBy(shorter, longer) => Need::OutlivedBy(
                self.span_at(terms, shorter, Some(called))?,
                self.life_at(terms, *longer, called)?,
            ),
            Constraint::FindsAlive(local) => Need::FindsAlive(local.clone()),
            Constraint::IsCopy(ty, _) => Need::IsCopy(self.at_arguments(terms, ty, called)),
            Constraint::IsUnpin(ty, _) => Need::IsUnpin(self.at_arguments(terms, ty, called)),
            Constraint::IsFnPtr(ty, _) => Need::IsFnPtr(self.at_arguments(terms, ty, called)),
            Constraint::IsMarked(is_sync, ty, _) => Need::IsMarked(
                *is_sync,
                self.at_arguments(terms, ty, called),
            ),
            Constraint::IsPlain(ty, _) => Need::IsPlain(self.at_arguments(terms, ty, called)),
            Constraint::Part(witness, index)
                if terms.lifetimes_taken(constraint) > 0 && !terms.scope.is_family(witness) =>
                Need::Part(self.witness_at(terms, witness, called), *index),
            Constraint::Part(witness, index) => self.part_need(terms, (witness, *index), called),
            Constraint::Constant(witness, it) if terms.lifetimes_taken(constraint) > 0 =>
                Need::Constant(self.witness_at(terms, witness, called), *it),
            Constraint::Constant(witness, it) => Need::Constant(
                self.at_arguments(terms, witness, called),
                *it,
            ),
            Constraint::FamilyFact(witness, index, position) => Need::FamilyFact(
                self.witness_at(terms, witness, called),
                *index,
                *position,
            ),
            Constraint::FamilyMethod(witness, index, position) => Need::FamilyMethod(
                self.witness_at(terms, witness, called),
                *index,
                *position,
            ),
            Constraint::GenericMethod(witness, index, method) => Need::GenericMethod(
                self.witness_at(terms, witness, called),
                self.as_bounded(terms, witness, Member::new(*index, *method), called)?,
            ),
            Constraint::Method(witness, index, method) if terms.lifetimes_taken(constraint) > 0 =>
                Need::Method(
                    self.witness_at(terms, witness, called),
                    self.as_bounded(terms, witness, Member::new(*index, *method), called)?,
                ),
            Constraint::Method(witness, index, method) => Need::Method(
                self.witness_for(terms, witness, called)?,
                self.as_bounded(terms, witness, Member::new(*index, *method), called)?,
            ),
        })
    }

    /// The type or the witness that a slot with this path belongs to.
    pub(crate) fn at_path(
        &mut self,
        terms: &mut Terms<'a>,
        path: &[u32],
        called: &Called<'a>,
    ) -> Result<Type<'a>, Unsupported>
        requires { 0 < length path.now }
    {
        let own = terms.scope.own();
        let value = self.stated(terms.scope.follow(path, &own))?;
        Ok(self.at_arguments(terms, &value, called))
    }

    /// Those that its default guarantees mention.
    pub(crate) fn witnesses_of(&mut self, called: &Called<'a>) -> Option<Vec<Type<'a>>> {
        let (mut terms, mut witnesses) = (self.scope_of(called.function).ok()?, Vec::new());
        let mut assumed = terms.callable_bounds();
        if called.lacks_own_arguments() {
            let owner = match called.function.declared.owner() {
                types::OwnerRef::Impl(it) => it.item(),
                types::OwnerRef::Trait(it, _) => it.item(),
                _ => return None,
            };
            assumed.truncate(self.tried(statements::Scope::new(owner))?.assumed().len());
        }
        for witness in &assumed {
            if !self.stated(terms.is_marker(witness)).ok()? {
                witnesses.push(self.at_arguments(&mut terms, witness, called));
            }
        }
        Some(witnesses)
    }

    // Constraints

    /// Among the function's own.
    pub(crate) fn position_of_need(&mut self, need: &Need<'a>) -> Option<Expr<'a>> {
        Some(self.own_constraint(need)?.0)
    }

    /// The one that says the same, with its position.
    pub(crate) fn own_constraint(&mut self, need: &Need<'a>) -> Option<(Expr<'a>, Constraint<'a>)> {
        if let Need::Lasts(lifetime) = need {
            return self.own_lasting(*lifetime);
        }

        let all = match self.calling.own_needs.take() {
            Some(all) => all,
            None => self.find_own_needs()?,
        };

        let mut found = None;
        for (position, (other, constraint)) in all.iter().enumerate() {
            if self.is_same_need(need, other) && self.holds_at(need, constraint) {
                found = Some((self.exprs.number(count(position)), constraint.clone()));
                break;
            }
        }
        self.calling.own_needs = Some(all);
        if self.calling.own_taken.is_none() {
            self.calling.own_taken = self.lifetimes_taken(self.own).ok();
        }
        match found {
            Some(it) => Some(it),
            // Its own needs have what a caller would pick for such a lifetime, which may be shorter.
            None
                if let Need::HiddenLasts(slot) = need
                    && let Some(own) = self.lasting_constraint(Region::Slot(*slot)) => Some(own),
            None => self.opened_constraint(need),
        }
    }

    fn find_own_needs(&mut self) -> Option<OwnNeeds<'a>> {
        // A picked argument's constraints would shift the positions.
        let (own, mut terms, mut all) = (self.itself(), self.own_scope.clone(), Vec::new());
        for constraint in self
            .stated(all_constraints(&mut terms, self.plan.summaries()))
            .ok()?
        {
            all.push((
                self.need_of(&mut terms, &constraint, &own).ok()?,
                constraint,
            ));
        }
        Some(all)
    }

    /// It goes under `lasts`, which says that each of the call's lifetimes is alive.
    pub(crate) fn show_needs(&mut self, called: &Called<'a>) -> Result<Expr<'a>, Unsupported> {
        self.show_goal(Goal::All(called.clone(), None))
    }

    pub(crate) fn show_need(&mut self, need: &Need<'a>) -> Showing<'a> {
        let x = self.exprs;
        if let Need::CanCallPointer(_) = need
            && let Some(position) = self.position_of_need(need)
        {
            return Ok(Next::Shown(x.call(
                "can_call_given",
                &[self.own_givens(), position, x.refl(), x.refl()],
            )));
        }

        let is_marker = matches!(
            need,
            Need::IsCopy(_) | Need::IsMarked(..) | Need::IsUnpin(_)
        );
        if let Some((position, constraint)) = self.own_constraint(need)
            && !matches!(
                need,
                Need::Fits(..) | Need::FindsAlive(_) | Need::TypeLives(_)
            )
            && !(is_marker && self.holds_a_lock())
        {
            if self.own_instance(position, need).is_some() {
                let shown = self.show_own_at(position, &constraint, need, Span::TheCall)?;
                return Ok(Next::Shown(shown));
            }
            if !matches!(need, Need::Lasts(_) | Need::HiddenLasts(_)) {
                self.rule_out_debts();
            }
            if matches!(
                need,
                Need::Part(..) | Need::Constant(..) | Need::IsCopy(_) | Need::IsMarked(..)
            ) && !self.reused.own_facts.contains(&position)
            {
                self.reused.own_facts.push(position);
            }
            return Ok(Next::Shown(x.call("own_constraint", &[position, x.refl()])));
        }

        Ok(Next::Shown(match need {
            Need::Lasts(meet) if x.split(*meet, "meet_of").is_some() => self.show_parts_last(
                self.parts_in(*meet),
                Span::TheCall,
            )?,
            Need::Lasts(lifetime) if self.as_own_lifetime(*lifetime).is_some() => self.show_lasts(
                *lifetime,
                Span::TheCall,
            )?,
            Need::Lasts(lifetime) => {
                self.check_not_dangling(self.region_in_call(*lifetime))?;
                self.lasts_the_call(*lifetime)
            }
            Need::OutlivedBy(shorter, longer) => x.call(
                "is_outlived",
                &[self.show_outlived(*shorter, *longer)?],
            ),
            Need::MeetLasts(witness) => self.show_meet_lasts(witness, Span::TheCall)?,
            Need::TypeLives(ty) => return self.show_lives(ty, Span::TheCall),
            Need::SelfOutlives(witness, ty) => x.call(
                "is_outlived",
                &[self.show_self_outlives(witness, ty)?],
            ),
            Need::FindsAlive(local) => x.call("shows_alive", &[self.finds_alive(local)?]),
            // A generic member needs the height, which this rule computes.
            Need::Fits(number, None) if !self.calling.picking.is_empty() => x.call(
                "has_that_fact",
                &[self.is_usize(number)?],
            ),
            Need::Fits(number, None) => x.call("a_usize_constant", &[self.is_usize(number)?]),
            Need::Fits(argument, Some(limit)) => {
                let (number, proof) = (self.constant(argument), self.is_below(argument, *limit));
                x.call("a_narrow_constant", &[self.as_power(*limit), number, proof])
            }
            Need::IsCopy(ty) => x.call("a_copy_type", &[self.is_copy(ty)?]),
            Need::IsUnpin(ty) => x.call("an_unpin_type", &[self.never_pinned(ty)?]),
            Need::IsFnPtr(ty) => x.call(
                "a_fn_ptr_type",
                &[self.type_name(ty), self.is_fn_ptr(ty)?],
            ),
            Need::IsMarked(is_sync, ty) => x.call(
                "a_marked_type",
                &[self.is_marked(*is_sync, ty)?],
            ),
            Need::IsPlain(ty) => x.call("a_plain_type", &[self.type_name(ty), self.is_plain(ty)?]),
            Need::CanCall(ty) => {
                let lasts = Goal::Need(Need::Lasts(self.outer_lifetime(ty)?));
                return Ok(Next::After(vec![lasts], Then::Apply(x.library("can_call_anywhere"))));
            }
            Need::CanCallPointer(ty) if self.is_own_total_pointer(ty) => x.library(
                "can_call_own_pointer",
            ),
            Need::CanCallPointer(_) => x.call("can_call_anywhere", &[x.library("lasts_forever")]),
            Need::HiddenLasts(_) => {
                return self.unsupported("an impl that lends through one of the function's bounds");
            }
            Need::FamilyFact(witness, index, position)
            | Need::FamilyMethod(witness, index, position) => {
                return self.show_family(witness, *index, *position, Span::TheCall);
            }
            Need::Part(witness, index) => self.show_erased_part(witness, *index)?,
            Need::ErasedPart(rule, witness, index) => {
                let part = Goal::Need(Need::Part(witness.clone(), *index));
                return Ok(Next::After(vec![part], Then::Apply(*rule)));
            }
            Need::Constant(witness, it) => return self.show_constant(witness, *it),
            Need::Method(witness, member) => {
                return self.show_method(witness, *member, Span::TheCall);
            }
            Need::GenericMethod(witness, member) => {
                return self.show_generic_method(witness, *member, Span::TheCall, None);
            }
        }))
    }

    /// For one of the call's lifetimes, or `'static`.
    pub(crate) fn lasts_the_call(&self, lifetime: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        match x.node(lifetime) {
            Node::Apply(_, position) => x.call(
                "outlives_the_call",
                &[x.apply(x.the("lasts"), &[position])],
            ),
            _ => x.library("lasts_forever"),
        }
    }

    fn is_plain(&self, ty: &Type<'a>) -> Result<Expr<'a>, Unsupported> {
        let is_plain = match ty.head {
            Head::Scalar(scalar) => scalar != types::Scalar::Char,
            Head::Named(_) if lang_of(ty.named) == Some(LangItem::RefStr) => {
                ty.lifetimes == [self.exprs.list(&[])]
            }
            Head::Named(_) => statements::has_plain_name(self.data(ty)?),
            _ => false,
        };
        if is_plain {
            Ok(self.exprs.refl())
        } else {
            self.unsupported("`Any` for a type that its `TypeId` doesn't determine in the logic")
        }
    }

    fn is_fn_ptr(&self, ty: &Type<'a>) -> Result<Expr<'a>, Unsupported> {
        if matches!(ty.head, Head::Function { .. }) {
            Ok(self.exprs.refl())
        } else {
            self.unsupported("`FnPtr` by a bound that the contract doesn't assume")
        }
    }

    /// That a const argument is below the limit of its type.
    pub(crate) fn is_below(&mut self, argument: &Type<'a>, limit: u64) -> Expr<'a> {
        let (x, number, power) = (self.exprs, self.constant(argument), self.as_power(limit));
        match self.position_of_need(&Need::Fits(argument.clone(), Some(limit))) {
            Some(position) => x.call(
                "assumed_below",
                &[self.own_givens(), power, number, position, x.refl()],
            ),
            None => x.call("literal_below", &[number, power, x.refl()]),
        }
    }

    /// Such as `2 ^ 8`, which is how goals show a type's limit.
    pub(crate) fn as_power(&self, limit: u64) -> Expr<'a> {
        let x = self.exprs;
        x.call(
            "natural_power",
            &[x.number(2), x.number(limit.trailing_zeros())],
        )
    }

    /// That a const argument fits a `usize`.
    pub(crate) fn is_usize(&mut self, argument: &Type<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, number) = (self.exprs, self.constant(argument));
        if let Some(position) = self.position_of_need(&Need::Fits(argument.clone(), None)) {
            return Ok(x.call(
                "assumed_usize",
                &[self.own_givens(), number, position, x.refl()],
            ));
        }

        match argument.head {
            Head::Parameter(index)
                if let Some(limit) = self.function.generics().const_limit(index as usize) => {
                let is_below = self.is_below(argument, limit);
                Ok(x.call(
                    "narrow_count",
                    &[self.as_power(limit), number, x.refl(), is_below],
                ))
            }
            Head::Number(value) if u32::try_from(value).is_ok() => Ok(x.call(
                "small_count",
                &[number, x.refl()],
            )),
            Head::Number(_) if self.planned.has_wide_pointers() => Ok(x.call(
                "wide_count",
                &[self.own_givens(), number, x.refl(), x.refl()],
            )),
            _ => self.unsupported("a length or a const argument of more than 32 bits"),
        }
    }

    pub(crate) fn reach_of(&self, callee: Callable<'a>) -> Result<Reached<'a>, Unsupported> {
        let wanted = if self.calls_with_io(callee) {
            Offer::Io
        } else if callee.summary().is_locking && !callee.summary().is_plain {
            Offer::Locking
        } else {
            Offer::Plain
        };
        for it in self.planned.uses() {
            if let Use::Calls(id, offer, reach, _) = *it
                && id == callee.id()
                && offer == wanted
            {
                return Ok(match (reach, self.plan.in_cycle_of(self.planned, id)) {
                    (Reach::Partial, _)
                        if self.is_total()
                            && callee.calls_default()
                            && callee.summary().may_be_total => {
                        return self.unsupported(
                            "a total function and an inherited default that need each other; write that method in its impl",
                        );
                    }
                    (Reach::Partial, _) => Reached::Partial,
                    (_, Some(planned)) => Reached::Cycle(planned),
                    (_, None) => Reached::Lower,
                });
            }
        }
        if statements::is_among(&self.own_scope.unassumed, callee.declared) {
            return self.unsupported(
                "a total or limited default body that needs itself or a later default",
            );
        }
        self.check_not_idle(callee)?;
        self.unsupported("a call of a function that has no plain contract")
    }

    pub(crate) fn may_roam(&self, callee: Callable<'a>) -> Expr<'a> {
        let (x, contract) = (self.exprs, self.offered_contract(callee));
        let is_confined = x.field(contract, "is_confined");
        let proof = x.call("callee_roams", &[x.the("entry"), is_confined, x.refl()]);
        self.found_once(("RattleStatements.Goal", "MayRoam"), &[contract], proof)
    }

    /// That the callee's offer is among the uses, with the number of its instance.
    pub(crate) fn is_offered(&self, callee: Callable<'a>) -> Expr<'a> {
        match self
            .plan
            .number_of(self.planned, callee.id(), callee.levels)
        {
            Some(number) => {
                let x = self.exprs;
                let mut instance = x.add(Node::Number(number));
                if callee.shared_default().is_some() {
                    let method = x.add(Node::Number(callee.id().to_bits()));
                    instance = x.call("inherited_instance", &[method, instance]);
                }
                x.pair(instance, x.refl())
            }
            None => self.no_term(Flaw::NoInstance),
        }
    }

    /// The same as a finding, for a call of its first contract from outside its cycle.
    pub(crate) fn is_called(
        &self,
        callee: Callable<'a>,
        contract: Expr<'a>,
        is_lower: bool,
    ) -> Expr<'a> {
        let proof = self.is_offered(callee);
        if !self.has_one_entry() {
            return proof;
        }
        let how = if is_lower {
            "calls_function"
        } else {
            "calls_partially"
        };
        let used = self.logic("RattleStatements.Use", how, &[contract]);
        let about = [self.own_givens(), used];
        self.found_once(("RattleTyping.Givens", "Calls"), &about, proof)
    }

    // The default guarantees, which say that a function keeps what its bounds' methods keep

    pub(crate) fn is_total_by_default(&self, callee: Callable<'a>) -> bool {
        callee.summary().is_marked_total && !callee.summary().has_guarantees
            || self.own.calls_default() && callee.summary().says_only_when_it_panics()
            || callee.is_empty_drop()
    }

    fn panics_only_by_bounds(&self, callee: Callable<'a>) -> bool {
        callee.summary().never_panics && !callee.summary().has_guarantees
            || callee.summary().says_only_when_it_ends()
            || callee.is_empty_drop()
    }

    fn position_of_witness(&mut self, witness: &Type<'a>) -> Option<usize> {
        let has_default = self.panics_only_by_bounds(self.own)
            || self.is_total_by_default(self.own)
            || self.keeps_marks_too();
        if !has_default && !self.calling.is_at_named_bounds {
            return None;
        }

        let all = match self.calling.own_witnesses.take() {
            Some(all) => all,
            None => {
                let own = self.itself();
                self.witnesses_of(&own)?
            }
        };
        let mut found = None;
        for (position, other) in all.iter().enumerate() {
            if self.is_same_type(witness, other) {
                found = Some(position);
                break;
            }
        }
        self.calling.own_witnesses = Some(all);
        found
    }

    /// Those that aren't generic.
    pub(crate) fn methods_of(&mut self, witness: &Type<'a>) -> Option<Vec<Called<'a>>> {
        let (mut methods, left_out) = (Vec::new(), self.unassumed_of(witness));
        for member in members_of(self.trait_of(witness)?.0) {
            if owner_of_generic(member.declared).is_none()
                && !member.declared.is_supplied()
                && !statements::is_among(&left_out, member.declared)
            {
                methods.push(self.method_of(witness, member)?);
            }
        }
        Some(methods)
    }

    /// What a total default body lacks of its own bound, in that body or in a method that inherits it.
    pub(crate) fn unassumed_of(&self, witness: &Type<'a>) -> Vec<types::FunctionRef<'a>> {
        let own = self.own.declared;
        let count = match self.own_scope.unassumed.first() {
            Some(default) => default.item().generics().inherited() as usize,
            None => 0,
        };
        match (witness.head, &own.owner()) {
            (Head::Parameter(index), _) if (index as usize).saturating_add(1) == count => self
                .own_scope
                .unassumed
                .clone(),
            (Head::Impl(id), types::OwnerRef::Impl(owner)) if owner.id() == id =>
                statements::unassumed_by_inherited(self.plan.summaries(), own),
            _ => Vec::new(),
        }
    }

    /// Among those.
    fn position_of_method(&mut self, witness: &Type<'a>, method: Callable<'a>) -> Option<usize> {
        self.counted_methods(witness)?
            .iter()
            .position(|it| it.function.id() == method.id())
    }

    pub(crate) fn arity(&self, function: Callable<'a>) -> usize {
        function.seen.signature().parameters().len()
    }

    /// A future's method keeps only what its function promised.
    pub(crate) fn is_hidden_method(&self, callee: Callable<'a>) -> bool {
        self.plan.opaque_type_of(callee.id()).is_some()
    }
}

/// A family's type at other lifetimes has its own arguments, and the root of what it is a copy of.
fn first_applied<'a>(value: &Value<'a>) -> Value<'a> {
    match value.form() {
        Form::Variable(_) => value.general(),
        _ => value.clone(),
    }
}
