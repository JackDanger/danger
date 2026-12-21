// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lifetimes inside a witness. A derivation gives none, since they follow from its trait's arguments.

use crate::builder::Builder;
use crate::callees::bounds::{Called, Need};
use crate::callees::pointer_methods::as_closure;
use crate::callees::relaxed::substituted;
use crate::certificate::tables::Relabeling;
use crate::handles::Ty;
use crate::items::Member;
use crate::terms::expr::{Expr, count, plus};
use crate::terms::forms::Form;
use crate::terms::instances::Type;
use crate::terms::recalled::Topic;
use crate::walks::Preorder;
use antt::Term;
use statements::{Constraint, Error, Region, if_stated};
use types::{Head, ItemRef, Level, Parameter};

impl<'a> Builder<'a> {
    /// Numbers its lifetimes, after the first `used` of a call's.
    pub(crate) fn at_next_positions(&self, ty: &Type<'a>, used: &mut usize) -> Type<'a> {
        let (first, mut pairs) = (*used, Vec::new());
        let general = self.numbered(ty, used);
        for position in first..*used {
            pairs.push((
                self.at_position("regions", position),
                self.call_lifetime(position),
            ));
        }
        self.with_lifetimes(&general, &pairs)
    }

    /// Those that each call picks. The others are among its generics.
    pub(crate) fn late_lifetimes(&self, called: &Called<'a>) -> Vec<Expr<'a>> {
        let mut late = Vec::new();
        for index in statements::late_lifetimes(called.function.seen.item()) {
            late.push(self.lifetime_at(&called.lifetimes, index));
        }
        late
    }

    /// A method's witness. The lifetimes of its trait's arguments go by position, after the method's own.
    pub(crate) fn general_witness(&mut self, in_table: Ty<'a>, member: Member<'a>) -> Type<'a> {
        let mut supply = self.supply(&[]);
        let written = self.own_type(in_table, &mut supply);
        let witness = self.normalized(&written);
        let Some((of, mut arguments)) = self.trait_of(&witness) else {
            return witness;
        };

        let mut used = member.lifetime_count();
        arguments.pop();
        for argument in &mut arguments {
            *argument = self.at_next_positions(argument, &mut used);
        }
        if as_closure(&witness).is_some() {
            arguments.truncate(witness.parts.len());
            return self.for_arguments(&witness, arguments);
        }
        let lifetimes = self.call_lifetimes(0..of.item().generics().lifetimes().len());
        self.fitted_at(&witness, &lifetimes, &arguments)
    }

    /// Gives each witness among an item's arguments the lifetimes that its bound has.
    pub(crate) fn fit_witnesses(
        &mut self,
        item: ItemRef<'a>,
        lifetimes: &[Expr<'a>],
        levels: &[Level],
        arguments: &mut Vec<Type<'a>>,
    ) {
        if !self.any_needs_fitting(arguments) {
            return;
        }

        let (mut terms, mut variables, own) = (self.terms(), self.first_variables(), self.itself());
        let Ok(mut at) = self.evaluate_all(&mut terms, lifetimes, levels, arguments, &mut variables)
        else {
            return;
        };
        if self
            .tried(terms.scope.fit_witnesses(item, &mut at))
            .is_none()
        {
            return;
        }

        for (argument, value) in arguments.iter_mut().zip(at.values.iter()) {
            if self.needs_fitting(argument) {
                *argument = self.translate(&mut terms, value, &own, &variables);
            }
        }
    }

    /// The values of MIR's terms that don't compute, such as its own witnesses' parts, and then their proofs from `premises`.
    pub(crate) fn own_parts(&mut self) -> (Expr<'a>, Expr<'a>) {
        self.parts_from(self.generic_argument_count(), Vec::new())
    }

    /// The same for the terms from `first` on. `parts` has some, each with its number, value and proof.
    pub(crate) fn parts_from(
        &mut self,
        first: u32,
        mut parts: Vec<(u32, Expr<'a>, Expr<'a>)>,
    ) -> (Expr<'a>, Expr<'a>) {
        let (x, table) = (self.exprs, self.function.table());
        for ty in table.all() {
            let is_new = ty.can_be_named()
                && matches!(self.term_here(ty), Some(term) if term >= first);
            if is_new
                && is_wide_number(table.head(ty))
                && let Ok(term) = self.term_of(ty)
            {
                let wide = self.plain_type(ty);
                let (premises, number) = (self.premises_of_terms(), self.constant(&wide));
                let proof = x.call("wide_term", &[premises, number, x.refl(), x.refl()]);
                parts.push((term, self.concrete(&wide), proof));
            }
            if !matches!(table.head(ty), Head::Part(_) | Head::Apply(_)) || !is_new {
                continue;
            }

            let written = self.plain_type(ty);
            let part = self.at_static(&written);
            if let Form::Part(index, whole) | Form::Apply(index, whole) = part.form() {
                let need = Need::Part(whole.clone(), *index);
                if self.root_of(&part).is_some() {
                    self.add_family_terms(ty, &part, &mut parts);
                } else if let Some(position) = self.position_of_need(&need) {
                    let rule = self.own_part_rule(position, &need);
                    let proof = match self.openings.current() {
                        Some(_) => x.call("given_part", &[self.own_givens(), position, x.refl()]),
                        None => x.call(rule, &[x.the("premises"), position, x.refl()]),
                    };
                    if let Ok(term) = self.term_of(ty) {
                        parts.push((term, self.concrete(&part), proof));
                    }
                } else if let Some(proof) = self.show_written_part(whole, *index)
                    && let Ok(term) = self.term_of(ty)
                {
                    parts.push((term, self.concrete(&part), proof));
                }
            }
        }
        parts.sort_by_key(|it| it.0);

        let (mut next, mut values, mut proofs) = (first, Vec::new(), Vec::new());
        for (term, value, proof) in &parts {
            while next <= *term {
                let stated = if next == *term {
                    quote::some(Term::Local(0))
                } else {
                    quote::none()
                };
                values.push(self.import(&stated, &[*value]));
                if next == *term {
                    proofs.push(*proof);
                }
                next = plus(next, 1);
            }
        }
        (x.list(&values), x.nested(&proofs, x.unit()))
    }

    /// MIR passes nothing for a marker's witness.
    fn generic_argument_count(&self) -> u32 {
        let (mut terms, parameters, mut found) = (
            self.terms(),
            self.function.generics().parameters(),
            0u32,
        );
        let own = terms.scope.own();
        for (index, parameter) in parameters
            .iter()
            .take(self.own_parameter_count())
            .enumerate()
        {
            let is_marker = matches!(parameter, Parameter::Witness(_))
                && matches!(self.stated(is_marker_at(&mut terms, &own, index)), Ok(true));
            if !is_marker {
                found = plus(found, 1);
            }
        }
        found
    }

    pub(crate) fn fitted(&mut self, witness: &Type<'a>, of_trait: &[Type<'a>]) -> Type<'a> {
        self.fitted_at(witness, &[], of_trait)
    }

    /// The same, with the trait's own lifetimes.
    pub(crate) fn fitted_at(
        &mut self,
        witness: &Type<'a>,
        lifetimes: &[Expr<'a>],
        of_trait: &[Type<'a>],
    ) -> Type<'a> {
        let mut question = self.question(Topic::Fitted, witness);
        question.add_arguments(lifetimes, of_trait);
        if let Some(known) = self.recalled.type_for(&question) {
            return known;
        }
        let found = self.find_fitted(witness, lifetimes, of_trait);
        self.keep_answer(&question, vec![found.clone()]);
        found
    }

    fn find_fitted(
        &mut self,
        witness: &Type<'a>,
        lifetimes: &[Expr<'a>],
        of_trait: &[Type<'a>],
    ) -> Type<'a> {
        let (own, Ok((mut terms, given, mut variables))) = (
            self.itself(),
            self.in_own_scope(witness),
        ) else {
            return witness.clone();
        };
        let Ok(at) = self.evaluate_all(&mut terms, lifetimes, &[], of_trait, &mut variables) else {
            return witness.clone();
        };

        match self.tried(terms.scope.fitted(&given, &at)) {
            Some(value) if self.needs_fitting(witness) => self.translate(
                &mut terms, &value, &own, &variables,
            ),
            _ => witness.clone(),
        }
    }

    pub(crate) fn is_same_need(&self, need: &Need<'a>, another: &Need<'a>) -> bool {
        match (need, another) {
            (Need::FamilyFact(one, i, m), Need::FamilyFact(other, j, n))
            | (Need::FamilyMethod(one, i, m), Need::FamilyMethod(other, j, n)) => {
                i == j && m == n && self.is_same_type(one, other)
            }
            (Need::HiddenLasts(one), Need::HiddenLasts(other)) => one == other,
            (Need::TypeLives(one), Need::TypeLives(other)) => self.is_same_type(one, other),
            (Need::FindsAlive(one), Need::FindsAlive(other)) => one == other,
            (Need::Fits(one, i), Need::Fits(other, j)) => i == j && self.is_same_type(one, other),
            (Need::IsCopy(one), Need::IsCopy(other))
            | (Need::IsUnpin(one), Need::IsUnpin(other))
            | (Need::IsFnPtr(one), Need::IsFnPtr(other))
            | (Need::IsPlain(one), Need::IsPlain(other))
            | (Need::SelfOutlives(one, _), Need::SelfOutlives(other, _))
            | (Need::CanCall(one), Need::CanCall(other)) => self.is_same_type(one, other),
            (Need::CanCallPointer(one), Need::CanCallPointer(other)) => {
                self.share_a_contract(one, other)
            }
            (Need::IsMarked(i, one), Need::IsMarked(j, other)) => {
                i == j && self.is_same_type(one, other)
            }
            (Need::Constant(one, i), Need::Constant(other, j)) => {
                i.index == j.index && self.is_same_type(one, other)
            }
            (Need::Part(one, i), Need::Part(other, j)) => i == j && self.is_same_type(one, other),
            (Need::Method(one, i), Need::Method(other, j))
            | (Need::GenericMethod(one, i), Need::GenericMethod(other, j)) => {
                i.index == j.index && self.is_same_type(one, other)
            }
            _ => false,
        }
    }

    /// A marker's bound holds only at the lifetimes that it is written with, unless it is for all of them. A
    /// proof about a type or a call is for any lifetimes, but for those that the call can't vary.
    pub(crate) fn holds_at(&mut self, need: &Need<'a>, own: &Constraint<'a>) -> bool {
        let (
            Need::IsCopy(wanted) | Need::IsMarked(_, wanted) | Need::IsUnpin(wanted),
            Constraint::IsCopy(written, _)
            | Constraint::IsMarked(_, written, _)
            | Constraint::IsUnpin(written, _),
        ) = (need, own) else {
            return true;
        };
        let given = self.lifetimes_in(wanted);
        if given.is_empty() || self.own_scope.lifetimes_taken(own) > 0 {
            return true;
        }

        let (mut terms, stated) = (self.own_scope.clone(), self.as_stated());
        let written = self.at_arguments(&mut terms, written, &stated);
        given == self.lifetimes_in(&written) || !self.is_named_with_lifetimes(&written)
    }

    /// The position of the function's own bound that says the same, but for lifetimes.
    pub(crate) fn bound_elsewhere(&mut self, need: &Need<'a>) -> Option<Expr<'a>> {
        let (None, Some(all)) = (self.position_of_need(need), &self.calling.own_needs) else {
            return None;
        };
        for (position, (own, _)) in all.iter().enumerate() {
            if self.is_same_need(need, own) {
                return Some(self.exprs.number(count(position)));
            }
        }
        None
    }

    /// `itself`, with the early lifetimes that its contract has.
    fn as_stated(&self) -> Called<'a> {
        let (terms, variables, mut pairs) = (self.terms(), self.first_variables(), Vec::new());
        for (declared, region) in terms.scope.own().regions.iter().enumerate() {
            if matches!(region, Region::Slot(_) | Region::Static) {
                pairs.push((
                    self.at_position("regions", declared),
                    self.own_region(&terms, *region, &variables),
                ));
            }
        }

        let mut own = self.itself();
        for lifetime in &mut own.lifetimes {
            *lifetime = substituted(self.exprs, *lifetime, &pairs);
        }
        own
    }

    fn is_named_with_lifetimes(&self, ty: &Type<'a>) -> bool {
        self.type_name(&self.numbered(ty, &mut 0))
            != self.type_name(&self.relabeled(ty, Relabeling::Static))
    }

    /// Apart from lifetimes, and from the levels of witnesses, which follow from their types'.
    pub(crate) fn is_same_type(&self, one: &Type<'a>, other: &Type<'a>) -> bool {
        let (mut parts, mut other_parts) = (Preorder::of(one), Preorder::of(other));
        while let Some(part) = parts.next()
            && let Some(other_part) = other_parts.next()
        {
            if part.head != other_part.head
                || part.parts.len() != other_part.parts.len()
                || !matches!(part.head, Head::Impl(_) | Head::BuiltIn(_))
                    && part.levels != other_part.levels
            {
                return false;
            }
            if !Type::ptr_eq(part, other_part) {
                parts.enter(&part.parts);
                other_parts.enter(&other_part.parts);
            }
        }
        true
    }

    fn any_needs_fitting(&self, arguments: &[Type<'a>]) -> bool {
        for argument in arguments {
            if self.needs_fitting(argument) {
                return true;
            }
        }
        false
    }

    fn needs_fitting(&self, witness: &Type<'a>) -> bool {
        matches!(witness.head, Head::Impl(_))
            || witness.levels.contains(&None)
            || !self.lifetimes_given(witness).is_empty()
            || self.root_of(witness).is_some()
    }
}

fn is_marker_at<'a>(
    terms: &mut statements::Terms<'a>,
    own: &statements::Arguments<'a>,
    index: usize,
) -> Result<bool, Error> {
    let witness = own.value(index)?;
    terms.is_marker(&witness)
}

/// The index of a parameter, and then of each part on the way from it.
pub(crate) fn path_to<'a>(
    terms: &mut statements::Terms<'a>,
    value: &statements::Value<'a>,
) -> Result<Option<(u32, Vec<u32>)>, Error> {
    let own = terms.scope.own();
    if let Some(index) = own.values.iter().position(|it| it.is(&value)) {
        return Ok(Some((count(index), Vec::new())));
    }

    for slot in &terms.scope.slots().to_vec() {
        if matches!(
            slot.sort,
            statements::Sort::Type | statements::Sort::ByLifetimes | statements::Sort::Witness
        ) && matches!(&if_stated(terms.scope.follow(&slot.path, &own))?, Some(it) if it.is(&value))
        {
            return Ok(split_path(&slot.path));
        }
    }
    Ok(
        terms
            .scope
            .path_of_marker(value)
            .and_then(|path| split_path(&path)),
    )
}

fn split_path(path: &[u32]) -> Option<(u32, Vec<u32>)> {
    let (first, rest) = path.split_first()?;
    Some((*first, rest.to_vec()))
}

/// A smaller number's term computes on any target.
pub(crate) fn is_wide_number(head: Head) -> bool {
    matches!(head, Head::Number(value) if u32::try_from(value).is_err())
}
