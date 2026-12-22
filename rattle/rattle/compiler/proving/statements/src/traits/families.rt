// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes the associated types that take types, and what a bound says of them.
//!
//! A method of such a type's bound is like a generic one, so its arguments' bounds promise nothing. No
//! constraint says that the type is `Copy` or `Sync`, or has a bound's generic method.

use crate::callable::{Constraint, add_constraints, method_arguments};
use crate::functions::summarize_unwritten;
use crate::names::{Named, list, logic, quote_bool, quote_id, quote_index, take_from};
use crate::scope::outlives::has_hidden_lifetime;
use crate::scope::{Applied, Arguments, Form, Picked, Shape, Slot, Sort, TypeFamily, Value, then};
use crate::terms::{Selection, Terms};
use crate::traits::generic_methods::{can_promise_nothing, has_plain_methods};
use crate::writing::{After, Draft, Wanted, concrete, draft, members, source, value_type};
use crate::{Error, Feature, Flaw, Marks, Summaries};
use antt::Term;
use base::checked;
use stack::Stack;
use types::{FAMILY_TYPE, FamilyRef, FunctionRef, Head, Part, TraitRef};
use walk::Preorder;

/// One thing that holds of a family at all its arguments.
#[derive(Clone, Drop)]
pub enum OfFamily<'a> {
    TakesArguments,
    /// Of the root, or of a bound's witness.
    Parts(Value<'a>),
    Method(Value<'a>, u32, FunctionRef<'a>),
    /// Its type's token, apart from its arguments.
    Lasts,
    /// That token and its arguments' tokens give the whole type's.
    LivesWithArguments,
}

impl<'a> Terms<'a> {
    // Uses

    /// The values of a type that comes from a root, or its `SourceType`.
    pub(crate) fn draft_family_type(
        &self,
        slot: &Slot,
        types: &[Value<'a>],
        is_source: bool,
    ) -> Draft<'a> {
        let function = if is_source {
            logic("at_types")
                .apply(others(types.len()))
                .apply(self.variable(slot))
        } else if self.has_sources() {
            Term::project(self.variable(slot), "Value")
        } else {
            self.variable(slot)
        };
        draft(function).apply(many(types, is_source))
    }

    /// The same on a path to its MIR form at `'static`.
    pub(crate) fn draft_erasing_family(&mut self, slot: &Slot, types: &[Value<'a>]) -> Draft<'a> {
        let (mut fixed, mut needs_path, mut has_bound) = (Vec::new(), false, false);
        for ty in types {
            fixed.push(self.scope.at_static(ty));
            needs_path |= ty.needs_erasing() && ty.has_lifetime();
            has_bound |= self.bound_outside(ty, 0) > 0;
        }
        let same = match (needs_path, has_bound) {
            (false, _) => draft(logic("refl")),
            (true, false) => Draft::Wanted(Wanted::ErasureOfStandIns(types.to_vec())),
            (true, true) => Draft::Written(Err(Error::Unsupported(Feature::FamiliesUnderBinder))),
        };

        let outer = self.surroundings();
        self.is_erasing = false;
        draft(logic("erasing_types"))
            .apply(others(types.len()))
            .apply(self.variable(slot))
            .apply(many(types, true))
            .apply(many(&fixed, true))
            .apply(same)
            .apply(Term::Innermost(self.function_types as usize))
            .then(After::Restore(outer))
    }

    pub(crate) fn draft_applied_concrete(&mut self, it: &Applied<'a>) -> Result<Draft<'a>, Error> {
        let (family, outer, own) = self.scope.arguments_of_root(&it.root)?;
        let mut passed = Arguments {
            values: own,
            regions: Vec::new(),
            levels: Vec::new(),
        };
        if it.path.len() == it.from_root {
            let table = self.scope.part(&outer, family.index())?;
            return Ok(
                draft(logic("applied"))
                    .apply(concrete(&table))
                    .apply(self.draft_generic_args(&passed)),
            );
        }

        let mut witnesses = Arguments::none();
        for witness in take_from(&mut passed.values, family.type_count()) {
            self.add_witnesses(&witness, &mut witnesses.values)?;
        }
        let slot = self.variable(&self.scope.slot_at(Sort::FamilyWitness, &it.path)?);
        Ok(
            draft(Term::project(slot, "at"))
                .apply(self.draft_generic_args(&passed))
                .apply(self.draft_generic_args(&witnesses)),
        )
    }

    pub(crate) fn draft_applied_members(&mut self, it: &Applied<'a>) -> Result<Draft<'a>, Error> {
        let (family, _, mut types) = self.scope.arguments_of_root(&it.root)?;
        types.truncate(family.type_count());
        if !self.has_sources() && !types.iter().all(|ty| self.is_picked_type(ty)) {
            return Err(Error::Unsupported(Feature::FamilyInHeader));
        }

        let slot = self.variable(&self.scope.slot_at(Sort::FamilyMembers, &it.path)?);
        // This is `members_at`, whose implicit argument would repeat the slot's type at each use.
        let mut applied = draft(Term::project(slot, "at"));
        for part in ["values_in", "decoders_in"] {
            let of_types = draft(logic(part).apply(others(types.len())));
            applied = applied.apply(of_types.apply(many(&types, true)));
        }
        Ok(applied)
    }

    /// The witness that has a type's family, and its index there. Substituting lifetimes in a type loses
    /// that, and this finds it again if the family's arguments have no bounds.
    pub fn family_without_bounds(&mut self, ty: &Value<'a>) -> Option<(Value<'a>, u32)> {
        let Form::Variable(slot) = ty.form() else {
            return None;
        };
        let (Sort::Family, [first, middle @ .., index, _]) = (slot.sort, slot.path.as_slice())
        else {
            return None;
        };

        let mut outer = self.scope.own().value(*first as usize).ok()?;
        for part in middle {
            outer = self.scope.part(&outer, *part).ok()?;
        }
        let family = self.scope.type_family(&outer, *index)?.family;
        if family.parameters().len() != family.type_count() {
            return None;
        }
        Some((outer, *index))
    }

    /// The logic's `Picked`.
    pub fn picking_root(&mut self, root: &Value<'a>) -> Result<Term, Error> {
        let ((family, _, own), mut types, mut witnesses) = (
            self.scope.arguments_of_root(root)?,
            Vec::new(),
            Arguments::none(),
        );
        for (position, value) in own.into_iter().enumerate() {
            if position < family.type_count() {
                types.push(self.source(&value)?);
            } else {
                self.add_witnesses(&value, &mut witnesses.values)?;
            }
        }
        Ok(
            logic("picking")
                .apply(logic("nil"))
                .apply(list(types))
                .apply(self.generic_args(&witnesses)?),
        )
    }

    /// A path to a part's MIR form from the one at stand-ins for its root's types, unless the two compute alike.
    pub fn from_stand_ins(
        &mut self,
        part: &Value<'a>,
        root: &Value<'a>,
    ) -> Result<Option<Term>, Error> {
        let ((_, _, own), at) = (self.scope.arguments_of_root(root)?, part.arguments());
        match part.form() {
            Form::Variable(slot)
                if !at.values.is_empty()
                    && at
                        .values
                        .iter()
                        .zip(own.iter())
                        .all(|(one, other)| one.is_same_type(other)) => Ok(Some(Term::project(
                self.variable(slot),
                "erases",
            ).apply(self.write(many(&at.values, true)?)?))),
            _ if self.has_other_family(part, &own) => Err(Error::Unsupported(
                Feature::BoundOfFamily,
            )),
            _ => Ok(None),
        }
    }

    fn has_other_family(&self, value: &Value<'a>, own: &[Value<'a>]) -> bool {
        let mut walk = Preorder::new(value);
        while let Some(value) = walk.next() {
            match value.shape() {
                _ if own.iter().any(|it| it.is_same_type(value)) => {}
                Shape::Variable(_) if !value.others().is_empty() => return true,
                Shape::Variable(_) | Shape::Assumed(_) | Shape::Built(Head::Reference(_)) => {}
                Shape::Built(_) => walk.enter(value.children().as_slice()),
            }
        }
        false
    }

    /// The logic's `IsGiven`, for a method of a witness that comes from a root.
    pub fn law_of(&self, witness: &Value<'a>, index: u32) -> Result<Term, Error> {
        let it = self
            .scope
            .applied(witness)
            .ok_or(Error::IllFormed(Flaw::MissingMember))?;
        Ok(self.variable(&self.scope.slot_at(Sort::IsGiven, &then(&it.path, index))?))
    }

    /// Adds a witness after its parts, which is the order of an assumed one's slots.
    fn add_witnesses(
        &mut self,
        witness: &Value<'a>,
        all: &mut Vec<Value<'a>>,
    ) -> Result<(), Error> {
        let mut open = Stack::new();
        open.push((witness.clone(), self.witness_parts(witness)?));

        while let Some((last, mut parts)) = open.pop() {
            let Some(index) = parts.pop() else {
                all.push(last);
                continue;
            };
            let inner = self.scope.part(&last, index)?;
            let inner_parts = self.witness_parts(&inner)?;
            open.push((last, parts));
            open.push((inner, inner_parts));
        }
        Ok(())
    }

    /// The index of each part that is a witness, with the first last.
    fn witness_parts(&mut self, witness: &Value<'a>) -> Result<Vec<u32>, Error> {
        let ((of, _), mut found) = (self.scope.bound_of(witness)?, Vec::new());
        for (index, part) in of.get().parts().iter().enumerate().rev() {
            if let Part::Witness(_) = part {
                found.push(checked::to_u32(index));
            }
        }
        Ok(found)
    }

    // Constraints

    /// What a root's own arguments have to meet.
    fn given_to(&mut self, root: &Value<'a>) -> Result<Vec<Constraint<'a>>, Error> {
        let ((family, _, own), mut given) = (self.scope.arguments_of_root(root)?, Vec::new());
        for witness in own.into_iter().skip(family.type_count()) {
            given.append(&mut self.given_by(&witness)?);
        }
        Ok(given)
    }

    /// Those that come from one of its witnesses.
    pub fn given_by(&mut self, argument: &Value<'a>) -> Result<Vec<Constraint<'a>>, Error> {
        let (mut witnesses, mut given) = (Vec::new(), Vec::new());
        self.add_witnesses(argument, &mut witnesses)?;
        for witness in witnesses {
            add_constraints(self, &witness, &mut given)?;
        }
        Ok(given)
    }

    pub fn of_family(&mut self, root: &Value<'a>) -> Result<Vec<OfFamily<'a>>, Error> {
        let (mut witnesses, mut all) = (Vec::new(), Vec::new());
        self.add_witnesses(root, &mut witnesses)?;
        witnesses.pop();

        for witness in witnesses {
            if !self.is_marker(&witness)? {
                let mut constraints = Vec::new();
                add_constraints(self, &witness, &mut constraints)?;
                all.push(OfFamily::Parts(witness.clone()));
                for constraint in constraints {
                    if let Constraint::Method(_, index, method) = constraint {
                        all.push(OfFamily::Method(witness.clone(), index, method));
                    }
                }
            }
        }
        all.extend_from_slice(&[OfFamily::TakesArguments, OfFamily::Parts(root.clone())]);
        if self.scope.arguments_of_root(root)?.0.has_type() {
            all.extend_from_slice(&[OfFamily::Lasts, OfFamily::LivesWithArguments]);
        }
        Ok(all)
    }

    /// Those that `OfFamily::Parts` is about.
    pub fn stated_parts(&mut self, witness: &Value<'a>) -> Result<Vec<u32>, Error> {
        let ((of, _), mut indexes) = (self.scope.bound_of(witness)?, Vec::new());
        for index in self.scope.is_family(witness) as u32..checked::to_u32(of.get().parts().len()) {
            let part = self.scope.part(witness, index)?;
            if !self.is_marker(&part)? {
                indexes.push(index);
            }
        }
        Ok(indexes)
    }

    /// A family's root at picked arguments, until `end_picking`.
    pub(crate) fn pick_root(
        &mut self,
        of: &TypeFamily<'a>,
    ) -> Result<(Value<'a>, Picked<'a>), Error> {
        let (_, at) = self.scope.bound_of(of.outer())?;
        let first = at.values.len();
        let picked = self.pick(of.family.item(), at)?;
        let root = self
            .scope
            .root(of, picked.arguments.values.get(first..).unwrap_or(&[]));
        Ok((self.or_end_picking(root)?, picked))
    }

    fn type_families(&mut self, outer: &Value<'a>) -> Result<Vec<TypeFamily<'a>>, Error> {
        let ((of, _), mut families) = (self.scope.bound_of(outer)?, Vec::new());
        for index in 0..checked::to_u32(of.get().parts().len()) {
            if let Some(family) = self.scope.type_family(outer, index) {
                families.push(family);
            }
        }
        Ok(families)
    }

    /// Refuses a family of the scope's trait with a bound that a constraint couldn't have.
    pub(crate) fn check_families(&mut self, summaries: &Summaries) -> Result<(), Error> {
        let outer = self
            .scope
            .own()
            .values
            .last()
            .cloned()
            .ok_or(Error::IllFormed(Flaw::MissingArgument))?;
        for family in &self.type_families(&outer)? {
            let (root, picked) = self.pick_root(family)?;
            for holds in self.of_family(&root)? {
                if let OfFamily::Method(witness, ..) = holds
                    && !has_plain_methods(summaries, self.scope.bound_of(&witness)?.0)?
                {
                    return Err(Error::Unsupported(Feature::BoundOfFamily));
                }
            }
            for witness in self.scope.assumed().into_iter().skip(picked.first_bound) {
                let (of, _) = self.scope.bound_of(&witness)?;
                if !can_promise_nothing(summaries, of)? || has_hidden_lifetime(of) {
                    return Err(Error::Unsupported(Feature::BoundOfGenericMember));
                }
            }
            self.end_picking();
        }
        Ok(())
    }

    pub(crate) fn add_family_constraints(
        &mut self,
        outer: &Value<'a>,
        constraints: &mut Vec<Constraint<'a>>,
    ) -> Result<(), Error> {
        for of in &self.type_families(outer)? {
            let (family, (root, _)) = (of.family, self.pick_root(of)?);
            let all = self.of_family(&root);
            for (position, holds) in self.or_end_picking(all)?.into_iter().enumerate() {
                constraints.push(match holds {
                    OfFamily::Method(..) | OfFamily::Lasts => Constraint::FamilyMethod(
                        outer.clone(),
                        family.index(),
                        checked::to_u32(position),
                    ),
                    _ => Constraint::FamilyFact(
                        outer.clone(),
                        family.index(),
                        checked::to_u32(position),
                    ),
                });
            }
            self.end_picking();
        }
        Ok(())
    }

    /// If the constraint is a family's token, the slot of its type.
    pub fn family_with_token(
        &mut self,
        constraint: &Constraint<'a>,
    ) -> Result<Option<usize>, Error> {
        let Constraint::FamilyMethod(outer, index, position) = constraint else {
            return Ok(None);
        };
        let family = self
            .scope
            .type_family(outer, *index)
            .ok_or(Error::IllFormed(Flaw::MissingMember))?;
        let (root, _) = self.pick_root(&family)?;

        let mut found = None;
        if let Some(OfFamily::Lasts) = self.of_family(&root)?.get(*position as usize)
            && let Shape::Variable(slot) = self.scope.part(&root, FAMILY_TYPE)?.shape()
        {
            found = Some(slot);
        }
        self.end_picking();
        Ok(found)
    }

    /// The root is an assumed witness's.
    fn of_its_type(&mut self, constraint: &str, root: &Value<'a>) -> Result<Term, Error> {
        let ty = self.scope.part(root, FAMILY_TYPE)?;
        let Form::Variable(slot) = ty.form() else {
            return Err(Error::Unsupported(Feature::BoundOfFamily));
        };
        Ok(
            logic(constraint)
                .apply(others(ty.others().len()))
                .apply(self.variable(slot)),
        )
    }

    pub(crate) fn family_constraint(
        &mut self,
        outer: &Value<'a>,
        index: u32,
        position: u32,
        depth: usize,
    ) -> Result<Term, Error> {
        let family = self
            .scope
            .type_family(outer, index)
            .ok_or(Error::IllFormed(Flaw::MissingMember))?;
        let (root, _) = self.pick_root(&family)?;

        let term = match self
            .of_family(&root)?
            .get(position as usize)
            .ok_or(Error::IllFormed(Flaw::MissingMember))?
        {
            OfFamily::TakesArguments => {
                let table = self.scope.part(outer, index)?;
                logic("takes_arguments").apply(self.concrete(&table)?)
            }
            OfFamily::Parts(witness) => {
                let parts: Vec<Constraint<'a>> = self
                    .stated_parts(&witness)?
                    .into_iter()
                    .map(|part| Constraint::Part(witness.clone(), part))
                    .collect();
                let (given, inside) = (self.given_to(&root)?, depth.saturating_add(1));
                let (given, wanted) = (
                    self.all_constraints(&given, inside)?,
                    self.all_constraints(&parts, inside)?,
                );
                logic("family_parts")
                    .apply(Term::Local(self.declarations))
                    .apply(self.over_picked(given))
                    .apply(self.over_picked(wanted))
            }
            OfFamily::Lasts => self.of_its_type("family_lasts", &root)?,
            OfFamily::LivesWithArguments => self.of_its_type("family_lives", &root)?,
            OfFamily::Method(witness, method, _) => logic("family_method")
                .apply(Term::Local(self.declarations))
                .apply(self.law_of(&witness, *method)?),
        };
        self.end_picking();
        Ok(term)
    }

    fn all_constraints(&mut self, all: &[Constraint<'a>], depth: usize) -> Result<Term, Error> {
        Ok(list(self.each_constraint(all, depth)?))
    }

    fn each_constraint(
        &mut self,
        all: &[Constraint<'a>],
        depth: usize,
    ) -> Result<Vec<Term>, Error> {
        let mut terms = Vec::new();
        for constraint in all {
            let summaries = if let Constraint::Method(witness, ..) = constraint {
                self.bare_summaries(&witness)?
            } else {
                Summaries::new()
            };
            terms.push(self.plain_constraint(&summaries, constraint, depth)?);
        }
        Ok(terms)
    }

    /// A slot's type is written with no summaries at hand. The callable of a trait's method needs no more than these.
    fn bare_summaries(&mut self, witness: &Value<'a>) -> Result<Summaries, Error> {
        let ((of, _), mut summaries) = (self.scope.bound_of(witness)?, Summaries::new());
        for method in of.methods() {
            summaries.insert(
                method.id(),
                summarize_unwritten(
                    method,
                    Marks {
                        is_unconfined: false,
                        is_total: false,
                        derives_are_total: false,
                        never_panics: false,
                    },
                ),
            );
        }
        Ok(summaries)
    }

    // Slots

    /// Follows a family's slot from these arguments, at picked ones until `end_picking`. Gives its root, and
    /// the type or the witness that it is for.
    fn follow_picked(
        &mut self,
        sort: Sort,
        path: &[u32],
        at: &Arguments<'a>,
    ) -> Result<(FamilyRef<'a>, Value<'a>, Value<'a>), Error>
        requires { 0 < length path.now }
    {
        let (first, rest) = match (sort, path) {
            (Sort::IsGiven, [first, rest @ .., _]) | (_, [first, rest @ ..]) => (*first, rest),
            _ => unreachable!(),
        };

        let (mut value, mut found) = (at.value(first as usize)?, None);
        for index in rest {
            if let Some(of) = self.scope.type_family(&value, *index) {
                value = self.pick_root(&of)?.0;
                found = Some((of.family, value.clone()));
            } else if found.is_some() {
                let part = self.scope.part(&value, *index);
                value = self.or_end_picking(part)?;
            } else {
                value = self.scope.part(&value, *index)?;
            }
        }
        let (family, root) = found.ok_or(Error::IllFormed(Flaw::MissingMember))?;
        Ok((family, root, value))
    }

    /// Of the bound that has its members in the slot at this path.
    pub fn trait_of_family_members(&mut self, path: &[u32]) -> Result<TraitRef<'a>, Error>
        requires { 0 < length path.now }
    {
        let (_, _, witness) = self.follow_picked(Sort::FamilyMembers, path, &self.scope.own())?;
        self.end_picking();
        Ok(self.scope.bound_of(&witness)?.0)
    }

    pub(crate) fn type_of_family_slot(&mut self, sort: Sort, path: &[u32]) -> Result<Term, Error>
        requires { 0 < length path.now }
    {
        let (family, root, value) = self.follow_picked(sort, path, &self.scope.own())?;
        let ty = match (sort, path) {
            (Sort::Family, _) => logic(if self.has_sources() {
                "Family"
            } else {
                "FamilyValue"
            })
            .apply(others(family.type_count())),
            (Sort::FamilyMembers, _) => {
                let members = self.cite_trait(&value, "Members")?;
                logic("FamilyMembers")
                    .apply(others(family.type_count()))
                    .apply(self.over_picked(members))
            }
            (Sort::IsGiven, [.., index])
                if let Term::Local(level) = &self.variable(&self.scope.slot_at(sort, path)?) =>
                self.type_of_law(&root, &value, *index, *level)?,
            _ => logic("FamilyWitness"),
        };
        self.end_picking();
        Ok(ty)
    }

    /// `depth` is how many variables are in scope.
    fn type_of_law(
        &mut self,
        root: &Value<'a>,
        witness: &Value<'a>,
        index: u32,
        depth: usize,
    ) -> Result<Term, Error> {
        let ((of, at), inside) = (self.scope.bound_of(witness)?, depth.saturating_add(2));
        let method = *of
            .methods()
            .get(index as usize)
            .ok_or(Error::IllFormed(Flaw::MissingMember))?;

        let (summaries, given) = (self.bare_summaries(witness)?, self.given_to(root)?);
        let arguments = self.scope.arguments_of_root(root)?.2;
        let outer = std::mem::replace(&mut self.declarations, depth);
        let mut given = self.each_constraint(&given, inside)?;
        for argument in &arguments {
            if let Form::Variable(slot) = argument.form() {
                given.push(self.type_lives(slot, None)?);
            }
        }
        let fields = Named::new()
            .with("given", list(given))
            .with("witness", self.concrete(witness)?)
            .with(
                "callable",
                self.callable(
                    &summaries,
                    method,
                    &method_arguments(method.item(), at),
                    inside,
                )?,
            );
        self.declarations = outer;

        let at_picked = Term::lambda("this-declarations", self.over_picked(fields.into_record()));
        Ok(
            logic("IsGiven")
                .apply(quote_id(of.id()))
                .apply(quote_index(index))
                .apply(at_picked),
        )
    }

    /// What to pass for another item's slot.
    pub(crate) fn draft_family_argument(
        &mut self,
        sort: Sort,
        path: &[u32],
        at: &Arguments<'a>,
        selection: Selection,
    ) -> Result<Draft<'a>, Error>
        requires { 0 < length path.now }
    {
        let (family, root, value) = self.follow_picked(sort, path, at)?;
        let (root_is_applied, applied) = (
            self.scope.applied(&root).is_some(),
            self.scope.applied(&value),
        );
        let term = match (root_is_applied, &applied, path) {
            (true, _, [.., index]) if sort == Sort::IsGiven => draft(self.law_of(&value, *index)),
            (true, Some(own), _) => {
                let found = self.scope.slot_at(sort, &own.path);
                let found = self.or_end_picking(found)?;
                let slot = self.variable(&found);
                draft(if sort == Sort::Family && self.has_sources() && !selection.has_sources() {
                    Term::project(slot, "Value")
                } else {
                    slot
                })
            }
            (_, _, [.., index]) if sort == Sort::IsGiven => draft(self.law_of_impl(
                &root, &value, *index,
            )),
            _ => self.draft_of_impl(sort, family, &value, selection),
        };
        Ok(term.then(After::EndPicking))
    }

    fn draft_of_impl(
        &self,
        sort: Sort,
        family: FamilyRef<'a>,
        value: &Value<'a>,
        selection: Selection,
    ) -> Draft<'a> {
        let count = others(family.type_count());
        if sort == Sort::FamilyWitness {
            return draft(logic("family_witness")).apply(self.draft_over_picked(concrete(value)));
        }
        if sort == Sort::FamilyMembers {
            return draft(logic("family_members"))
                .apply(count)
                .apply(self.draft_over_picked(members(value)));
        }

        let function = draft(logic("family_value"))
            .apply(count)
            .apply(self.draft_over_picked(value_type(value)));
        if !selection.has_sources() {
            return function;
        }
        draft(logic("family_of"))
            .apply(others(family.type_count()))
            .apply(function)
            .apply(self.draft_over_picked(source(value)))
            .apply(Term::lambda(
                "_",
                Term::lambda("_", Term::lambda("it", Term::Innermost(0))),
            ))
            .apply(Term::lambda("_", logic("refl")))
            .apply(quote_bool(!wraps_a_family(value)))
            .apply(Term::lambda("_", logic("refl")))
    }

    fn law_of_impl(
        &mut self,
        root: &Value<'a>,
        witness: &Value<'a>,
        index: u32,
    ) -> Result<Term, Error> {
        let given = self.given_to(root)?;
        let position = given.iter().position(
            |it| matches!(it, Constraint::Method(one, method, _) if one.is(witness) && *method == index),
        );
        let holds = if position.is_some() {
            Term::lambda("_", Term::lambda("_", logic("refl")))
        } else {
            Named::new().into_record()
        };

        Ok(
            Named::new()
                .with("is_given", quote_bool(position.is_some()))
                .with(
                    "position",
                    quote_index(checked::to_u32(position.unwrap_or(0))),
                )
                .with("holds", holds)
                .into_record(),
        )
    }
}

/// The logic's `Many`.
fn many<'a>(types: &[Value<'a>], is_source: bool) -> Result<Draft<'a>, Error> {
    let [earlier @ .., last] = types else {
        return Err(Error::IllFormed(Flaw::MissingArgument));
    };
    let mut all = source_or_values(last, is_source);
    for ty in earlier.iter().rev() {
        all = source_or_values(ty, is_source).pair(all);
    }
    Ok(all)
}

/// The `Many` of types that have only these MIR forms.
pub(crate) fn stand_ins<'a>(types: &[Value<'a>]) -> Result<Draft<'a>, Error> {
    let [earlier @ .., last] = types else {
        return Err(Error::IllFormed(Flaw::MissingArgument));
    };
    let mut all = stand_in(last);
    for ty in earlier.iter().rev() {
        all = stand_in(ty).pair(all);
    }
    Ok(all)
}

fn stand_in<'a>(ty: &Value<'a>) -> Draft<'a> {
    draft(logic("with_mir").apply(logic("unit_source"))).apply(concrete(ty))
}

fn source_or_values<'a>(ty: &Value<'a>, is_source: bool) -> Draft<'a> {
    if is_source {
        source(ty)
    } else {
        value_type(ty)
    }
}

/// The logic counts a family's types after the first.
fn others(types: usize) -> Term {
    quote_index(checked::to_u32(types.saturating_sub(1)))
}

/// The logic's `life_in` doesn't compute for such a type.
fn wraps_a_family(ty: &Value<'_>) -> bool {
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        match part.shape() {
            Shape::Variable(_) if !part.others().is_empty() => return true,
            Shape::Variable(_) | Shape::Assumed(_) => {}
            Shape::Built(_) => walk.enter(part.children().as_slice()),
        }
    }
    false
}
