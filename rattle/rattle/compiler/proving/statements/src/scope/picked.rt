// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The arguments that a caller picks for a trait's generic member. They are more slots, which stand for the
//! fields of one variable, the logic's `Picked`. A second variable has their bounds' ghost members.

use super::{Arguments, Region, Scope, Shape, Slot, Sort, Value};
use crate::names::{Named, list, logic, quote_index};
use crate::terms::{Selection, Terms};
use crate::traits::exact_clones::exact_positions;
use crate::writing::{Draft, argument};
use crate::{Error, Feature, Flaw};
use antt::Term;
use base::{Name, checked};
use types::{ItemRef, KindRef, ParameterRef};

#[derive(Clone, Drop)]
pub struct Picked<'a> {
    pub member: ItemRef<'a>,
    /// All of the member's, with those of its trait.
    pub arguments: Arguments<'a>,
    pub(crate) first_slot: usize,
    pub(crate) first_bound: usize,
    /// They follow the item's own parameters.
    first_lifetime: usize,
    pub first_parameter: usize,
    /// Whether the second variable's type is being written, where its fields are variables themselves.
    is_declaring: bool,
}

impl<'a> Scope<'a> {
    fn add_picked(&mut self, member: ItemRef<'a>, at: &mut Arguments<'a>) -> Result<(), Error> {
        self.first_shared = self.bounds.len();
        self.lives.begin_member();

        let (picked, mut position) = (picked_lifetimes(member), 0u32);
        for index in at.regions.len()..member.generics().lifetimes().len() {
            if picked.contains(&index) {
                let name = self.unused_name(super::lifetime_name(member, index));
                let path = [checked::to_u32(self.own.regions.len())];
                let region = Region::Slot(self.add_slot(&name, Sort::Lifetime, &path)?.index);
                self.own.regions.push(region);
                at.regions.push(region);
            } else {
                at.regions.push(Region::OfCall(position));
                position = position.saturating_add(1);
            }
        }

        // A family's last parameter is its own witness.
        let parameters = member.parameters();
        let end = parameters
            .len()
            .saturating_sub(self.items.as_family(member.id()).is_some() as usize);

        for index in at.values.len()..end {
            let parameter = parameters
                .get(index)
                .ok_or(Error::IllFormed(Flaw::MissingArgument))?;
            let path = [checked::to_u32(self.own.values.len())];
            self.lives.begin_parameter(member, index);
            let value = match *parameter {
                ParameterRef::Type(name) => {
                    let unused = self.unused_name(String::from(name));
                    self.add_variable(&unused, Sort::Type, &path)?
                }
                ParameterRef::Witness(bound) => {
                    let witness = self.assume(bound, at.clone(), &path, false)?;
                    if !bound.of.can_spell_out_members() {
                        return Err(Error::AtSearchLimit);
                    }
                    witness
                }
                ParameterRef::Const(_) if self.items.as_family(member.id()).is_some() => {
                    return Err(Error::Unsupported(Feature::GenericMethod));
                }
                ParameterRef::Const(name) => {
                    let unused = self.unused_name(String::from(name));
                    self.add_variable(&unused, Sort::Const, &path)?
                }
            };
            self.lives.note_parameter(member, index, &value);
            at.values.push(value.clone());
            self.own.values.push(value);
        }
        Ok(())
    }
}

impl<'a> Terms<'a> {
    /// Adds a member's own arguments to its trait's, until `end_picking`.
    pub fn pick(&mut self, member: ItemRef<'a>, at: Arguments<'a>) -> Result<Picked<'a>, Error> {
        let mut picked = Picked {
            member,
            arguments: at,
            first_lifetime: self.scope.own.regions.len(),
            first_slot: self.scope.slots().len(),
            first_bound: self.scope.bounds.len(),
            first_parameter: self.scope.own.values.len(),
            is_declaring: false,
        };
        let added = self.scope.add_picked(member, &mut picked.arguments);

        self.picked.push(picked.clone());
        self.or_end_picking(added)?;
        Ok(picked)
    }

    /// Ends the innermost picking on an error, since a caller may catch that and go on.
    pub(crate) fn or_end_picking<T>(&mut self, outcome: Result<T, Error>) -> Result<T, Error> {
        if matches!(&outcome, Err(_)) {
            self.end_picking();
        }
        outcome
    }

    /// Binds the innermost variable.
    pub(crate) fn over_picked(&self, body: Term) -> Term {
        Term::lambda(&picked_variable(self.picked.len()), body)
    }

    pub(crate) fn draft_over_picked(&self, body: Draft<'a>) -> Draft<'a> {
        body.lambda(&picked_variable(self.picked.len()))
    }

    pub(crate) fn over_ghosts(&self, body: Term) -> Term {
        Term::lambda(&ghosts_variable(self.picked.len()), body)
    }

    /// A family's bounds have the members that promise nothing.
    pub(crate) fn draft_picked_members(&mut self, witness: &Value<'a>) -> Result<Draft<'a>, Error> {
        let index = self.find_slot(witness, Sort::Members)?.index;
        let (depth, picked) = self
            .picking_of(index)
            .ok_or(Error::IllFormed(Flaw::MissingSlot))?;
        let (is_family, first_slot, is_declaring) = (
            self.scope.items.as_family(picked.member.id()).is_some(),
            picked.first_slot,
            picked.is_declaring,
        );
        if is_family || self.scope.bound_of(witness)?.0.has_no_members() {
            return self.draft_no_promises(witness);
        }

        let position = position_of(self.scope.slots(), first_slot, index);
        let members = self.draft_at_ghosts(witness, depth, position, is_declaring)?;
        if !self.is_picked_exact(witness)? {
            return Ok(members);
        }
        let again = self.draft_at_ghosts(witness, depth, position, is_declaring)?;
        self.draft_with_equality(
            witness,
            members.project("clone-total_if"),
            again.project("clone-allows"),
        )
    }

    fn draft_at_ghosts(
        &mut self,
        witness: &Value<'a>,
        depth: usize,
        position: usize,
        is_declaring: bool,
    ) -> Result<Draft<'a>, Error> {
        let ghosts = if is_declaring {
            Term::Variable(Name::new(&nth_ghosts(position)))
        } else {
            Term::project(
                Term::Variable(Name::new(&ghosts_variable(depth))),
                &nth_ghosts(position),
            )
        };
        let make = self.draft_cite_trait(witness, "at-ghosts")?;
        Ok(make.apply(picked_conditions(depth, position)).apply(ghosts))
    }

    /// Whether it is a generic method's own bound by `Clone`, with `ExactClone` beside it.
    pub fn is_picked_exact(&mut self, witness: &Value<'a>) -> Result<bool, Error> {
        let first = self.scope.first_route(witness);
        if !self.is_picked(&first) || self.scope.as_clone(&first)?.is_none() {
            return Ok(false);
        }

        let index = self.find_slot(&first, Sort::Members)?.index;
        let (_, picked) = self.picking_of(index).ok_or(Error::BoundsOutOfOrder)?;
        let position = position_of(self.scope.slots(), picked.first_slot, index);
        Ok(
            matches!(picked.member.kind(), KindRef::Function(_))
                && exact_positions(picked.member)?.contains(&position),
        )
    }

    /// Of the innermost picking.
    pub(crate) fn type_of_picked_ghosts(&mut self) -> Result<Term, Error> {
        let (first, mut fields) = (self.set_declaring(true), Named::new());
        let own = self.scope.own();
        for slot in self.scope.slots_of(Sort::Members) {
            if slot.index < first {
                continue;
            }
            let witness = self.scope.follow(&slot.path, &own)?;
            if self.scope.bound_of(&witness)?.0.has_no_members() {
                continue;
            }
            let position = position_of(self.scope.slots(), first, slot.index);
            let make = self
                .cite_trait(&witness, "at-ghosts")?
                .apply(picked_conditions(self.picked.len(), position));
            fields.push(&nth_ghosts(position), logic("DataAndLaws").apply(make));
        }
        self.set_declaring(false);

        // There may be no other field.
        Ok(Term::Telescope(Box::new(fields.with("is-small", logic("⊤")).into_fields())))
    }

    /// Gives the innermost picking's first slot.
    fn set_declaring(&mut self, is_declaring: bool) -> usize {
        let Some(mut picked) = self.picked.pop() else {
            return 0;
        };
        let first = picked.first_slot;
        picked.is_declaring = is_declaring;
        self.picked.push(picked);
        first
    }

    /// What a call of a generic method picks, at these arguments: the logic's `Picked`, and the second
    /// variable.
    pub fn picked_by_call(
        &mut self,
        member: ItemRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<(Term, Term), Error> {
        let (other, mut fields, mut conditions) = (Scope::new(member)?, Named::new(), Vec::new());
        for slot in other.slots_of(Sort::Members) {
            if is_own_slot(member, &slot) {
                let witness = self.scope.follow(&slot.path, at)?;
                if self.scope.bound_of(&witness)?.0.has_no_members() {
                    let of_none = logic("as_predicate").apply(list(Vec::new()));
                    conditions.push(of_none.apply(Named::new().into_record()));
                    continue;
                }
                let ghosts = self.cite_trait(&witness, "only-ghosts")?;
                fields.push(
                    &nth_ghosts(conditions.len()),
                    ghosts.apply(self.members(&witness)?),
                );
                let read = self.cite_trait(&witness, "only-conditions")?;
                conditions.push(read.apply(self.members(&witness)?));
            }
        }

        let (instance, mut constants) = (self.instance(member, at, Selection::All)?, Vec::new());
        for slot in other.slots_of(Sort::Const) {
            if is_own_slot(member, &slot) {
                constants.push(self.write(argument(&instance, &slot))?);
            }
        }

        let plain = logic("with_constants")
            .apply(list(constants))
            .apply(self.picking(member, at)?);
        let picked = logic("with_conditions").apply(list(conditions));
        Ok((
            picked.apply(plain),
            fields
                .with("is-small", Named::new().into_record())
                .into_record(),
        ))
    }

    pub fn end_picking(&mut self) {
        if let Some(picked) = self.picked.pop() {
            self.scope.slots.truncate(picked.first_slot);
            self.found.clear();
            self.scope.bounds.truncate(picked.first_bound);
            self.scope
                .lives
                .of_witnesses
                .retain(|it| it.1 < picked.first_slot);
            self.scope
                .lives
                .forever
                .retain(|it| *it < picked.first_slot);
            self.scope.own.regions.truncate(picked.first_lifetime);
            self.scope.own.values.truncate(picked.first_parameter);
        }
    }

    /// The one that has this slot, with its depth.
    fn picking_of(&self, index: usize) -> Option<(usize, &Picked<'a>)> {
        let depth = self
            .picked
            .iter()
            .filter(|it| it.first_slot <= index)
            .count();
        Some((depth, self.picked.get(depth.checked_sub(1)?)?))
    }

    /// That of the const parameter in this slot, which has this index among the item's and the picked ones.
    pub(crate) fn const_limit(&self, slot: usize, index: usize) -> Option<u64> {
        let Some((_, picked)) = self.picking_of(slot) else {
            return self.item.generics().const_limit(index);
        };
        let generics = picked.member.generics();
        let position = index.saturating_sub(picked.first_parameter);
        generics.const_limit(position.saturating_add(generics.inherited() as usize))
    }

    pub(crate) fn picked_slot(&self, index: usize) -> Option<Term> {
        let (depth, picked) = self.picking_of(index)?;
        let field = field_for(self.scope.slots().get(index)?.sort)?;

        let earlier = self.scope.slots().get(picked.first_slot..index)?;
        let position = earlier
            .iter()
            .filter(|slot| field_for(slot.sort) == Some(field))
            .count();
        Some(Term::project(Term::Variable(Name::new(&picked_variable(depth))), field).apply(
            quote_index(checked::to_u32(position)),
        ))
    }

    pub fn is_picked(&self, witness: &Value<'a>) -> bool {
        self.picked.first().is_some_and(|picked| {
            self.scope
                .bounds
                .iter()
                .skip(picked.first_bound)
                .any(|it| it.is(witness))
        })
    }

    pub(crate) fn is_picked_type(&self, ty: &Value<'_>) -> bool {
        matches!(ty.shape(), Shape::Variable(slot) if self.picked_slot(slot).is_some())
    }

    /// The logic's `Picked`, for a member at these arguments.
    pub fn picking(&mut self, member: ItemRef<'a>, at: &Arguments<'a>) -> Result<Term, Error> {
        let (other, mut picked) = (self.instance(member, at, Selection::All)?, logic("picking"));

        for field in ["lifetimes", "types", "witnesses"] {
            let mut each = Vec::new();
            for slot in other.scope.slots() {
                if field_for(slot.sort) == Some(field) && is_own_slot(member, slot) {
                    each.push(self.write(argument(&other, slot))?);
                }
            }
            picked = picked.apply(list(each));
        }
        Ok(picked)
    }
}

/// The outermost has depth 1.
pub fn picked_variable(depth: usize) -> String {
    format!("this-picked-{depth}")
}

pub fn ghosts_variable(depth: usize) -> String {
    format!("this-picked-{depth}-ghosts")
}

/// For the members in this slot, of a picking that starts at `first`.
fn position_of(slots: &[Slot], first: usize, index: usize) -> usize {
    let mut position = 0usize;
    for slot in slots {
        if slot.sort == Sort::Members && first <= slot.index && slot.index < index {
            position = position.saturating_add(1);
        }
    }
    position
}

fn picked_conditions(depth: usize, position: usize) -> Term {
    let picked = Term::Variable(Name::new(&picked_variable(depth)));
    Term::project(picked, "conditions").apply(Term::Number(position as u64))
}

fn nth_ghosts(position: usize) -> String {
    format!("of-bound-{position}")
}

/// Whether a member doesn't get this slot from its trait or its impl.
pub(crate) fn is_own_slot(member: ItemRef<'_>, slot: &Slot) -> bool {
    let Some(&first) = slot.path.first() else {
        return false;
    };
    if slot.sort == Sort::Lifetime {
        return picked_lifetimes(member).contains(&(first as usize));
    }
    slot.sort != Sort::TypeGhosts && first >= member.generics().inherited()
}

/// The index of each of a generic method's own lifetimes that one of its bounds names. Those are picked with
/// its types, and the others at each call.
pub fn picked_lifetimes(member: ItemRef<'_>) -> Vec<usize> {
    let (mut picked, inherited) = (Vec::new(), crate::scope::lifetimes::inherited_count(member));
    if let KindRef::Function(_) = member.kind() {
        for (index, &is_early) in crate::early_lifetimes(member).iter().enumerate() {
            if is_early && index >= inherited {
                picked.push(index);
            }
        }
    }
    picked
}

fn field_for(sort: Sort) -> Option<&'static str> {
    match sort {
        Sort::Lifetime | Sort::HiddenLifetime => Some("lifetimes"),
        Sort::Type => Some("types"),
        Sort::Const => Some("constants"),
        Sort::Witness => Some("witnesses"),
        _ => None,
    }
}
