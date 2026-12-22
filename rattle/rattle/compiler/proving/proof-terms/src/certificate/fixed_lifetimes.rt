// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A lifetime that a type has only by one of the function's bounds, as `Parser<I>` has `'a` under
//! `I: Iterator<Item = &'a str>` if it holds an `I::Item`.
//!
//! The checker gets a field's lifetimes from its owner's. So in a function that opens such a type, the type has
//! a further position for each of these, after its own, which never varies.

use crate::builder::Builder;
use crate::callees::relaxed::list_regions;
use crate::terms::expr::{Braces, Expr};
use crate::terms::instances::{Outline, Type, with_all_parts};
use crate::walks::{Fold, Visit};
use statements::{Region, Sort};
use types::{Head, HeadRef};

/// The function is then walked again, with those positions.
pub(crate) const NO_FURTHER_POSITIONS: &str = "a field whose lifetime only a bound gives";

const NOT_IN_A_CALL: &str =
    "this use of a type whose field has a lifetime only by a bound; declare that on the struct, like `Parser<'a, I: Iterator<Item = &'a str>>`";

impl<'a> Builder<'a> {
    /// For a type that the function may open. Returns whether it lacks a position.
    pub(super) fn note_fixed_slots(&mut self, ty: &Type<'a>) -> bool {
        let slots = self.slots_in_parts(ty);
        if !self.tables.has_further_positions {
            return !slots.is_empty();
        }
        for slot in slots {
            if !self.tables.fixed_slots.contains(&slot) {
                self.tables.fixed_slots.push(slot);
            }
        }
        false
    }

    /// Those of the lifetimes in the associated types that a struct or an enum takes.
    fn slots_in_parts(&self, ty: &Type<'a>) -> Vec<usize> {
        let mut regions = Vec::new();
        if let HeadRef::Named(data) = ty.named
            && data.item().get().may_take_parts()
            && let Ok((mut terms, value, _)) = self.in_own_scope(&self.at_static(ty))
            && let Some(parts) = self.tried(terms.scope.type_arguments(data, &value.arguments()))
        {
            for part in &parts {
                list_regions(part, &mut regions);
            }
        }

        let mut slots = Vec::new();
        for region in regions {
            if let Region::Slot(slot) = region {
                slots.push(slot);
            }
        }
        slots
    }

    /// A type that has any of the function's has them all.
    fn fixed_slots_of(&self, ty: &Type<'a>) -> Vec<usize> {
        let all = &self.tables.fixed_slots;
        if !all.is_empty() {
            for part in &with_all_parts(ty) {
                if !self.slots_in_parts(part).is_empty() {
                    return all.clone();
                }
            }
        }
        Vec::new()
    }

    fn region_in_slot(&self, slot: usize) -> Expr<'a> {
        let key = self.key_of(&self.own_scope, Region::Slot(slot));
        self.exprs.list(&[self.exprs.number(key)])
    }

    fn generic_in_slot(&self, slot: usize) -> Expr<'a> {
        self.own_region(&self.own_scope, Region::Slot(slot), &self.own_variables())
    }

    /// What is at a type's further positions. A variable's type has their keys.
    pub(crate) fn further_lifetimes(&self, ty: &Type<'a>) -> Vec<Expr<'a>> {
        let mut regions = Vec::new();
        for slot in self.fixed_slots_of(ty) {
            regions.push(self.region_in_slot(slot));
        }
        match ty.fixed {
            Some(list) if !regions.is_empty() => self.keys_in(list),
            _ => regions,
        }
    }

    /// What is at each of its positions.
    pub(crate) fn all_lifetimes(&self, ty: &Type<'a>) -> Vec<Expr<'a>> {
        let mut all = self.lifetimes_in(ty);
        all.append(&mut self.further_lifetimes(ty));
        all
    }

    /// Only a row or a call can say where those are.
    pub(super) fn check_further_positions(&self, ty: &Type<'a>) {
        if ty.fixed.is_none() && !self.fixed_slots_of(ty).is_empty() {
            self.refuse(NOT_IN_A_CALL);
        }
    }

    /// Of a type in the call that is being described, which fixes its further positions.
    pub(crate) fn scheme_in_call(&mut self, ty: &Type<'a>) -> Expr<'a> {
        let mut further = Vec::new();
        for slot in self.fixed_slots_of(ty) {
            further.push(self.own_lifetime_in_call(slot));
        }
        self.scheme(&self.with_fixed(ty, &further))
    }

    /// As its row has it, if the first of its lifetimes is at `next`.
    pub(super) fn generalized(&self, ty: &Type<'a>, mut next: usize) -> Type<'a> {
        let (general, mut further) = (self.numbered(ty, &mut next), Vec::new());
        for _ in self.fixed_slots_of(ty) {
            further.push(self.at_position("regions", next.saturating_add(further.len())));
        }
        self.with_fixed(&general, &further)
    }

    pub(super) fn with_fixed(&self, ty: &Type<'a>, lifetimes: &[Expr<'a>]) -> Type<'a> {
        if lifetimes.is_empty() {
            return ty.clone();
        }
        let (mut fold, mut visit) = (Fold::new(), Visit::Enter(ty));
        loop {
            visit = match visit {
                Visit::Enter(ty) if matches!(ty.head, Head::Parameter(_)) => {
                    fold.value(ty.fixing(self.exprs.list(lifetimes)))
                }
                Visit::Enter(ty) => {
                    let outline = Outline {
                        head: ty.named,
                        lifetimes: ty.lifetimes.clone(),
                        levels: ty.levels.clone(),
                    };
                    fold.after(ty.parts.iter().collect(), outline)
                }
                Visit::Leave(outline, parts) => fold.value(self.formed(outline, parts)),
                Visit::Done(whole) => return whole,
            };
        }
    }

    /// The function's generics, with this list in place of those lifetimes.
    pub(crate) fn generics_fixing(&self, list: Expr<'a>) -> Expr<'a> {
        let (x, mut fields) = (self.exprs, Vec::new());
        for slot in self.own_slots() {
            let mut value = x.field(x.the("generics"), &slot.name);
            for (fixed, lifetime) in self.tables.fixed_slots.iter().zip(self.keys_in(list)) {
                if *fixed == slot.index {
                    value = lifetime;
                }
            }
            fields.push((x.common(&slot.name), value));
        }
        x.record(Braces::Value, &fields)
    }

    /// Like `normalized`, for a type inside another. It has a bound's lifetimes as that one's name does.
    pub(crate) fn normalized_part(&mut self, written: &Type<'a>) -> Type<'a> {
        if !self.own_slots().iter().any(|it| it.sort == Sort::Lifetime) {
            return self.normalized(written);
        }
        let (mut own, Ok((mut terms, value, variables))) = (
            self.itself(),
            self.in_own_scope(written),
        ) else {
            return written.clone();
        };
        for slot in terms.scope.slots() {
            if slot.sort == Sort::Lifetime
                && let Some(index) = slot.path.first()
                && let Some(declared) = own.lifetimes.get_mut(*index as usize)
            {
                *declared = self.own_region(&terms, Region::Slot(slot.index), &variables);
            }
        }

        let part = self.translate(&mut terms, &value, &own, &variables);
        match written.fixed {
            Some(list) => self.with_fixed(&part, &self.keys_in(list)),
            None => part,
        }
    }

    /// Such a part of a variable's type, with keys for those lifetimes.
    pub(crate) fn with_fixed_keys(&self, part: Type<'a>) -> Type<'a> {
        let mut pairs = Vec::new();
        for slot in &self.tables.fixed_slots {
            pairs.push((self.generic_in_slot(*slot), self.region_in_slot(*slot)));
        }
        if pairs.is_empty() {
            return part;
        }
        self.with_lifetimes(&part, &pairs)
    }
}
