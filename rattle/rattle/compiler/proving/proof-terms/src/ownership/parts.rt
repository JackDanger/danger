// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The `&mut`s in a variable whose other fields may be lent or moved.

use crate::Unsupported;
use crate::builder::{Binding, Builder};
use crate::handles::{Place, Step};
use crate::ownership::places::CURSOR;
use crate::ownership::values::{Value, field_of};
use crate::terms::expr::{Expr, count};
use crate::terms::instances::Type;
use crate::walks::Pending;

/// A place, or one of its fields. Only a field that the function mentions has a place of its own.
#[derive(Clone, Drop)]
pub(crate) struct Part<'a> {
    place: Place<'a>,
    field: Option<Step<'a>>,
    ty: Type<'a>,
}

/// A variable that outlasts a lifetime, and the parts of it whose `&mut`s end there.
#[derive(Drop)]
pub(crate) struct Outlasting<'a> {
    binding: Binding<'a>,
    parts: Vec<Part<'a>>,
}

impl<'a> Builder<'a> {
    pub(crate) fn is_whole(&self, place: Place<'a>) -> bool {
        !self.may_be_lent(place) && !self.is_broken_inside(place) && !self.has_moved_part(place)
    }

    /// Each field, with its place if it has one. An enum has none unless its variant is known.
    fn fields_in(&mut self, place: Place<'a>) -> Vec<(Part<'a>, Option<Place<'a>>)> {
        let (ty, mut fields) = (self.type_of(place), Vec::new());
        let variants = self.field_types(&ty);
        let variant = match self.state.variant_at(place) {
            Some(known) => known.variant,
            None if variants.len() == 1 => 0,
            None => return fields,
        };
        let Some(types) = variants.get(variant as usize) else {
            return fields;
        };

        for (position, ty) in types.iter().enumerate() {
            let index = count(position);
            let part = Part {
                place,
                field: Some(Step::Payload { variant, index }),
                ty: ty.clone(),
            };
            fields.push((part, self.field_place(place, variant, index)));
        }
        fields
    }

    fn path_to(&mut self, part: &Part<'a>) -> Result<Vec<Expr<'a>>, Unsupported> {
        let (cursor, mut path) = (self.scratch(CURSOR), Vec::new());
        self.project(part.place, cursor, &mut path)?;
        if let Some(step) = part.field
            && let Some((variant, index)) = field_of(step)
        {
            path.push(self.field_projection(part.place, variant, index, cursor)?);
        }
        Ok(path)
    }

    fn value_of_part(&self, part: &Part<'a>) -> Value<'a> {
        let whole = self.value_at(part.place);
        match part.field {
            Some(step) => self.part_of(&self.state, whole, part.place, step),
            None => whole,
        }
    }

    fn set_part(&mut self, part: &Part<'a>, value: Value<'a>) {
        let Some(step) = part.field else {
            return self.set_value(part.place, value);
        };
        if let Some((variant, index)) = field_of(step)
            && let Some(own) = self.field_place(part.place, variant, index)
        {
            self.forget_variants(own);
        }
        let whole = self.with_part(part.place, step, value);
        self.put_value(part.place, whole);
    }

    /// Learns what the type's law says of the `&mut`s that end, and gives the step's fact.
    fn learn_ended(&mut self, part: &Part<'a>, ending: &[Expr<'a>]) -> Expr<'a> {
        let (fact, mut name) = (
            self.assume("ended"),
            format!("end-{}", self.place_name(part.place)),
        );
        if let Some(step) = part.field
            && let Some((variant, index)) = field_of(step)
        {
            name.push('-');
            name.push_str(&self.field_name(part.place, variant, index));
        }

        let general = self.row(&part.ty).general.clone();
        let claim = self.ended(&general, ending, self.value_of_part(part).typed);
        let entry = self.begin_entry(&name);
        self.add_fact(entry, "", claim, self.exprs.field(fact, "0"));
        fact
    }

    // A variable that is never used again

    /// Gives up all of the place but what a flag may still drop.
    pub(crate) fn give_up_undropped(&mut self, whole: Place<'a>) -> Result<(), Unsupported> {
        // Releasing a variable at the end of a lifetime forgets its variants.
        if !self.knows_variants_above(whole) {
            return Ok(());
        }

        let mut pending = Pending::of(whole);
        while let Some(place) = pending.next() {
            let to_drop = self.left_to_drop(place);
            if to_drop.is_empty() {
                self.give_up(place)?;
            } else if !to_drop.contains(&place) && !self.may_be_moved(place) {
                pending.enter(self.give_up_fields(place)?);
            }
        }
        Ok(())
    }

    fn knows_variants_above(&self, mut place: Place<'a>) -> bool {
        while let Some((parent, _)) = self.function.places().split(place) {
            if self.variant_count(parent) > 1 && self.state.variant_at(parent).is_none() {
                return false;
            }
            place = parent;
        }
        true
    }

    fn left_to_drop(&self, whole: Place<'a>) -> Vec<Place<'a>> {
        let (clear, mut places) = (self.exprs.truth(false), Vec::new());
        for (flag, value) in &self.state.flags {
            if value.term != clear && self.contains(whole, flag.place) {
                places.push(flag.place);
            }
        }
        places
    }

    /// Gives up the fields that have no place, and gives the places of the others.
    pub(crate) fn give_up_fields(
        &mut self,
        place: Place<'a>,
    ) -> Result<Vec<Place<'a>>, Unsupported> {
        let (mut places, is_spent) = (Vec::new(), self.state.partly_spent.contains(&place));
        for (part, own) in &self.fields_in(place) {
            if let Some(field) = *own {
                places.push(field);
            } else if !is_spent && self.has_mut(&part.ty, &self.lifetimes_in(&part.ty)) {
                self.note_partly_spent(place);
                self.break_from(place)?;
                self.give_up_part(part)?;
                self.set_part(part, self.value_of_part(part));
            }
        }
        Ok(places)
    }

    pub(crate) fn note_partly_spent(&mut self, place: Place<'a>) {
        if !self.state.partly_spent.contains(&place) {
            self.state.partly_spent.push(place);
        }
    }

    pub(crate) fn give_up_all(&mut self, place: Place<'a>) -> Result<(), Unsupported> {
        let ty = self.type_of(place);
        self.give_up_part(&Part {
            place,
            field: None,
            ty,
        })
    }

    fn give_up_part(&mut self, part: &Part<'a>) -> Result<(), Unsupported> {
        let (x, number, (law, ending)) = (
            self.exprs,
            self.type_number(&part.ty),
            self.release_law(&part.ty, None)?,
        );
        let path = self.path_to(part)?;
        let found = self.located_by(part.place, &path)?;
        self.step("give_up_all", &[x.number(number), x.number(law), found]);
        self.learn_ended(part, &ending);
        Ok(())
    }

    // A variable that may still be dropped

    /// There is none unless it has a `&mut` that ends with the key, and can wait for `end_releasing`.
    pub(crate) fn outlasting(&mut self, it: &Binding<'a>, key: Expr<'a>) -> Option<Outlasting<'a>> {
        let (whole, mut parts) = (self.function.places().of(it.variable), Vec::new());
        let is_stored = !self.is_in_local(it.variable);
        let may_wait = if self.is_whole(whole) {
            is_stored || self.is_still_held(it)
        } else {
            is_stored && self.is_still_held(it) && self.may_retire(it, key)
        };
        if !may_wait || self.has_expired(&it.ty) {
            return None;
        }

        let mut pending = Pending::of((
            Part {
                place: whole,
                field: None,
                ty: it.ty.clone(),
            },
            Some(whole),
        ));
        while let Some((part, own)) = pending.next() {
            if !self.has_ending_mut(&part.ty, key) {
                continue;
            }
            match own {
                Some(place) if self.may_be_moved(place) || self.is_lent_whole(place) => {}
                Some(place) if !self.is_whole(place) => pending.enter(self.fields_in(place)),
                _ => parts.push(part),
            }
        }
        if parts.is_empty() {
            return None;
        }
        Some(Outlasting {
            binding: it.clone(),
            parts,
        })
    }

    fn has_ending_mut(&mut self, ty: &Type<'a>, key: Expr<'a>) -> bool {
        let (general, ending) = (self.row(ty).general.clone(), self.ending_in(ty, Some(key)));
        self.has_mut(&general, &ending)
    }

    /// A variable that retires a key no longer goes behind the `&mut`s that have it, so those can't be lent.
    /// One in a local can't be partly lent or moved at all.
    pub(crate) fn may_retire(&mut self, binding: &Binding<'a>, key: Expr<'a>) -> bool {
        if !self.is_partly_away(binding, key) {
            return true;
        }
        let entered = self.row(&binding.ty).entered.clone();
        for ending in &self.ending_in(&binding.ty, Some(key)) {
            if entered.contains(&self.position_of(*ending)) {
                return false;
            }
        }
        true
    }

    pub(crate) fn is_partly_away(&mut self, binding: &Binding<'a>, key: Expr<'a>) -> bool {
        let whole = self.function.places().of(binding.variable);
        let (is_in_local, mut is_in_the_way) = (self.is_in_local(binding.variable), false);
        for part in &self.state.maybe_moved {
            is_in_the_way |= is_in_local && *part != whole && self.contains(whole, *part);
        }
        for place in &self.lent_in(whole) {
            let ty = self.type_of(*place);
            is_in_the_way |= is_in_local || self.has_ending_mut(&ty, key);
        }
        is_in_the_way
    }

    fn lent_in(&self, whole: Place<'a>) -> Vec<Place<'a>> {
        let mut places = Vec::new();
        for loan in &self.state.loans {
            if self.contains(whole, loan.place) {
                places.push(loan.place);
            }
        }
        places
    }

    /// A `&mut` that stays lent past the key's end has to be one that the variable goes behind.
    pub(crate) fn enter_what_is_lent(&mut self, binding: &Binding<'a>, key: Expr<'a>) {
        let ending = self.ending_in(&binding.ty, Some(key));
        for place in &self.lent_in(self.function.places().of(binding.variable)) {
            let general = self.note_entered(*place);
            for lifetime in &self.lifetimes_in(&general) {
                let position = self.position_of(*lifetime);
                if !ending.contains(lifetime)
                    && self.has_mut(&general, &[*lifetime])
                    && !self.row(&binding.ty).entered.contains(&position)
                {
                    self.row(&binding.ty).entered.push(position);
                }
            }
        }
    }

    /// Ends a lifetime. These variables may still be dropped, and goals see them unchanged.
    pub(crate) fn end_releasing(
        &mut self,
        ended: u32,
        variables: &[Outlasting<'a>],
    ) -> Result<(), Unsupported> {
        let (x, key, broken) = (
            self.exprs,
            self.exprs.number(ended),
            self.state.broken.clone(),
        );
        for it in variables {
            self.enter_what_is_lent(&it.binding, key);
            for part in &it.parts {
                if part.field.is_some() {
                    self.break_from(part.place)?;
                }
            }
        }

        let mut releases = Vec::new();
        for it in variables {
            let (variable, mut parts) = (it.binding.variable, Vec::new());
            for part in &it.parts {
                parts.push(self.release_at_end(part, key)?);
            }
            releases.push(x.call(
                "release_of",
                &[
                    self.local(variable),
                    x.list(&parts),
                    self.retired_key(variable, ended),
                ],
            ));
            self.note_retired(variable, ended);
        }
        self.step("end_releasing", &[key, x.list(&releases)]);

        for place in &self.state.broken.clone() {
            if !broken.contains(place) {
                self.restore_inside(*place, None)?;
            }
        }
        Ok(())
    }

    fn release_at_end(&mut self, part: &Part<'a>, key: Expr<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, number, (law, ending)) = (
            self.exprs,
            self.type_number(&part.ty),
            self.release_law(&part.ty, Some(key))?,
        );
        let (path, model) = (self.path_to(part)?, self.assume("released"));
        let alike = x.field(self.learn_ended(part, &ending), "1");
        let typed = self.after_equation(alike, self.value_of_part(part).typed);
        self.set_part(part, Value { model, typed });
        Ok(x.call(
            "whole_part",
            &[x.list(&path), x.number(number), x.number(law)],
        ))
    }
}
