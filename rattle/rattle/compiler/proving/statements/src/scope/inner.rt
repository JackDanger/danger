// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A struct or an enum takes the parts of its bounds as further parameters, after those that it declares.
//!
//! So `struct Peekable<I: Iterator>` is stated much as `struct Peekable<I, Item>` would be. They are in its
//! name, where they don't vary, but not in its MIR type.

use super::{Arguments, Form, Region, Scope, Slot, Sort, Value, then};
use crate::{Error, Feature, Flaw};
use base::checked;
use types::{DataRef, FAMILY_TYPE, InnerPart, Lifetime, Parameter};

impl Slot {
    /// Whether a struct's or an enum's slot is one of those.
    pub(crate) fn is_inner(&self) -> bool {
        matches!(self.sort, Sort::Type | Sort::Witness) && self.path.len() > 1
    }

    /// Whether it has a position in its type's name.
    pub(crate) fn is_in_name(&self) -> bool {
        matches!(
            self.sort,
            Sort::Lifetime | Sort::Type | Sort::Const | Sort::Kept
        ) || self.is_inner()
    }
}

impl<'a> Scope<'a> {
    pub(super) fn add_inner_parts(&mut self, ty: DataRef<'a>) -> Result<(), Error> {
        let mut all = Vec::new();
        for (index, value) in self.own.values.iter().enumerate() {
            all.push((value.clone(), vec![checked::to_u32(index)]));
        }

        for part in &ty.inner_parts() {
            let (owner, outer) = all
                .get(part.owner)
                .ok_or(Error::IllFormed(Flaw::MissingArgument))?;
            let (owner, path) = (owner.clone(), then(outer, part.index));

            let value = match part.of {
                None if let Some(lifetime) = part.lifetime => self.add_applied_family(
                    &owner, part, lifetime, &path,
                )?,
                None => self.add_variable(&part.name, Sort::Type, &path)?,
                Some(of) => {
                    if !of.get().is_marker() {
                        self.add_slot(&format!("{}-witness", part.name), Sort::Witness, &path)?;
                    }
                    self.add_node(Form::Assumed(of), Arguments::none(), &[])
                }
            };
            all.push((value.clone(), path));
            self.inner.push((owner.number(), part.index, value));
        }
        Ok(())
    }

    /// The family's witness at that lifetime. Its type is a slot, whose path ends with the lifetime's index.
    fn add_applied_family(
        &mut self,
        owner: &Value<'a>,
        part: &InnerPart<'a>,
        lifetime: u32,
        path: &[u32],
    ) -> Result<Value<'a>, Error> {
        let family = self
            .family_in(owner, part.index)?
            .ok_or(Error::IllFormed(Flaw::MissingArgument))?;
        let whole = then(&then(path, FAMILY_TYPE), lifetime);
        let ty = self.add_variable(&part.name, Sort::Type, &whole)?;

        let mut at = Arguments::none();
        at.regions
            .push(self.own.region(Lifetime::Declared(lifetime))?);
        let witness = self.add_node(Form::Assumed(family.as_trait()), at, &[]);

        // The first part would be `Self`, which no field names in this way.
        self.add_part(&witness, ty.clone());
        self.add_part(&witness, ty);
        Ok(witness)
    }

    /// A family of one of the type's own witnesses.
    pub(super) fn inner_family(
        &self,
        witness: &Value<'a>,
        index: u32,
        regions: &[Region],
    ) -> Result<Value<'a>, Error> {
        for (owner, its_index, value) in &self.inner {
            if *owner == witness.number() && *its_index == index && value.regions() == regions {
                return Ok(value.clone());
            }
        }
        Err(Error::Unsupported(Feature::PartInField))
    }

    /// A generic associated type of any witness, at one of these arguments' lifetimes.
    pub(super) fn applied_type(
        &mut self,
        witness: &Value<'a>,
        index: u32,
        (at, lifetime): (&Arguments<'a>, u32),
    ) -> Result<Value<'a>, Error> {
        let family = self.apply(witness, index, &[at.region(Lifetime::Declared(lifetime))?])?;
        self.part(&family, FAMILY_TYPE)
    }

    /// The lifetime's index, if the rest of a path after this part is that of such a slot.
    pub(super) fn applied_at(&self, witness: &Value<'a>, index: u32, rest: &[u32]) -> Option<u32> {
        match rest {
            [part, lifetime]
                if *part == FAMILY_TYPE && self.trait_of(witness)?.family(index)?.has_type() =>
                Some(*lifetime),
            _ => None,
        }
    }

    /// A part of one of the type's own witnesses.
    pub(super) fn inner_part(&self, witness: &Value<'a>, index: u32) -> Result<Value<'a>, Error> {
        for (owner, its_index, value) in &self.inner {
            if *owner == witness.number() && *its_index == index {
                return Ok(value.clone());
            }
        }
        Err(Error::Unsupported(Feature::PartInField))
    }

    /// A type's arguments, and then its inner parts at those.
    pub(crate) fn with_inner_parts(
        &mut self,
        ty: DataRef<'a>,
        at: Arguments<'a>,
    ) -> Result<Arguments<'a>, Error> {
        let mut all = at;
        for part in &ty.inner_parts() {
            let owner = all.value(part.owner)?;
            let value = match part.lifetime {
                Some(lifetime) => self.applied_type(&owner, part.index, (&all, lifetime))?,
                None => self.part(&owner, part.index)?,
            };
            all.values.push(value);
        }
        Ok(all)
    }

    /// The types that a struct's or an enum's values depend on, at these arguments.
    pub fn type_arguments(
        &mut self,
        ty: DataRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Vec<Value<'a>>, Error> {
        self.check_inner_types(ty, at)?;
        let mut types = Vec::new();
        for (index, parameter) in ty.item().generics().parameters().iter().enumerate() {
            if crate::data::is_phantom(ty, index) {
                types.push(self.scalar(types::Scalar::Unit));
            } else if matches!(parameter, Parameter::Type(_)) {
                types.push(at.value(index)?);
            }
        }
        types.append(&mut self.inner_types(ty, at)?);
        Ok(types)
    }

    /// Refuses a type whose associated types lead back to it, since its name would never end.
    pub(crate) fn check_inner_types(
        &mut self,
        ty: DataRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<(), Error> {
        let mut pending = Vec::new();
        for inner in self.inner_types(ty, at)? {
            pending.push((inner, self.items().get().limits().search_depth()));
        }

        while let Some((next, fuel)) = pending.pop() {
            let arguments = next.arguments();
            if let Some(it) = next.as_data() {
                for inner in self.inner_types(it, &arguments)? {
                    let rest = fuel
                        .checked_sub(1)
                        .ok_or(Error::Unsupported(Feature::RecursiveType))?;
                    pending.push((inner, rest));
                }
            }
            if !matches!(next.form(), Form::Impl(_) | Form::Assumed(_)) {
                for argument in &arguments.values {
                    pending.push((argument.clone(), fuel));
                }
            }
        }
        Ok(())
    }

    fn inner_types(
        &mut self,
        ty: DataRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Vec<Value<'a>>, Error> {
        let mut types = Vec::new();
        if !ty.item().get().may_take_parts() {
            return Ok(types);
        }

        let mut all = at.clone();
        for part in &ty.inner_parts() {
            let owner = all.value(part.owner)?;
            let value = match part.lifetime {
                Some(lifetime) => self.applied_type(&owner, part.index, (at, lifetime))?,
                None => self.part(&owner, part.index)?,
            };
            if part.of.is_none() {
                types.push(value.clone());
            }
            all.values.push(value);
        }
        Ok(types)
    }
}

/// Where a struct's or an enum's name has each associated type.
pub(crate) fn inner_type_positions(ty: DataRef<'_>) -> Vec<usize> {
    let (parts, mut positions) = (ty.inner_parts(), Vec::new());
    for (name, position) in &type_parameters(ty) {
        if parts.iter().any(|it| it.name == *name) {
            positions.push(*position);
        }
    }
    positions
}

/// Each type that a struct's or an enum's values depend on: its name, and its position in the type's name.
pub fn type_parameters(ty: DataRef<'_>) -> Vec<(String, usize)> {
    let mut found = Vec::new();
    if let Ok(scope) = Scope::new(ty.item()) {
        for (position, slot) in scope
            .slots()
            .iter()
            .filter(|it| it.is_in_name())
            .enumerate()
        {
            if slot.sort == Sort::Type {
                found.push((slot.name.clone(), position));
            }
        }
    }
    found
}
