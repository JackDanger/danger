// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Associated types that take lifetimes.
//!
//! Such a type's slot is a function of them, and so is each type that its bounds leave open. A witness and
//! its members are the same at all lifetimes. The scope has each of these at [`Region::Argument`].

use super::changing::moved_regions;
use super::assuming::Given;
use super::{Arguments, Form, Region, Scope, Slot, Sort, Value};
use crate::{Error, Feature, Flaw};
use base::checked;
use types::{BoundRef, FAMILY_TYPE, FamilyRef, Head, ItemRef, Lifetime, ParameterRef, TraitRef};
use walk::Preorder;

impl<'a> Scope<'a> {
    /// A family's witness, at these lifetimes.
    pub fn apply(
        &mut self,
        outer: &Value<'a>,
        index: u32,
        regions: &[Region],
    ) -> Result<Value<'a>, Error> {
        if let Some(implementation) = outer.as_impl() {
            let found = implementation.hidden_impl(index as usize);
            let (family, hidden) = found.ok_or(Error::IllFormed(Flaw::ImplUnlikeTrait))?;
            if !takes_no_type(family)? {
                return Err(Error::IllFormed(Flaw::MissingArgument));
            }

            let mut at = outer.arguments();
            at.regions.extend_from_slice(regions);
            return Ok(self.witness_of(hidden, at));
        }

        if matches!(outer.form(), Form::Assumed(_)) && self.parts_of(outer).is_empty() {
            return self.inner_family(outer, index, regions);
        }
        let found = self.parts_of(outer).get(index as usize).cloned();
        let general = found.ok_or(Error::Unsupported(Feature::OtherType))?;
        Ok(self.at_lifetimes(&general, regions))
    }

    pub fn at_lifetimes(&mut self, general: &Value<'a>, regions: &[Region]) -> Value<'a> {
        if regions.is_empty() {
            return general.clone();
        }
        self.substitute(general, &arguments(regions.len()), regions, 0)
    }

    /// An assumed witness, at the lifetimes that these arguments of its trait have.
    pub fn fit(&mut self, witness: &Value<'a>, of_trait: &Arguments<'a>) -> Value<'a> {
        let general = witness.general();
        let (written, mut regions) = (general.arguments(), witness.given());
        match_regions(&written.regions, &of_trait.regions, &mut regions);
        for (declared, actual) in written.values.iter().zip(of_trait.values.iter()) {
            self.match_arguments(declared, actual, &mut regions);
        }
        self.at_lifetimes(&general, &regions)
    }

    /// Takes an item's witnesses at [`Region::Argument`], where their bounds leave a type open.
    pub fn open_witnesses(
        &mut self,
        item: ItemRef<'a>,
        at: &mut Arguments<'a>,
    ) -> Result<(), Error> {
        for (index, parameter) in item.parameters().iter().enumerate() {
            if let ParameterRef::Witness(bound) = parameter
                && bound.has_types_by_lifetimes()
            {
                let written = self.evaluate_bound(*bound, at)?;
                let opened = self.open_binder(&written, &lifetimes_taken(*bound));
                let witness = self.fitted(&at.value(index)?, &opened)?;
                if let Some(argument) = at.values.get_mut(index) {
                    *argument = witness;
                }
            }
        }
        Ok(())
    }

    /// A part of a body's type. Its lifetimes are those of its witness, or else its own, if it is the
    /// witness of a `for<..>` bound.
    pub(super) fn part_at(
        &mut self,
        witness: &Value<'a>,
        index: u32,
        regions: &[Region],
    ) -> Result<Value<'a>, Error> {
        if witness.given().is_empty() {
            let part = self.part(witness, index)?;
            return Ok(self.taken_at(&part, regions));
        }
        let taken = self.taken_at(witness, regions);
        self.part(&taken, index)
    }

    pub(super) fn taken_at(&mut self, witness: &Value<'a>, regions: &[Region]) -> Value<'a> {
        if regions.is_empty() || witness.given().len() != regions.len() {
            return witness.clone();
        }
        self.at_lifetimes(&witness.general(), regions)
    }

    /// Whether a type that is passed for this slot takes the same lifetimes, in the same order.
    pub(crate) fn takes_the_same(&self, slot: &Slot, passed: &Value<'a>) -> bool {
        let (mut parts, mut is_same) = (self.own.values.as_slice(), false);
        for index in &slot.path {
            let Some(part) = parts.get(*index as usize) else {
                return false;
            };
            is_same = part.regions() == passed.regions();
            parts = self.parts_of(part);
        }
        is_same
    }

    /// The lifetimes of a witness's `Self`, if that is such a type and its bound is for all of them.
    pub(super) fn given_to_subject(&mut self, witness: &Value<'a>) -> Result<Vec<Region>, Error> {
        let subject = self.part(witness, 0)?;
        Ok(match subject.form() {
            Form::Variable(_) if !witness.given().is_empty() => subject.given(),
            _ => Vec::new(),
        })
    }

    /// A part of a witness, if that is a family that takes no type.
    pub fn family_in(
        &self,
        witness: &Value<'a>,
        index: u32,
    ) -> Result<Option<FamilyRef<'a>>, Error> {
        match self.trait_of(witness).and_then(|of| of.family(index)) {
            Some(family) if takes_no_type(family)? => Ok(Some(family)),
            _ => Ok(None),
        }
    }

    pub fn part_in_mir(&self, witness: &Value<'a>, index: u32) -> u32 {
        match self.trait_of(witness).and_then(|of| of.as_family()) {
            Some(family) => family.part_in_mir(index),
            None => index,
        }
    }

    pub fn is_family(&self, witness: &Value<'a>) -> bool {
        self.trait_of(witness)
            .is_some_and(|of| of.as_family().is_some())
    }

    pub(super) fn trait_of(&self, witness: &Value<'a>) -> Option<TraitRef<'a>> {
        match witness.form() {
            Form::Assumed(of) => Some(*of),
            Form::Impl(it) => Some(it.bound.of),
            _ => None,
        }
    }

    /// Adds the slots of a family's witness and of its type, unless the bound gives that a value.
    pub(super) fn assume_family(
        &mut self,
        family: FamilyRef<'a>,
        self_type: &Value<'a>,
        outer: &Arguments<'a>,
        fixed: Option<&Given<'a>>,
        path: &[u32],
    ) -> Result<Value<'a>, Error>
        requires { 0 < length path.now }
    {
        let (subject, given) = (self.name_for(self_type), arguments(family.lifetime_count()));
        let mut inside = outer.clone();
        inside.regions.extend_from_slice(&given);

        let mut parts = vec![self_type.clone()];
        if family.has_type() {
            let name = format!("{subject}-{}", family.item().name());
            parts.push(match fixed {
                Some(it) => self.value_of_binding(&it.value, &it.regions)?,
                None => self.add_open_type(name, &given, &then(path, FAMILY_TYPE))?,
            });
        }

        self.add_slot(
            &self.unused_name(format!("{subject}-table")),
            Sort::Witness,
            path,
        )?;
        let witness = self.add_node(Form::Assumed(family.as_trait()), inside, &given);
        for part in parts {
            self.add_part(&witness, part);
        }
        Ok(witness)
    }

    /// An associated type that a bound leaves open.
    pub(super) fn add_open_type(
        &mut self,
        stem: String,
        given: &[Region],
        path: &[u32],
    ) -> Result<Value<'a>, Error>
        requires { 0 < length path.now }
    {
        let sort = if given.is_empty() {
            Sort::Type
        } else {
            Sort::ByLifetimes
        };
        let name = self.name_type(stem);
        let slot = self.add_slot(&name, sort, path)?;

        let at = Arguments {
            values: Vec::new(),
            regions: given.to_vec(),
            levels: Vec::new(),
        };
        Ok(self.add_node(Form::Variable(slot), at, given))
    }

    /// The `&'a u8` of `for<'a> Lend<Item<'a> = &'a u8>`. It has to be for all lifetimes.
    pub(crate) fn value_of_binding(
        &mut self,
        given: &Value<'a>,
        regions: &[Region],
    ) -> Result<Value<'a>, Error> {
        let mut seen = Vec::new();
        for region in regions {
            if !matches!(*region, Region::Bound { depth: 0, .. }) || seen.contains(region) {
                return Err(Error::Unsupported(Feature::FamilyBinding));
            }
            seen.push(*region);
        }
        if !seen.is_empty() && has_an_argument(given) {
            return Err(Error::Unsupported(Feature::NestedFamily));
        }
        Ok(self.substitute(given, &seen, &arguments(seen.len()), 0))
    }

    /// `for<'a> T::Item<'a>: Bound` is stated as if the type declared it. This makes what it binds
    /// into the lifetimes `given`.
    pub(super) fn open_binder(&mut self, written: &Arguments<'a>, given: &[Region]) -> Arguments<'a>
        requires { 0 < length written.now.values }
        ensures { 0 < length result.values }
    {
        let (subject, mut values) = (self.without_binder(&written.values[0], given), Vec::new());
        for value in written.values.iter().skip(1) {
            values.push(self.without_binder(value, given));
        }

        values.insert(0, subject);
        Arguments {
            values,
            regions: replaced(&written.regions, &bound_regions(given.len()), given, 0),
            levels: written.levels.clone(),
        }
    }

    pub(crate) fn without_binder(&mut self, value: &Value<'a>, given: &[Region]) -> Value<'a> {
        if given.is_empty() {
            return value.clone();
        }
        self.substitute(value, &bound_regions(given.len()), given, 0)
    }

    fn match_arguments(&self, declared: &Value<'a>, actual: &Value<'a>, found: &mut Vec<Region>) {
        let mut walk = Preorder::new((declared, (actual, 0)));
        while let Some((declared, (actual, binders))) = walk.next() {
            let inner = actual.binders_inside(binders);
            match_regions(
                declared.regions(),
                &moved_regions(actual.regions(), inner, 0),
                found,
            );
            walk.enter_pairs(
                declared.children().as_slice(),
                actual.children_inside(binders).as_slice(),
            );
        }
    }
}

/// Whether it has a lifetime that an outer type takes, which an inner one's would hide.
fn has_an_argument(ty: &Value<'_>) -> bool {
    let mut parts = ty.within();
    while let Some(part) = parts.next() {
        if part
            .regions()
            .iter()
            .any(|it| matches!(it, Region::Argument(_)))
        {
            return true;
        }
    }
    false
}

fn match_regions(declared: &[Region], actual: &[Region], found: &mut Vec<Region>) {
    for (one, other) in declared.iter().zip(actual.iter()) {
        if let Region::Argument(index) = *one
            && let Some(region) = found.get_mut(index as usize)
        {
            *region = *other;
        }
    }
}

fn takes_no_type(family: FamilyRef<'_>) -> Result<bool, Error> {
    if family.type_count() > 0 {
        Ok(false)
    } else if family.parameters().is_empty() {
        Ok(true)
    } else {
        Err(Error::Unsupported(Feature::Family))
    }
}

pub(super) fn arguments(length: usize) -> Vec<Region> {
    let mut all = Vec::new();
    for index in 0..checked::to_u32(length) {
        all.push(Region::Argument(index));
    }
    all
}

/// An argument for each lifetime that a bound binds, if it leaves a type open at those, or its `Self` is a
/// generic associated type at one of them.
pub(super) fn lifetimes_taken(bound: BoundRef<'_>) -> Vec<Region> {
    if bound.has_types_by_lifetimes() {
        return arguments(bound.binds as usize);
    }
    if let Some(family) = bound.subject.only_child()
        && matches!(family.head(), Head::Apply(_))
        && family
            .lifetimes()
            .iter()
            .any(|it| matches!(it, Lifetime::HigherRanked { .. }))
    {
        return arguments(bound.binds as usize);
    }
    Vec::new()
}

/// The first lifetimes of the nearest binder.
fn bound_regions(length: usize) -> Vec<Region> {
    let mut all = Vec::new();
    for index in 0..checked::to_u32(length) {
        all.push(Region::Bound { depth: 0, index });
    }
    all
}

pub(super) fn replaced(
    regions: &[Region],
    old: &[Region],
    new: &[Region],
    inner: u32,
) -> Vec<Region> {
    let mut all = Vec::new();
    for region in regions {
        let mut found = *region;
        for (from, to) in old.iter().zip(new.iter()) {
            if under(*from, inner) == *region {
                found = under(*to, inner);
            }
        }
        all.push(found);
    }
    all
}

fn under(region: Region, binders: u32) -> Region {
    match region {
        Region::Bound { depth, index } => Region::Bound {
            depth: depth.saturating_add(binders),
            index,
        },
        other => other,
    }
}

pub(crate) fn then(path: &[u32], index: u32) -> Vec<u32>
    ensures { 0 < length result }
{
    let mut longer = path.to_vec();
    longer.push(index);
    longer
}
