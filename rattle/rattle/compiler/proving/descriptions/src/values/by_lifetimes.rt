// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Associated types that take lifetimes. Each has [`Region::Argument`] for them, and so has all that comes
//! from its bounds. A `Node::Given` around one of those gives the lifetimes.

use super::{Arguments, Node, Region, Value, Values};
use crate::Error;
use types::{FAMILY_TYPE, FamilyRef, Head, Lifetime, PartRef, TypeRef};

impl<'a> Values<'a> {
    /// Each family of a witness's trait, with its table.
    pub fn families_of(
        &mut self,
        witness: &Value<'a>,
    ) -> Result<Vec<(FamilyRef<'a>, Value<'a>)>, Error> {
        let of = self.trait_of(witness).ok_or(Error::NotDescribedYet)?;
        let mut found = Vec::new();
        for (index, part) in of.parts().into_iter().enumerate() {
            if let PartRef::Family(family) = part {
                found.push((if_described(family)?, self.part(witness, index)?));
            }
        }
        Ok(found)
    }

    pub fn is_family(&self, witness: &Value<'a>) -> bool {
        self.trait_of(witness)
            .is_some_and(|of| of.as_family().is_some())
    }

    pub(super) fn given(&mut self, value: &Value<'a>, regions: Vec<Region>) -> Value<'a> {
        let mut arguments = Arguments::none();
        arguments.regions = regions;
        arguments.values.push(value.clone());
        self.add(Node::Given(value.clone(), arguments))
    }

    /// In a type's declaration, this says what one of its witnesses' families is at a lifetime.
    pub fn add_applied(
        &mut self,
        witness: &Value<'a>,
        index: u32,
        region: Region,
        ty: &Value<'a>,
    ) -> Result<(), Error> {
        let of = self.trait_of(witness).ok_or(Error::NoPlace)?;
        let family = of.family(index).ok_or(Error::NoPlace)?;
        let table = self.add(Node::Bound(String::new(), family.as_trait(), Vec::new()));
        self.inner
            .push((table.clone(), FAMILY_TYPE as usize, ty.clone()));
        self.applied
            .push((witness.clone(), index as usize, region, table));
        Ok(())
    }

    pub(super) fn find_applied(
        &self,
        witness: &Value<'a>,
        index: usize,
        regions: &[Region],
    ) -> Option<Value<'a>> {
        for (owner, its_index, region, table) in &self.applied {
            if owner.is(witness)
                && *its_index == index
                && matches!(regions, [only] if only == region)
            {
                return Some(table.clone());
            }
        }
        None
    }

    /// A generic associated type of any witness, at this lifetime.
    pub fn applied_type(
        &mut self,
        witness: &Value<'a>,
        index: usize,
        region: Region,
    ) -> Result<Value<'a>, Error> {
        let regions = vec![region];
        let table = match self.find_applied(witness, index, &regions) {
            Some(table) => table,
            None => {
                let general = self.part(witness, index)?;
                self.given(&general, regions)
            }
        };
        self.part(&table, FAMILY_TYPE as usize)
    }

    pub fn value_of_binding(
        &mut self,
        binding: TypeRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Value<'a>, Error> {
        let (value, inside) = at.inside_binding(binding)?;
        self.evaluate(value, &inside)
    }
}

/// Refuses the forms of family that have no description.
pub fn if_described<'a>(found: FamilyRef<'a>) -> Result<FamilyRef<'a>, Error> {
    match found.get() {
        family if family.has_type() && family.parameters().len() > family.type_count() => Err(
            Error::NotDescribedYet,
        ),
        family
            if family.parameters().is_empty()
                || family.type_count() > 0 && family.lifetime_count() == 0 => Ok(found),
        _ => Err(Error::NotDescribedYet),
    }
}

impl<'a> Arguments<'a> {
    /// The type that it gives, and the arguments for that. Its lifetimes have to be different ones that
    /// its bound binds.
    pub(super) fn inside_binding(
        &self,
        binding: TypeRef<'a>,
    ) -> Result<(TypeRef<'a>, Arguments<'a>), Error> {
        let mut inside = self.clone();
        for lifetime in binding.lifetimes() {
            let region = self.region(*lifetime)?;
            if !matches!(lifetime, Lifetime::HigherRanked { depth: 0, .. })
                || inside.taken.contains(&region)
            {
                return Err(Error::NotDescribedYet);
            }
            inside.taken.push(region);
        }

        match binding.only_child() {
            Some(value) if !binding.lifetimes().is_empty() && self.has_an_argument(value) => Err(
                Error::NotDescribedYet,
            ),
            Some(value) if self.taken.is_empty() || self.taken == inside.taken => Ok((
                value, inside,
            )),
            _ => Err(Error::NotDescribedYet),
        }
    }

    /// Whether a type has a lifetime that an outer one takes, which a binding's would hide.
    fn has_an_argument(&self, ty: TypeRef<'a>) -> bool {
        let (mut written, mut given, mut regions) = (
            vec![ty],
            Vec::<&Value<'a>>::new(),
            Vec::<&Region>::new(),
        );
        while let Some(next) = written.pop() {
            for lifetime in next.lifetimes() {
                if let Lifetime::Declared(index) = *lifetime {
                    regions.extend(self.regions.get(index as usize));
                }
            }
            if let Head::Parameter(index) = next.head() {
                given.extend(self.values.get(index as usize));
            }
            written.extend(next.children());
        }

        while let Some(value) = given.pop() {
            if let Some((_, inner)) = value.as_added().spelled_out() {
                regions.extend(inner.regions.iter());
                given.extend(inner.values.iter());
            }
        }
        regions.iter().any(|it| matches!(it, Region::Argument(_)))
    }

    /// A family's or a hidden impl's, from those of the item that it is written in.
    pub fn with_arguments(mut self, count: usize) -> Arguments<'a> {
        for index in 0..count {
            self.regions.push(Region::Argument(index));
        }
        self
    }
}
