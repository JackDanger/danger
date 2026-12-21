// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type that takes lifetimes lasts while those and its trait's arguments do.

use super::Components;
use crate::Error;
use crate::scope::{Form, Region, Scope, Sort, Value};

impl<'a> Scope<'a> {
    /// Each gets its trait's arguments' lifetime, or `'static` if they have none. If they have several, it gets none.
    pub(super) fn add_lives_of_families(&mut self) -> Result<(), Error> {
        for variable in self.slots_of(Sort::ByLifetimes) {
            let owner = self.owner_on(&variable.path)?;
            if let Some(all) = &self
                .lives_of_bound(&owner)
                .or(self.lives_with_families(&owner))
                && all.len() <= 1
            {
                let life = all.first().copied().unwrap_or(Region::Static);
                self.lives.families.push((variable.index, life));
            }
        }

        for hidden in self.slots_of(Sort::HiddenLifetime) {
            if let Some(life) = self.life_of_subject(&hidden.path)? {
                self.lives.related.push((life, Region::Slot(hidden.index)));
            }
        }
        Ok(())
    }

    /// The last bound that a path leads through, apart from families.
    fn owner_on(&mut self, path: &[u32]) -> Result<Value<'a>, Error> {
        let [first, rest @ ..] = path else {
            return Err(Error::BoundsOutOfOrder);
        };
        let mut part = self.own.value(*first as usize)?;
        let mut owner = part.clone();
        for index in rest {
            part = self.part(&part, *index)?;
            if matches!(part.form(), Form::Assumed(_)) && !self.is_family(&part) {
                owner = part.clone();
            }
        }
        Ok(owner)
    }

    /// For a bound on such a type that is for all of its lifetimes.
    fn life_of_subject(&mut self, path: &[u32]) -> Result<Option<Region>, Error> {
        let witness = self.owner_on(path)?;
        if witness.given().is_empty() || !witness.is_among(&self.lives.with_families) {
            return Ok(None);
        }
        Ok(match self.part(&witness, 0)?.form() {
            Form::Variable(slot) => self.life_of_family(slot.index),
            _ => None,
        })
    }

    pub(crate) fn life_of_family(&self, variable: usize) -> Option<Region> {
        Some(self.lives.families.iter().find(|it| it.0 == variable)?.1)
    }

    /// Like `lives_of_bound`, for a bound that mentions such a type or is for all lifetimes.
    pub(crate) fn lives_with_families(&self, witness: &Value<'a>) -> Option<Vec<Region>> {
        let mut found = Components::of_bound(witness);
        if !witness.is_among(&self.lives.with_families)
            || found.variables.is_empty() && found.others.is_empty()
            || found
                .variables
                .iter()
                .any(|it| self.lives.of(*it).is_none())
            || found
                .others
                .iter()
                .any(|it| self.life_of_family(*it).is_none())
        {
            return None;
        }

        found.regions.append(&mut found.given);
        let mut all = self.lives_in(&found, true);
        for (variable, life) in &self.lives.families {
            if found.others.contains(variable) && *life != Region::Static && !all.contains(life) {
                all.push(*life);
            }
        }
        Some(all)
    }
}
