// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type that takes lifetimes lasts while those and its trait's arguments do.

use crate::generics::lives::with_witness;
use crate::generics::Generics;
use crate::values::{Node, Region, Value};

impl<'a> Generics<'a> {
    /// Each gets its trait's arguments' lifetime, or `'static` if they have none. If they have several, it gets none.
    pub(super) fn add_lives_of_families(&mut self) {
        for (name, owner) in self.lives.owners.clone() {
            if !self.is_plain_type(&name)
                && let Some(mut all) = self
                    .lives_of_bound(&owner)
                    .or(self.lives_with_families(&owner))
                && all.len() <= 1
            {
                self.lives
                    .families
                    .push((name, all.pop().unwrap_or(Region::Static)));
            }
        }

        for (subject, witness, hidden) in self.lives.of_witnesses.clone() {
            if with_witness(&self.lives.with_families, &witness).is_some_and(
                |it| it.is_by_lifetimes,
            )
                && let Some(life) = self.life_of_subject(&subject)
            {
                self.lives.related.push((life, hidden));
            }
        }
    }

    fn life_of_subject(&self, subject: &Value<'a>) -> Option<Region> {
        let ty = match subject.as_added() {
            Node::Given(inner, _) => inner,
            _ => subject,
        };
        match ty.as_added() {
            Node::Type(name) => self.life_of_family(name),
            _ => None,
        }
    }

    pub(super) fn life_of_family(&self, variable: &String) -> Option<Region> {
        Some(
            self.lives
                .families
                .iter()
                .find(|it| it.0 == *variable)?
                .1
                .clone(),
        )
    }

    /// Like `lives_of_bound`, for a bound that mentions such a type or is for all lifetimes.
    pub(super) fn lives_with_families(&self, witness: &Value<'a>) -> Option<Vec<Region>> {
        let at = &with_witness(&self.lives.with_families, witness)?.at;
        let mut found = self.components(&at.regions, &at.values);
        if found.variables.is_empty() && found.others.is_empty()
            || found.variables.iter().any(|it| !self.lives.has(it))
            || found
                .others
                .iter()
                .any(|it| self.life_of_family(it).is_none())
        {
            return None;
        }

        found.regions.append(&mut found.given);
        let mut all = self.lives_in(&found, true);
        for (variable, life) in &self.lives.families {
            if found.others.contains(variable) && *life != Region::Static && !all.contains(life) {
                all.push(life.clone());
            }
        }
        Some(all)
    }
}
