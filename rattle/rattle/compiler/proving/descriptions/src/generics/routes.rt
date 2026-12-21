// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bounds that reach one trait by two routes. The later route's methods have to meet the first's members,
//! and nothing is assumed of its own. An impl can be the first route, as `may_use_impls` says.

ghost { from Rattle.descriptions.specs.Internal.Binders use Grows };

use super::Generics;
use crate::Error;
use crate::values::{Arguments, Node, Value, Values};
use base::ItemId;
use types::{BoundRef, HeadRef, TraitRef};

#[derive(Drop)]
pub(super) struct Route<'a> {
    /// The nearest trait that shares its members, among the bound's own and those that led to it.
    pub(super) reason: ItemId,
    pub(super) group: Option<u64>,
    pub(super) known: Option<usize>,
    pub(super) of: TraitRef<'a>,
    pub(super) at: Arguments<'a>,
    pub(super) witness: Value<'a>,
}

impl<'a> Generics<'a> {
    /// Gives the witness of an earlier route to the same bound.
    pub(super) fn add_route(&mut self, route: Route<'a>) -> Result<Option<Value<'a>>, Error>
        ensures { Grows self.old self.new }
    {
        for earlier in self.routes.iter().skip(self.first_shared) {
            if earlier.reason == route.reason
                && earlier.group == route.group
                && is_same_bound(&mut self.values, earlier, &route)?
            {
                let first = self.values.first_route(&earlier.witness);
                self.values
                    .shared
                    .push((route.witness.clone(), first.clone()));
                return Ok(Some(first));
            }
        }

        let found = self.values.impl_as_first_route(&route)?;
        if let Some(first) = &found {
            self.values
                .shared
                .push((route.witness.clone(), first.clone()));
        }
        self.routes.push(route);
        Ok(found)
    }
}

fn are_same_arguments<'a>(values: &Values<'a>, one: &Arguments<'a>, other: &Arguments<'a>) -> bool {
    for (this, that) in one.values.iter().zip(other.values.iter()) {
        if !values.is_same_type(this, that) {
            return false;
        }
    }
    one.levels == other.levels
}

fn is_same_bound<'a>(
    values: &mut Values<'a>,
    one: &Route<'a>,
    other: &Route<'a>,
) -> Result<bool, Error> {
    if one.of.id() != other.of.id() || !are_same_arguments(values, &one.at, &other.at) {
        return Ok(false);
    }

    let (these, those) = (
        values.passed_parts(&one.witness)?,
        values.passed_parts(&other.witness)?,
    );
    for (this, that) in these.iter().zip(those.iter()) {
        if !values.is_marker(this)
            && !values.is_same_type(&values.first_route(this), &values.first_route(that))
        {
            return Ok(false);
        }
    }
    Ok(true)
}

impl<'a> Values<'a> {
    /// Adds the impl for a part of the trait `of` to `known`, if it is known. `outer` is that of the whole.
    pub(super) fn known_part(
        &mut self,
        outer: Option<usize>,
        of: TraitRef<'a>,
        index: usize,
        bound: BoundRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Option<usize>, Error> {
        let position = self.known.len();
        if let Some(whole) = &self.known_at(outer)
            && matches!(self.node(whole), Node::Built(HeadRef::Impl(_), _))
        {
            let part = self.part(whole, index)?;
            self.known.push(part);
            return Ok(Some(position));
        }

        let (subject, wanted) = self.first_and_arguments(bound.ty, bound.subject, at)?;
        let Node::Built(head, _) = &self.node(&subject) else {
            return Ok(None);
        };
        for it in of.impls_for_condition(index, head.get()) {
            let own = self.arguments_of(it.bound.ty, &Arguments::none())?;
            if wanted.regions.is_empty() && are_same_arguments(self, &own, &wanted) {
                let found = self.add(Node::Built(
                    HeadRef::Impl(it.implementation),
                    Arguments::none(),
                ));
                self.known.push(found);
                return Ok(Some(position));
            }
        }
        Ok(None)
    }

    fn known_at(&self, position: Option<usize>) -> Option<Value<'a>> {
        self.known.get(position?).cloned()
    }

    /// An impl's members have its parts' in their type, so none of those can be assumed.
    fn impl_as_first_route(&mut self, route: &Route<'a>) -> Result<Option<Value<'a>>, Error> {
        let Some(found) = self.known_at(route.known) else {
            return Ok(None);
        };
        for part in &self.passed_parts(&route.witness)? {
            let first = self.node(&self.first_route(part));
            if !self.is_marker(part)
                && !matches!(&first, Node::Built(HeadRef::Impl(_), _) | Node::BuiltIn(..))
            {
                return Ok(None);
            }
        }
        Ok(Some(found))
    }

    pub fn first_route(&self, witness: &Value<'a>) -> Value<'a> {
        for (later, first) in &self.shared {
            if later.is(witness) {
                return first.clone();
            }
        }
        witness.clone()
    }

    pub fn is_later_route(&self, witness: &Value<'a>) -> bool {
        !self.first_route(witness).is(witness)
    }
}
