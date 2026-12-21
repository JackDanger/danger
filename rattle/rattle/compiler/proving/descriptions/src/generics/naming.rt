// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names the variables of bounds and associated types, by the rule of `drafts::Naming`.

ghost { from Rattle.descriptions.specs.Internal.Binders use Grows };

use super::Generics;
use crate::values::{Node, Value};
use drafts::Origin;
use types::{HeadRef, ParameterRef, TraitRef};

impl<'a> Generics<'a> {
    /// The name is reserved until the bound has its variables.
    pub(super) fn name_bound(
        &mut self,
        subject: &str,
        of: TraitRef<'a>,
        is_outermost: bool,
    ) -> String
        ensures { Grows self.old self.new }
    {
        let stem = format!("{subject}-{}", of.item().name());

        // If two traits are called `Shape`, only a bound in the header can be `T-Shape`.
        let number = if !is_outermost && self.item.has_namesake(of) {
            2
        } else {
            1
        };
        let name = if of.get().is_marker() {
            self.unused_name(drafts::numbered(&stem, number))
        } else {
            self.name_in_header(stem, number, self.origin(is_outermost))
        };
        self.reserved.push(name.clone());
        name
    }

    /// Of a bound in the parameter that comes next.
    fn origin(&self, is_outermost: bool) -> Origin {
        if !is_outermost {
            Origin::Reached
        } else if self.item.bound_by_own_trait() == Some(self.own.values.len()) {
            Origin::OwnTrait
        } else {
            Origin::Written
        }
    }

    /// For an associated type that is left open.
    pub(super) fn name_type(&mut self, stem: String) -> String
        ensures { Grows self.old self.new }
    {
        self.name_in_header(stem, 1, Origin::Reached)
    }

    /// A family's bounds each have their own members.
    pub(super) fn note_members(&mut self, name: &String, witness: &Value<'a>)
        ensures { Grows self.old self.new }
    {
        if self.family_name.is_none() {
            let first = self.values.first_route(witness);
            self.naming.set_record(name, first.id());
        }
    }

    /// `number` follows the stem unless the name was chosen. A header leaves out those with a prefix.
    fn name_in_header(&mut self, stem: String, number: usize, origin: Origin) -> String
        ensures { Grows self.old self.new }
    {
        if !self.prefix.is_empty() {
            return self.unused_name(drafts::numbered(&stem, number));
        }
        let name = match self.naming.chosen() {
            Some(chosen) => chosen,
            None => self.unused_name(drafts::numbered(&stem, number)),
        };
        self.naming.add(stem, name.clone(), origin);
        name
    }

    /// What the variables of a bound on this type are named after. A type parameter keeps its name.
    pub fn name_for(&self, ty: &Value<'a>) -> String {
        match ty.ungiven() {
            Node::Type(name) | Node::Family(name, _) => name.clone(),
            Node::Built(HeadRef::Named(it), _) if self.has_type_parameter(it.item().name()) =>
                format!("type-{}", it.item().name()),
            Node::Built(HeadRef::Named(it), _) => String::from(it.item().name()),
            _ => String::from("type"),
        }
    }

    fn has_type_parameter(&self, name: &str) -> bool {
        for parameter in self.item.parameters() {
            if matches!(parameter, ParameterRef::Type(other) if other == name) {
                return true;
            }
        }
        false
    }

    /// A second `T-From` is `T-From-2`.
    pub(super) fn unused_name(&self, stem: String) -> String {
        let stem = format!("{}{stem}", self.prefix);
        let (mut name, mut count) = (stem.clone(), 1usize);
        while self.binders.iter().any(|(other, _)| *other == name)
            || self.reserved.contains(&name)
            || self.naming.sets_aside(&name)
        {
            count = count.saturating_add(1);
            name = drafts::numbered(&stem, count);
        }
        name
    }
}
