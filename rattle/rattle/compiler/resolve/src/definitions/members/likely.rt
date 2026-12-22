// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods of traits in scope, where many have one name.

ghost { from Rattle.resolve.specs.Bodies use AreMethods };
ghost { from Rattle.resolve.specs.Scopes use Stays, items_of };
ghost { from Rattle.types.specs.Closure.Closed use IsClosed };

use crate::Method;
use crate::scope::Scope;
use base::{ItemId, SmallVec};
use types::{Head, Receiver};

impl<'a> Scope<'a> {
    pub(crate) fn has_crowd(&self, name: &str) -> bool {
        self.definitions().crowds.has(name) && !self.records_reads()
    }

    /// Like `add_trait_methods`, less those that can't hold of a type with one of the heads. It adds one if any is in scope, and one that takes a value.
    pub(crate) fn add_likely_methods(
        &mut self,
        own_trait: Option<ItemId>,
        name: &str,
        likely: (&[Head], &[ItemId]),
        methods: &mut SmallVec<Method<'a>>,
    )
        requires closed { IsClosed (items_of self.old) }
        requires methods { AreMethods (items_of self.old) methods.old }
        ensures keeps { Stays self.old self.new }
        ensures methods { AreMethods (items_of self.old) methods.new }
    {
        let definitions = self.definitions();
        let all = definitions.index().traits_with(ItemId::root(name));
        'likely: for position in definitions.crowds.positions(name, likely.0, likely.1) {
            if let Some(&id) = all.get(position) {
                self.add_method_of_trait(own_trait, id, name, methods);
            }
        }
        // A reference is made for these, so one has to be there.
        'by_value: for &position in definitions.crowds.by_value(name) {
            if methods.as_slice().iter().any(|it| takes_value(it)) {
                break;
            }
            if let Some(&id) = all.get(position) {
                self.add_method_of_trait(own_trait, id, name, methods);
            }
        }
        'any: for &id in all {
            if !methods.is_empty() {
                return;
            }
            self.add_method_of_trait(own_trait, id, name, methods);
        }
    }
}

fn takes_value(method: &Method<'_>) -> bool {
    method.signature.receiver() == Some(Receiver::Value)
}
