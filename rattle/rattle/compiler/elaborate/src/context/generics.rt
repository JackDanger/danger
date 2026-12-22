// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The generics of a new item or body.

use crate::writer::Writer;
use base::Name;
use types::{Generics, Head, Item, ItemKind, Outlives, Parameter};

impl Writer {
    /// An item's generics, with unnamed lifetimes up to this count, and then more type parameters.
    pub fn generics(&mut self, item: &Item, lifetime_count: usize, more: Vec<Name>) -> Generics {
        let mut generics = self.extended(item, lifetime_count, more, item.generics().inherited());
        generics.set_levels(item.generics().levels_for_part(false));
        generics
    }

    /// An upcast has lifetimes of its own, so it needs no bound between its caller's.
    pub fn generics_of_upcast(&mut self, caller: &Item, lifetime_count: usize) -> Generics {
        let all = self.generics(caller, lifetime_count, Vec::new());
        let mut outlives = Vec::new();
        for &relation in all.outlives() {
            if let Outlives::Type(..) = relation {
                outlives.push(relation);
            }
        }

        let (lifetimes, parameters) = (all.lifetimes().to_vec(), all.parameters().to_vec());
        let mut generics = Generics::new(
            lifetimes,
            parameters,
            outlives,
            Vec::new(),
            all.inherited(),
        );
        generics.set_levels(caller.generics().levels_for_part(false));
        generics
    }

    pub fn extended(
        &mut self,
        item: &Item,
        lifetime_count: usize,
        more: Vec<Name>,
        inherited: u32,
    ) -> Generics {
        let old = item.generics();
        let mut lifetimes = Vec::with_capacity(lifetime_count.max(old.lifetimes().len()));
        for name in old.lifetimes() {
            lifetimes.push(name.clone());
        }
        while lifetimes.len() < lifetime_count.max(self.opened.lifetime_count) {
            lifetimes.push(Name::new(""));
        }

        let mut parameters = Vec::new();
        for parameter in old.parameters() {
            parameters.push(match parameter {
                Parameter::Witness(bound) => Parameter::Witness(self.copy(item.table(), *bound)),
                other => other.clone(),
            });
        }
        parameters.extend_from_slice(&self.opened.parameters);
        for name in more {
            parameters.push(Parameter::Type(name));
        }

        let mut outlives = Vec::new();
        for &relation in old.outlives() {
            if is_promise(item, relation) {
                continue;
            }
            outlives.push(match relation {
                Outlives::Type(ty, lifetime) => Outlives::Type(
                    self.copy(item.table(), ty),
                    lifetime,
                ),
                other => other,
            });
        }
        let mut generics = Generics::new(lifetimes, parameters, outlives, Vec::new(), inherited);
        generics.set_const_types(old.const_types().to_vec());
        generics
    }
}

/// Whether this is a family's bound on its own type, as in `type Of<'a>: 'a`. A constant in the family's
/// header takes its generics, but only the family may name a part of its witness.
fn is_promise(item: &Item, relation: Outlives) -> bool {
    let (table, generics) = (item.table(), item.generics());
    if let Outlives::Type(ty, _) = relation
        && matches!(item.kind(), ItemKind::Trait(_))
        && generics.inherited() > 0
        && table.has(ty)
        && let &[witness] = table.children_at(ty)
        && let Head::Parameter(index) = table.head_at(witness)
    {
        return index as usize + 1 == generics.parameters().len();
    }
    false
}
