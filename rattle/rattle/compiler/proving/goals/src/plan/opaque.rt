// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which opaque types each goal mentions.
//!
//! A goal is for anything that those types may hide. But a type's own functions are proved at the hidden
//! parts that their author picks, which may depend on those of the other types that they mention.

use crate::{Instance, Plan, Planned, Use, at_levels, cycles};
use antt::Term;
use base::{ItemId, Name};
use statements::opaque_types_under;
use std::collections::{BTreeMap, BTreeSet};
use types::{Item, Level};

/// A future's type.
#[derive(Clone, Drop)]
pub struct Opaque {
    item: Item,
    /// With none, it has those of the definition that mentions it.
    levels: Vec<Level>,
}

impl Opaque {
    fn of(ty: types::ItemRef<'_>) -> Self {
        Opaque {
            item: ty.get().clone(),
            levels: Vec::new(),
        }
    }

    pub fn at(mut self, levels: Vec<Level>) -> Self {
        self.levels = levels;
        self
    }

    pub fn levels(&self) -> &[Level] {
        self.levels.as_slice()
    }

    pub fn id(&self) -> ItemId {
        self.item.id()
    }

    pub fn name(&self) -> String {
        statements::name_of(self.item.path())
    }

    /// The record of what it hides.
    pub fn hidden(&self) -> Term {
        at_levels(
            statements::Library::Contracts.cite(&self.item, "Hidden"),
            &self.levels,
        )
    }
}

/// One of the crate's opaque types, and the others that its functions mention.
#[derive(Drop)]
pub struct OwnOpaque {
    ty: Opaque,
    below: Vec<Opaque>,
}

impl<'a> Plan<'a> {
    pub fn opaque_type_of(&self, id: ItemId) -> Option<Opaque> {
        Some(Opaque::of(statements::opaque_type_of(self.closed.find(id)?)?.item()))
    }

    pub(crate) fn opaque_id_of(&self, id: ItemId) -> Option<ItemId> {
        Some(statements::opaque_type_of(self.closed.find(id)?)?.id())
    }

    /// The opaque types with no further levels that these uses mention.
    pub fn opaque_in(&self, uses: &[Use]) -> Vec<Opaque> {
        let mut found = Vec::new();
        for it in uses {
            let Some(item) = self.closed.find(it.id()) else {
                continue;
            };
            for opaque in opaque_types_under(self.summaries, item) {
                if self.level_count(opaque.id()) == 0 {
                    push_if_new(&mut found, Opaque::of(opaque.item()));
                }
            }
        }
        found
    }

    /// Those with further levels that a function uses, as its goals or this instance of it do.
    pub fn opaque_asked_by(&self, function: &Planned, linked: Option<Instance>) -> Vec<Opaque> {
        let mut found = Vec::new();
        for it in function.asked() {
            if statements::is_opaque(self.items, it.item)
                && let Some(item) = self.closed.find(it.item)
            {
                for (_, levels) in self.numbered(function, it.item, linked) {
                    push_if_new(&mut found, Opaque::of(item).at(levels));
                }
            }
        }
        found
    }

    /// The results of impls' methods that a function's own contract mentions.
    pub fn results_under(&self, function: ItemId) -> Vec<Opaque> {
        let mut found = Vec::new();
        if let Some(item) = self.closed.find(function) {
            let results = item.impl_results();
            for opaque in opaque_types_under(self.summaries, item) {
                if results.iter().any(|it| it.id() == opaque.id()) {
                    found.push(Opaque::of(opaque.item()));
                }
            }
        }
        found
    }

    fn all_opaque_in(&self, function: &Planned) -> Vec<Opaque> {
        let mut found = self.opaque_in(function.uses());
        for opaque in self.results_under(function.id) {
            push_if_new(&mut found, opaque);
        }
        found.append(&mut self.opaque_asked_by(function, None));
        found
    }

    /// The opaque types that a function's proof, or those of an opaque type's functions, may depend on.
    pub fn opaque_below(&self, id: ItemId) -> Vec<Opaque> {
        match (self.opaque_id_of(id), self.functions.get(&id)) {
            (Some(own), _) => match self.own_opaque.get(&own) {
                Some(own) => own.below.clone(),
                None => Vec::new(),
            },
            (None, Some(function)) => self.all_opaque_in(function),
            (None, None) => Vec::new(),
        }
    }

    /// `⦃X-Hidden⦄ .. → ty`, which binds no variable.
    pub fn for_any(&self, opaque: &[Opaque], mut ty: Term) -> Term {
        for it in opaque.iter().rev() {
            ty = Term::InstancePi(Name::new(""), Box::new(it.hidden()), Box::new(ty));
        }
        ty
    }

    /// The opaque types among these, each after those in its pick. The error is one in a cycle.
    pub fn opaque_in_order(&self, declared: &BTreeSet<ItemId>) -> Result<Vec<Opaque>, Opaque> {
        let mut mentions: BTreeMap<ItemId, Vec<ItemId>> = BTreeMap::new();
        for id in self.own_opaque.keys() {
            let below = self.opaque_below(*id);
            mentions.insert(*id, below.iter().map(|it| it.id()).collect());
        }

        let mut order = Vec::new();
        for cycle in &cycles::in_order(&mentions) {
            // The others are those of the crates below.
            for own in cycle.iter().filter_map(|id| self.own_opaque.get(id)) {
                if !declared.contains(&own.ty.id()) {
                    continue;
                }
                if cycle.len() > 1 {
                    return Err(own.ty.clone());
                }
                order.push(own.ty.clone());
            }
        }
        Ok(order)
    }

    pub(crate) fn find_own_opaque(&self, functions: &[Planned]) -> BTreeMap<ItemId, OwnOpaque> {
        let mut found: BTreeMap<ItemId, OwnOpaque> = BTreeMap::new();
        for function in functions {
            let Some(ty) = self.opaque_type_of(function.id) else {
                continue;
            };

            let id = ty.id();
            let mut own = found.remove(&id).unwrap_or(OwnOpaque {
                ty,
                below: Vec::new(),
            });
            for other in self.all_opaque_in(function) {
                if other.id() != id {
                    push_if_new(&mut own.below, other);
                }
            }
            found.insert(id, own);
        }
        found
    }
}

pub fn push_if_new(all: &mut Vec<Opaque>, opaque: Opaque) {
    let is_same = |it: &Opaque| it.id() == opaque.id() && it.levels == opaque.levels;
    if !all.iter().any(is_same) {
        all.push(opaque);
    }
}
