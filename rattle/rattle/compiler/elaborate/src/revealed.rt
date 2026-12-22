// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a function becomes once each returned `impl Trait` is its real type. Lowering and proofs take only that.

ghost { from Rattle.body.specs.Ranges use CanStart, IsInRange };
ghost { from RattleLemmas.Results use OnOk };

use crate::typed_body::Form;
use crate::{Elaborated, TypedBody};
use base::ItemId;
use body::{Function, Ranged};
use traits::Revealer;
use types::{Head, Item, Items, Lifetime, Ty, Unrevealed, real_count};

impl Elaborated {
    /// Whether it has a hidden type, its own or another function's.
    pub fn hides(&self, items: &Items) -> bool {
        self.bodies
            .iter()
            .any(|it| items.hides_in(it.1.function().table()))
            || self
                .items
                .iter()
                .any(|it| it.is_hidden() || items.hides_in(it.table()))
    }

    /// The same, outside its closures, which no constant runs.
    pub fn hides_outside_closures(&self, items: &Items) -> bool {
        for (id, body) in &self.bodies {
            if items.hides_in(body.function().table()) && self.closure_around(*id).is_none() {
                return true;
            }
        }
        false
    }

    /// What its own hidden types and their impls stand for. Each may still mention other functions'.
    pub fn aliases(&self, items: &Items) -> Option<Vec<Item>> {
        let mut all = Vec::new();
        for real in self.items.get(..real_count(&self.items))? {
            let ty = items.find(real.id())?;
            all.push(ty.alias_for(ty, real.table(), real.only_field()?)?);
            for (owner, witness) in items.witnesses_for(ty.id(), &self.real_witnesses) {
                let alias = ty.alias_for(items.find(owner)?, real.table(), witness)?;
                if !all.iter().any(|it: &Item| it.id() == alias.id()) {
                    all.push(alias);
                }
            }
        }
        Some(all)
    }

    /// All the items of each closure and `async` block that the aliases lead to.
    pub fn reached_by(&self, aliases: &[Item]) -> Vec<Item> {
        let (mut reached, mut pending) = (Vec::new(), Vec::new());
        for alias in aliases {
            add_mentions(alias, &mut pending);
        }
        while let Some(id) = pending.pop() {
            if let Some(closure) = self.closure_around(id)
                && !reached.iter().any(|it: &Item| it.id() == closure.id())
            {
                self.add_parts(closure, &mut reached, &mut pending);
            }
        }
        reached
    }

    /// Its own items that the revealer's have too become [`Self::exported`]. After an error it is of no use.
    pub fn reveal(&mut self, revealer: &Revealer<'_>) -> Result<(), Unrevealed> {
        for item in std::mem::replace(&mut self.items, Vec::new()) {
            match revealer.items().find(item.id()) {
                Some(known) if known.is_hidden() => {}
                Some(known) => self.exported.push(known.clone()),
                None => self.items.push(revealer.item(&item, Lifetime::Static)?),
            }
        }
        for (id, body) in std::mem::replace(&mut self.bodies, Vec::new()) {
            self.bodies.push((id, revealed(revealer, body)?));
        }
        self.real_witnesses.clear();
        Ok(())
    }

    /// Puts the exported items back among [`Self::items`], as proofs take them.
    pub fn list_exported(&mut self) {
        self.items.extend_from_slice(&self.exported);
    }

    /// The struct of the closure that one of its items is a part of. A pointer to a `dyn` has only its impl.
    fn closure_around(&self, id: ItemId) -> Option<&Item> {
        let part = self.items.iter().find(|it| it.id() == id)?;
        for item in &self.items {
            if is_within(part, item)
                && (item.is_dyn_call() || self.closures.iter().any(|it| it.0 == item.id()))
            {
                return Some(item);
            }
        }
        None
    }

    fn add_parts(&self, closure: &Item, parts: &mut Vec<Item>, mentions: &mut Vec<ItemId>) {
        for item in &self.items {
            if is_within(item, closure) {
                add_mentions(item, mentions);
                parts.push(item.clone());
            }
        }
    }
}

fn is_within(item: &Item, outer: &Item) -> bool {
    match item.path().as_str().strip_prefix(outer.path().as_str()) {
        Some(rest) => rest.is_empty() || rest.starts_with("::"),
        None => false,
    }
}

fn add_mentions(item: &Item, ids: &mut Vec<ItemId>) {
    let table = item.table();
    for index in 0..table.len() {
        if let Head::Named(id) | Head::Impl(id) = table.head_at(Ty::from_index(index)) {
            ids.push(id);
        }
    }
}

fn revealed(revealer: &Revealer<'_>, body: TypedBody) -> Result<TypedBody, Unrevealed> {
    if !revealer.items().hides_in(body.function().table()) {
        return Ok(body);
    }

    let table = revealer.table(body.function().table(), Lifetime::Inferred)?;
    match body.into_form() {
        Form::Function(old) => {
            let new = old.rewritten(&table);
            check(&new)?;
            Ok(TypedBody::of_function(new))
        }
        Form::Coroutine(old) => {
            let new = old.rewritten(&table).ok_or(Unrevealed::IllFormed)?;
            check(new.function())?;
            Ok(TypedBody::of_coroutine(new))
        }
    }
}

fn check(function: &Function) -> Result<(), Unrevealed>
    ensures { OnOk result (IsInRange function.now × CanStart function.now) }
{
    match Ranged::new(function) {
        Some(_) => Ok(()),
        None => Err(Unrevealed::IllFormed),
    }
}
