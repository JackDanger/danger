// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which constants and statics have a value that proofs know.

use crate::Contracts;
use crate::constants::expressions::constants_in;
use crate::headers::confinement::add_impls;
use antt::Term;
use base::{ItemId, Name};
use codegen::{Named, Unit};
use elaborate::Elaborated;
use goals::Values;
use mir::{Constant, Declaration, PackedDeclaration};
use statements::{Scope, Summaries};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use types::{ClosedItems, ItemRef, KindRef, TypeRef};

/// What the compiler computed of one crate.
#[derive(Drop)]
pub struct Computed {
    /// With one for each constant, whether or not the program has it.
    statics: Vec<Named<PackedDeclaration>>,
    built: Vec<Elaborated>,
    /// What the MIR of each function and static names.
    mentions: BTreeMap<ItemId, Vec<ItemId>>,
    impls: BTreeMap<ItemId, PackedDeclaration>,
    /// The codegen interfaces that the values were computed with.
    pub interfaces: Vec<Arc<Unit>>,
}

impl Computed {
    /// `built` has the constants that each use builds anew, each with a static that would hold its value.
    #[never_panics]
    pub fn new(mir: &Unit, built: Vec<(Elaborated, PackedDeclaration)>) -> Self {
        let (mut computed, mut values) = (Computed::none(), BTreeMap::new());
        computed.statics = statics_in(mir);
        add_impls(mir, &mut computed.impls);
        for (elaborated, value) in built {
            if let Some((id, _)) = elaborated.bodies().first() {
                values.insert(*id, value);
            }
            computed.built.push(elaborated);
        }

        for it in mir.declarations() {
            if let Declaration::Static(declaration) = it.item().get() {
                let mut named = Vec::new();
                goals::in_static(declaration, &mut named);
                computed.mentions.insert(it.id(), named);
            }
        }
        for function in mir.functions() {
            let (id, mut named) = (function.id(), Vec::new());
            goals::in_function(function.item().get(), &mut named);
            computed.mentions.insert(id, named);
            if let Some(value) = values.remove(&id) {
                let name = Name::new(&format!("{}::constant-value", function.name().as_str()));
                computed
                    .statics
                    .push(Named::new(lower::value_id(id), name, value));
            }
        }
        computed
    }

    #[never_panics]
    pub fn none() -> Self {
        Computed {
            statics: Vec::new(),
            built: Vec::new(),
            mentions: BTreeMap::new(),
            impls: BTreeMap::new(),
            interfaces: Vec::new(),
        }
    }

    #[never_panics]
    pub(crate) fn named_by(&self, function: ItemId) -> Option<&Vec<ItemId>> {
        self.mentions.get(&function)
    }

    #[never_panics]
    pub(crate) fn find_impl(&self, id: ItemId) -> Option<&PackedDeclaration> {
        self.impls.get(&id)
    }

    /// Those of its statics that have these ids, in their order.
    #[never_panics]
    pub(crate) fn statics_among(&self, ids: &BTreeSet<ItemId>) -> Vec<Named<PackedDeclaration>> {
        let mut found: Vec<Named<PackedDeclaration>> = Vec::new();
        for it in &self.statics {
            if ids.contains(&it.id()) {
                found.push(it.clone());
            }
        }
        found.sort_by_key(|it| it.id());
        found
    }

    #[never_panics]
    pub(super) fn mentioned(&self) -> BTreeSet<ItemId> {
        let mut all = BTreeSet::new();
        for named in self.mentions.values() {
            all.extend(named.iter().copied());
        }
        all
    }

    /// The constants that name an unconfined function, even through a static. A pointer or a table holds its
    /// permissions.
    #[never_panics]
    pub(super) fn unconfined(
        &self,
        items: ClosedItems<'_>,
        summaries: &Summaries,
    ) -> BTreeSet<ItemId> {
        let (mut pending, mut users) = (Vec::new(), BTreeMap::new());
        let statics: BTreeSet<ItemId> = BTreeSet::from_iter(self.statics.iter().map(|it| it.id()));
        for (id, named) in self.mentions.iter() {
            if !statics.contains(id) && !self.is_own_constant(items, *id) {
                continue;
            }
            for other in named {
                add_user(&mut users, *other, *id);

                // A closure's function isn't an item yet, and is as unconfined as its crate.
                let is_of_closure = self.mentions.contains_key(other)
                    && !statics.contains(other)
                    && items.find(*other).is_none();
                if is_of_closure
                    || !self.is_own_constant(items, *other)
                        && is_unconfined(items, summaries, *other)
                {
                    pending.push(*id);
                }
            }
        }
        with_users(pending, users)
    }

    #[never_panics]
    fn is_own_constant(&self, items: ClosedItems<'_>, id: ItemId) -> bool {
        self.mentions.contains_key(&id)
            && items
                .find(id)
                .is_some_and(|it| it.get().constant().is_some())
    }

    /// Every static that one of its values may be in, or point to.
    #[never_panics]
    pub(crate) fn with_those_of(&self, below: &[Contracts]) -> BTreeMap<ItemId, PackedDeclaration> {
        let mut all = BTreeMap::new();
        for contracts in below {
            for it in contracts.declarations().declarations() {
                if is_static(it.item()) {
                    all.insert(it.id(), it.item().clone());
                }
            }
        }
        for it in &self.statics {
            all.insert(it.id(), it.item().clone());
        }
        all
    }

    /// A constant that each use builds may get another value than was computed, unless a proof shows it.
    #[never_panics]
    pub(super) fn forget_unproved(
        &self,
        valued: &BTreeSet<ItemId>,
        statics: &mut BTreeMap<ItemId, PackedDeclaration>,
    ) {
        for elaborated in &self.built {
            if let Some((id, _)) = elaborated.bodies().first()
                && !valued.contains(id)
            {
                statics.remove(&lower::value_id(*id));
            }
        }
    }

    /// Those of them whose value is its type's first variant, as `None` is.
    #[never_panics]
    pub(super) fn first_variants(&self, below: &[Contracts]) -> BTreeSet<ItemId> {
        let mut found = BTreeSet::new();
        for (id, mir) in self.with_those_of(below).iter() {
            if let Declaration::Static(it) = mir.get()
                && matches!(it.initial, Constant::Aggregate(_, 0, _))
            {
                found.insert(*id);
            }
        }
        found
    }

    /// The model of each of these items that has a value. `described` has the crate's types with an
    /// `impl Model`.
    #[never_panics]
    pub(super) fn models(
        &self,
        values: Values<'_>,
        own: &[ItemId],
        described: &[ItemId],
    ) -> BTreeMap<ItemId, Term> {
        let mut models = BTreeMap::new();
        for id in own {
            if let Some(item) = values.items.find(*id)
                && statements::can_state_value(item)
                && let Some(model) = plain_model(values, item)
            {
                models.insert(*id, model);
            }
        }
        self.keep_expressions(values, described, &mut models);
        models
    }

    /// A constant that is built is proved by computing its expression, from the constants in that.
    #[never_panics]
    fn keep_expressions(
        &self,
        values: Values<'_>,
        described: &[ItemId],
        models: &mut BTreeMap<ItemId, Term>,
    ) {
        let (mut unknown, mut users) = (Vec::new(), BTreeMap::new());
        for elaborated in &self.built {
            let Some((id, body)) = elaborated.bodies().first() else {
                continue;
            };
            let Some(used) = constants_in(
                values.items,
                values.summaries,
                *id,
                body.ranged(),
                described,
            ) else {
                unknown.push(*id);
                continue;
            };

            for other in used {
                if models.contains_key(&other) {
                    add_user(&mut users, other, *id);
                } else if !has_foreign_value(values, *id, other) {
                    unknown.push(*id);
                }
            }
        }

        for id in &with_users(unknown, users) {
            models.remove(id);
        }
    }
}

#[never_panics]
pub(crate) fn add_user(users: &mut BTreeMap<ItemId, Vec<ItemId>>, used: ItemId, user: ItemId) {
    let mut all = users.remove(&used).unwrap_or_default();
    all.push(user);
    users.insert(used, all);
}

/// These items, and all that use one, however indirectly.
#[never_panics]
pub(crate) fn with_users(
    mut pending: Vec<ItemId>,
    mut users: BTreeMap<ItemId, Vec<ItemId>>,
) -> BTreeSet<ItemId> {
    let mut all = BTreeSet::new();
    while let Some(id) = pending.pop() {
        all.insert(id);
        pending.append(&mut users.remove(&id).unwrap_or_default());
    }
    all
}

#[never_panics]
fn is_unconfined(items: ClosedItems<'_>, summaries: &Summaries, id: ItemId) -> bool {
    let functions: Vec<ItemId> = match items.find(id).map(|it| it.kind()) {
        Some(KindRef::Impl(it)) => it.methods().iter().map(|method| method.id()).collect(),
        _ => vec![id],
    };
    functions.iter().any(|it| {
        summaries
            .find(*it)
            .is_some_and(|summary| summary.is_unconfined)
    })
}

#[never_panics]
fn plain_model(values: Values<'_>, item: ItemRef<'_>) -> Option<Term> {
    let ((held_in, written), mut scope) = (held_value(item)?, Scope::new(item).ok()?);
    let own = scope.own();
    let ty = scope.evaluate(written, &own).ok()?;
    values.model_as(&mut scope, ty, held_in, &values.value_in(held_in)?)
}

#[never_panics]
pub(crate) fn statics_in(mir: &Unit) -> Vec<Named<PackedDeclaration>> {
    let mut found = Vec::new();
    for it in mir.declarations() {
        if is_static(it.item()) {
            found.push(it.clone());
        }
    }
    found
}

#[never_panics]
pub(crate) fn is_static(declaration: &PackedDeclaration) -> bool {
    matches!(declaration.get(), Declaration::Static(_))
}

/// For a static or a constant's function, the static with its value, and its type.
#[never_panics]
pub(super) fn held_value<'a>(item: ItemRef<'a>) -> Option<(ItemId, TypeRef<'a>)> {
    match item.kind() {
        KindRef::Static(ty) => Some((item.id(), ty)),
        KindRef::Function(it)
            if item.get().constant().is_some() && item.as_trait_constant().is_none() => Some((
            lower::value_id(item.id()),
            it.signature().output,
        )),
        _ => None,
    }
}

/// Adds a static, and those that it leads to.
#[never_panics]
pub(super) fn add_reached(
    statics: &BTreeMap<ItemId, PackedDeclaration>,
    first: ItemId,
    reached: &mut BTreeSet<ItemId>,
) {
    let mut pending = vec![first];
    while let Some(id) = pending.pop() {
        if let Some(Declaration::Static(it)) = statics.get(&id).map(|it| it.get())
            && reached.insert(id)
        {
            goals::in_static(it, &mut pending);
        }
    }
}

#[never_panics]
fn has_foreign_value(values: Values<'_>, user: ItemId, constant: ItemId) -> bool {
    let krate_of = |id: ItemId| values.items.find(id).map(|it| it.krate());
    krate_of(user) != krate_of(constant) && values.statics.contains_key(&lower::value_id(constant))
}
