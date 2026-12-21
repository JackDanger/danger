// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Replacing some of the definitions, where no other header can depend on what differs.
//!
//! A header never depends on a function outside a trait, or on a type's fields beyond what is inferred
//! from them. Nor does it depend on a name or an item that wasn't there, since it had no error.

ghost { from Rattle.resolve.specs.Terms use HasItem };
ghost { from RattleLemmas.Options use OnSome };

use crate::definitions::Home;
use crate::inferred::find_endless;
use crate::interface::{homes_of_impl, public_part, push_mentions};
use crate::macros::known::KnownMacro;
use crate::names::{Binding, NAMESPACES, Names, Namespace, Target};
use crate::terms::trait_of;
use crate::update::changes::{is_same, subject_of_impl};
use crate::update::dependents::Dependents;
use crate::{Changes, Definitions, Error};
use base::ItemId;
use expansion::Writers;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use traits::Impls;
use types::{Item, ItemKind, Items, Owner, Visibility};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Place {
    File,
    /// No other file can see the private names among those that are unbound.
    LeafFile,
    /// In the dependencies.
    Below,
}

/// Whatever changes is both taken out and put in.
#[derive(Drop)]
pub(super) struct Difference {
    pub(super) removed: Vec<ItemId>,
    pub(super) added: Vec<(Item, Option<Home>)>,
    pub(super) unbound: Vec<Binding>,
    pub(super) bound: Vec<Binding>,
    /// The dependencies' macros that have other rules.
    pub(super) macros: Vec<(ItemId, Arc<KnownMacro>)>,
}

impl Difference {
    pub(super) fn new() -> Self {
        Difference {
            removed: Vec::new(),
            added: Vec::new(),
            unbound: Vec::new(),
            bound: Vec::new(),
            macros: Vec::new(),
        }
    }

    /// Returns the difference that undoes it.
    pub(super) fn swap(self, definitions: &mut Definitions) -> Difference {
        let Difference {
            removed,
            added,
            unbound,
            bound,
            macros,
        } = self;
        let mut inverse = Difference::new();

        for id in removed {
            if let Some(old) = definitions.remove(id) {
                inverse.added.push(old);
            }
        }
        for (item, home) in added {
            inverse.removed.push(item.id());
            definitions.insert(item, home);
        }

        for binding in unbound {
            definitions.names_mut().remove(&binding);
            inverse.bound.push(binding);
        }
        for binding in bound {
            definitions.names_mut().bind(binding.clone());
            inverse.unbound.push(binding);
        }

        for (id, new) in macros {
            if let Some(old) = definitions.macros.insert(id, new) {
                inverse.macros.push((id, old));
            }
        }
        inverse
    }

    /// Changes nothing and returns `None` if another header might come out differently.
    pub(super) fn apply(self, definitions: &mut Definitions, place: Place) -> Option<Changes> {
        let is_harmless = self.has_harmless_names(definitions, place == Place::LeafFile)
            && self.has_harmless_items(definitions)
            && self.macros.is_empty();
        if !is_harmless && !(place == Place::Below && self.may_be_unread(definitions)) {
            return None;
        }

        let mut changes = Changes::to(definitions);
        let mut pending = self.note_items(definitions.items(), &mut changes)?;
        if !is_harmless {
            pending.extend(self.unbound.iter().map(|it| it.target.id()));
        }
        for &(id, _) in &self.macros {
            changes.add(id);
            changes.show_with(id);
        }
        let unbinds_trait = note_names(definitions.items(), &self.unbound, &mut changes);
        let (impls, new) = (self.added_impls(), self.new_ids(definitions.items()));
        let inverse = self.swap(definitions);
        let may_spread = !pending.is_empty();
        let dependents = Dependents::after_adding(definitions, &inverse.removed, new);
        changes.spread_to(definitions, pending, dependents);
        let binds_trait = note_names(definitions.items(), &inverse.unbound, &mut changes);
        if (may_spread && may_have_new_cycle(definitions, &inverse, &changes))
            || (!is_harmless && changes.reaches_headers(definitions))
        {
            let _undone = inverse.swap(definitions);
            return None;
        }

        note_writers(definitions, &inverse);
        if may_spread {
            note_footprints(definitions, &mut changes);
        }
        note_impls(definitions.items(), &impls, &mut changes);
        changes.old_impls = inverse.added_impls();
        for item in inverse.added_impls() {
            show_impl(definitions.items(), &item, &mut changes);
        }
        if unbinds_trait || binds_trait {
            definitions.reindex_named_traits();
        }
        Some(changes)
    }

    fn has_harmless_names(&self, definitions: &Definitions, is_leaf: bool) -> bool {
        self.can_bind_all(definitions.names())
            && self
                .unbound
                .iter()
                .all(|it| can_unbind(definitions, it, is_leaf))
    }

    fn can_bind_all(&self, names: &Names) -> bool {
        have_own_keys(names, &self.bound) && self.bound.iter().all(|it| can_bind(names, it))
    }

    fn has_harmless_items(&self, definitions: &Definitions) -> bool {
        let (items, mut kept) = (definitions.items(), HashSet::new());
        for (new, _) in &self.added {
            kept.insert(new.id());
            let is_harmless = match items.find(new.id()) {
                Some(old) => can_replace(old, new),
                None => can_add(items, new) && !definitions.paths.collides(new),
            };
            if !is_harmless || new.lang().is_some() {
                return false;
            }
        }
        self.removed
            .iter()
            .all(|id| kept.contains(id) || can_remove(definitions, *id))
    }

    /// Whether only a header that looked these up, or that mentions them, could depend on them.
    fn may_be_unread(&self, definitions: &Definitions) -> bool {
        let (items, names, forms) = (definitions.items(), definitions.names(), &definitions.forms);
        let can_be_added = |new: &Item| match items.find(new.id()) {
            Some(old) => old.path() == new.path() && are_of_a_kind(old, new),
            None => !definitions.paths.collides(new),
        };
        self.can_bind_all(names)
            && self.unbound.iter().all(|it| is_only_looked_up(names, it))
            && !self.unbound.iter().any(|it| forms.mention(it.target.id()))
            && !self.removed.iter().any(|id| forms.mention(*id))
            && self
                .added
                .iter()
                .all(|it| is_ordinary(&it.0) && can_be_added(&it.0))
            && self.removed.iter().all(
                |id| matches!(items.find(*id), Some(it) if self.can_take_out(it)),
            )
    }

    /// The solver's index keeps what an impl's bounds have added for its trait.
    fn can_take_out(&self, old: &Item) -> bool {
        let new = self.added.iter().find(|it| it.0.id() == old.id());
        let kept = Impls::entries_of(new.map(|it| &it.0).cloned().as_slice());
        is_ordinary(old)
            && Impls::entries_of(std::slice::from_ref(old))
                .iter()
                .all(|it| it.1 == old.id() || kept.contains(it))
    }

    /// Returns the changed items that others may mention. `items` is as it was before.
    fn note_items(&self, items: &Items, changes: &mut Changes) -> Option<Vec<ItemId>> {
        let mut pending = Vec::new();
        for (new, _) in &self.added {
            changes.note_if_of_trait(Some(new), items.find(new.id()));
        }

        let mut kept = HashSet::new();
        for (new, home) in &self.added {
            kept.insert(new.id());
            note_item(items, new, *home, changes, &mut pending);
        }
        for &id in &self.removed {
            if !kept.contains(&id) {
                changes.push_item(items.find(id)?, &mut pending);
                changes.show_with(id);
            }
        }

        pending.retain(|id| matches!(items.find(*id), Some(item) if !is_plain(items, item)));
        Some(pending)
    }

    fn new_ids(&self, items: &Items) -> HashSet<ItemId> {
        let mut new = HashSet::new();
        for (item, _) in &self.added {
            if items.find(item.id()).is_none() {
                new.insert(item.id());
            }
        }
        new
    }

    fn added_impls(&self) -> Vec<Item> {
        let mut impls = Vec::new();
        for (item, _) in &self.added {
            if matches!(item.kind(), ItemKind::Impl(_)) {
                impls.push(item.clone());
            }
        }
        impls
    }
}

/// Those of `these` that `those` lacks.
pub(super) fn missing_bindings(these: &[Binding], those: &[Binding]) -> Vec<Binding> {
    if these == those {
        return Vec::new();
    }
    // A module may have several `_`s.
    let (mut by_name, mut unnamed) = (HashMap::with_capacity(those.len()), Vec::new());
    for binding in those {
        if binding.name.as_str() == "_" {
            unnamed.push(binding);
        } else {
            by_name.insert((binding.key(), binding.namespace), binding);
        }
    }

    let mut missing = Vec::new();
    for binding in these {
        let named = by_name.get(&(binding.key(), binding.namespace));
        if named != Some(&binding) && !unnamed.contains(&binding) {
            missing.push(binding.clone());
        }
    }
    missing
}

fn have_own_keys(names: &Names, bindings: &[Binding]) -> bool {
    let mut earlier = Names::new(names.root());
    for binding in bindings {
        if names.collides(binding) || earlier.collides(binding) {
            return false;
        }
        earlier.bind(binding.clone());
    }
    true
}

/// The name has to have meant nothing in either namespace, unless a variant is being renumbered.
fn can_bind(names: &Names, binding: &Binding) -> bool {
    let (parent, name) = (binding.parent, binding.name.as_str());
    for namespace in NAMESPACES {
        if names.first(parent, name, namespace) != Err(Error::UnknownName) {
            return matches!(binding.target, Target::Variant(id, _) if id == parent)
                && !names.may_be_imported(parent, name);
        }
    }
    binding.namespace != Namespace::Macros && !names.is_imported_whole(parent)
}

/// A header names no function or variant, though an import may.
fn can_unbind(definitions: &Definitions, binding: &Binding, is_leaf: bool) -> bool {
    let is_value = match binding.target {
        _ if binding.namespace == Namespace::Macros => return false,
        Target::Module(_) => false,
        // An imported one has a type's name too.
        Target::Variant(id, _) => id == binding.parent || binding.namespace == Namespace::Values,
        Target::Item(id) =>
            matches!(definitions.items().find(id), Some(item) if is_outside_trait(item)),
    };

    let (names, parent) = (definitions.names(), binding.parent);
    if is_leaf && binding.visibility == Visibility::Within(parent) {
        // The name may have hidden a trait that a glob brings.
        !names.is_imported_whole(parent) && (is_value || !names.has_globs(parent))
    } else {
        is_value && !names.may_be_imported(parent, binding.name.as_str())
    }
}

/// A trait's impl has to be of a new trait or for a new type, so that it answers no old question.
/// A linked type raises the stage of those above it.
fn can_add(items: &Items, new: &Item) -> bool {
    let ItemKind::Impl(it) = new.kind() else {
        return !new.is_linked();
    };
    let Some(bound) = it.implements() else {
        return true;
    };
    matches!(trait_of(new.own_table().head_at(bound)), Some(id) if items.find(id).is_none())
        || matches!(subject_of_impl(new), Some(id) if items.find(id).is_none())
}

/// If the function is imported, an import that takes its place could lead back to it.
fn can_remove(definitions: &Definitions, id: ItemId) -> bool {
    let Some(item) = definitions.items().find(id) else {
        return false;
    };
    let names = definitions.names();
    is_outside_trait(item)
        && !matches!(definitions.home(id), Some(home) if names.may_be_imported(home.module, item.name()))
}

fn can_replace(old: &Item, new: &Item) -> bool {
    match (old.kind(), new.kind()) {
        _ if old.path() != new.path() || old.lang().is_some() => false,
        (ItemKind::Type(_), ItemKind::Type(_)) => {
            old.pruned(types::Kept::Nothing) == new.pruned(types::Kept::Nothing)
        }
        (ItemKind::Impl(_), ItemKind::Impl(_)) => is_same(old, new),
        _ => is_outside_trait(old) && is_outside_trait(new),
    }
}

fn is_only_looked_up(names: &Names, binding: &Binding) -> bool {
    binding.namespace != Namespace::Macros
        && !names.may_be_imported(binding.parent, binding.name.as_str())
}

/// `inverse` has the macros that have other rules now.
fn note_writers(definitions: &mut Definitions, inverse: &Difference) {
    let mut writers = std::mem::replace(&mut definitions.writers, Writers::new());
    for (id, _) in &inverse.macros {
        if let Some(name) = definitions.macro_name(*id)
            && let Some(rules) = definitions.macros.get(id).and_then(|it| it.as_saved())
        {
            writers.add(name, rules);
        }
    }
    definitions.writers = writers;
}

fn are_of_a_kind(old: &Item, new: &Item) -> bool {
    match (old.kind(), new.kind()) {
        (ItemKind::Type(_), ItemKind::Type(_))
        | (ItemKind::Trait(_), ItemKind::Trait(_))
        | (ItemKind::Impl(_), ItemKind::Impl(_))
        | (ItemKind::Function(_), ItemKind::Function(_))
        | (ItemKind::Alias(_), ItemKind::Alias(_))
        | (ItemKind::Const(_), ItemKind::Const(_))
        | (ItemKind::Static(_), ItemKind::Static(_))
        | (ItemKind::ThreadLocal(_), ItemKind::ThreadLocal(_)) => true,
        _ => false,
    }
}

fn is_ordinary(item: &Item) -> bool {
    item.lang().is_none() && !item.is_linked() && item.defines().is_none() && !item.is_named_impl()
}

/// Whether it is a constant, and of no trait or impl of one.
fn is_free_constant(items: &Items, item: &Item) -> bool {
    matches!(item.constant(), Some((owner, _)) if is_free(items, owner))
}

fn is_free(items: &Items, owner: Owner) -> bool {
    match owner {
        Owner::Module => true,
        Owner::Impl(id) => {
            items.has(id, types::Sort::Impl) && items.present_impl(id).implements().is_none()
        }
        Owner::Trait(..) | Owner::Final(_) => false,
    }
}

fn are_alike(old: Option<Item>, new: Option<Item>) -> bool {
    old.is_some() && old == new
}

/// Whether it is a function, and neither a trait's nor a lang item. A definition reads a linked one.
fn is_outside_trait(item: &Item) -> bool {
    item.lang().is_none()
        && !item.is_linked()
        && matches!(item.kind(), ItemKind::Function(it) if it.owner().enclosing_trait().is_none())
}

/// No item mentions a plain function or constant.
fn is_plain(items: &Items, item: &Item) -> bool {
    match item.kind() {
        ItemKind::Function(it) if !it.is_async() && item.returned_type().is_none() => is_free(
            items,
            it.owner(),
        ),
        _ => is_free_constant(items, item),
    }
}

fn note_item(
    items: &Items,
    new: &Item,
    home: Option<Home>,
    changes: &mut Changes,
    pending: &mut Vec<ItemId>,
) {
    let old = items.find(new.id());
    if !matches!(old, Some(it) if is_same(it, new)) {
        changes.push_item(new, pending);
        if let Some(it) = old {
            changes.push_item(it, pending);
        }
    }

    match (old, new.kind()) {
        (Some(it), ItemKind::Type(_))
            if are_alike(public_part(items, it), public_part(items, new)) => {}
        _ => changes.show_with(new.id()),
    }

    // An inherent impl may have been left out only since this was private.
    if new.is_public() && old.is_some_and(|it| !it.is_public()) {
        changes.show_with(ItemId::root(new.krate()));
    }
    if new.is_public()
        && let Some(
            Home {
                owner: Some(id),
                ..
            },
        ) = home
    {
        changes.show_with(id);
    }
}

/// A type that doesn't show may be part of the footprint of one that does, which the changes then reach.
fn note_footprints(definitions: &Definitions, changes: &mut Changes) {
    if !changes.is_listed() {
        return changes.show_with(definitions.names().root());
    }

    let (is_library, mut holders) = (definitions.claims_to_be_library(), Vec::new());
    for &id in changes.keys().iter() {
        if definitions.is_local(id)
            && let Some(item) = definitions.items().find(id)
            && field_order::bears_on_footprints(item, is_library)
        {
            holders.push(id);
        }
    }
    for id in holders {
        changes.show_with(id);
    }
}

/// Any other new item shows only through a name or an item that has changed too.
fn note_impls(items: &Items, impls: &[Item], changes: &mut Changes) {
    for item in impls {
        changes.impls.push(item.clone());
        show_impl(items, item, changes);
    }
}

fn show_impl(items: &Items, item: &Item, changes: &mut Changes) {
    let homes = homes_of_impl(items, item);
    if homes.is_empty() {
        changes.show_with(item.id());
    }
    for home in homes {
        changes.show_with(home);
    }
}

/// Says whether any of them is of a trait.
fn note_names(items: &Items, bindings: &[Binding], changes: &mut Changes) -> bool {
    let mut moves_trait = false;
    for binding in bindings {
        let is_trait =
            matches!(items.find(binding.target.id()), Some(item) if matches!(item.kind(), ItemKind::Trait(_)));
        moves_trait |= is_trait;
        changes.add_name(binding.parent, binding.name.as_str(), is_trait);
        if binding.visibility == Visibility::Public {
            changes.show_with(binding.parent);
        }
    }
    moves_trait
}

/// Whether a type now contains itself, or a changed one is on a cycle through another module. What was
/// inferred for that one may have rested on its own old answer.
fn may_have_new_cycle(definitions: &Definitions, inverse: &Difference, changes: &Changes) -> bool {
    for (old, _) in &inverse.added {
        if let Some(module) = module_of_type(definitions, old.id()) {
            let mut elsewhere = types_below(definitions, vec![old.id()]);
            elsewhere.retain(|id| module_of_type(definitions, *id) != Some(module));
            if types_below(definitions, elsewhere).contains(&old.id()) {
                return true;
            }
        }
    }

    let mut affected: Vec<ItemId> = changes.keys().iter().copied().collect();
    affected.retain(|id| module_of_type(definitions, *id).is_some());
    !find_endless(definitions.items(), &affected).is_empty()
}

/// These types, and those of the crate's own that they lead to. A marker can go by a witness's associated
/// type, so an impl leads on too.
fn types_below(definitions: &Definitions, mut pending: Vec<ItemId>) -> Vec<ItemId> {
    let mut found = HashSet::new();
    while let Some(id) = pending.pop() {
        if let Some(item) = definitions.items().find_known(id)
            && matches!(item.kind(), ItemKind::Type(_) | ItemKind::Impl(_))
            && definitions.home(id).is_some()
            && found.insert(id)
        {
            push_mentions(item, &mut pending);
        }
    }

    let mut types: Vec<ItemId> = found.iter().copied().collect();
    types.retain(|id| module_of_type(definitions, *id).is_some());
    types
}

/// Gives `None` unless it is one of the crate's own types.
fn module_of_type(definitions: &Definitions, id: ItemId) -> Option<ItemId>
    ensures { OnSome result (HasItem definitions.now.items id) }
{
    match definitions.items().find_known(id)?.kind() {
        ItemKind::Type(_) => Some(definitions.home(id)?.module),
        _ => None,
    }
}
