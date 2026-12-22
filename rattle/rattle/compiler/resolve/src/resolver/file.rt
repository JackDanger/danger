// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same steps for one file, which an update in place takes.

use super::checks::is_computed_constant;
use super::{ImplNames, Location, Place, Resolver};
use crate::collect::{Source, Tree};
use crate::resolver::stages::own_type_and_trait;
use crate::{Definitions, Error};
use base::ItemId;
use pool::Pool;
use std::collections::HashSet;
use traits::Impls;
use types::proved::Inference;
use types::{FullName, Head, LangItem, Sort};

/// Adds one file's items and names to definitions that have all the other files'. After `None`, it may
/// have added some of them.
pub(crate) fn resolve_file<'s>(
    definitions: &mut Definitions,
    source: Source<'s>,
    pool: &Pool,
) -> Option<Vec<Location<'s>>> {
    let path = match definitions.names().path_of(source.module()) {
        Some(path) => path.clone(),
        None => FullName::root(definitions.krate()),
    };
    let mut sources = Vec::new();
    sources.push(source);
    let impl_names = std::mem::replace(&mut definitions.impl_names, ImplNames::new());
    let empty = Definitions::empty("", 1, *definitions.items().limits());
    let mut resolver = Resolver::new(std::mem::replace(definitions, empty), None);

    // Its submodules' files have been resolved already.
    let tree = resolver.collect(pool, &sources, path);
    // After an error no header is resolved.
    if source.is_part() && declares_again(&resolver.definitions, &tree) {
        resolver.report_at(None, Error::DuplicateName);
    }
    resolver
        .errors
        .retain(|it| it.error != Error::MissingModuleFile);

    resolver.definitions.reopen();
    let globs = resolver.resolve_collected(pool, &tree);
    resolver.definitions.allow_impls_for_copy();
    resolver.check_resolved(pool, &globs);

    let is_complete = resolver.errors.is_empty() && resolver.withholds_only_here();
    let Resolver {
        definitions: whole,
        locations,
        impls,
        ..
    } = resolver;
    *definitions = whole;
    let own_names = std::mem::replace(&mut definitions.impl_names, impl_names);
    if !is_complete
        || !own_names.is_empty()
        || definitions.depends_on_reach
        || definitions.bounded.count() > 0
        || has_computed_constant(definitions, &locations)
        || splits_a_type(definitions, &locations)
    {
        return None;
    }
    add_witnesses(definitions, &impls?, &locations)?;
    Some(super::locations_of(&locations))
}

/// Such an item would take the place of one that isn't resolved again.
fn declares_again(definitions: &Definitions, tree: &Tree<'_>) -> bool {
    let items = definitions.items();
    tree.declared()
        .iter()
        .any(|(_, entry)| items.find(entry.path.id()).is_some())
}

/// It may name another file's constant now, and so close a cycle. What the others name stays.
fn has_computed_constant(definitions: &Definitions, locations: &[Place<'_>]) -> bool {
    let items = definitions.items();
    locations
        .iter()
        .any(|it| matches!(items.find(it.id), Some(item) if is_computed_constant(item)))
}

/// Whether the file has only one of a type and an impl that shapes its definition.
fn splits_a_type(definitions: &Definitions, locations: &[Place<'_>]) -> bool {
    let mut own: HashSet<ItemId> = HashSet::new();
    for location in locations {
        own.insert(location.id);
    }

    for location in locations {
        if shapes_other_type(definitions, location.id, &own)
            || is_shaped_elsewhere(definitions, location.id, &own)
        {
            return true;
        }
    }
    false
}

const SHAPING_TRAITS: [LangItem; 8] = [
    LangItem::Clone,
    LangItem::Copy,
    LangItem::Drop,
    LangItem::Model,
    LangItem::Owns,
    LangItem::Send,
    LangItem::Sync,
    LangItem::Unpin,
];

fn is_shaping(lang: LangItem) -> bool {
    for shaping in SHAPING_TRAITS {
        if shaping == lang {
            return true;
        }
    }
    false
}

fn shapes_other_type(definitions: &Definitions, id: ItemId, own: &HashSet<ItemId>) -> bool {
    let Some(item) = definitions.items().find(id) else {
        return false;
    };
    let Some((subject, _, lang)) = own_type_and_trait(definitions, item) else {
        return false;
    };
    matches!(lang, Some(it) if is_shaping(it)) && !own.contains(&subject)
}

fn is_shaped_elsewhere(definitions: &Definitions, id: ItemId, own: &HashSet<ItemId>) -> bool {
    for lang in SHAPING_TRAITS {
        if let Some(trait_id) = definitions.items().lang(lang)
            && !has_all(
                own,
                definitions
                    .impls(Some(trait_id), Head::Named(id))
                    .as_slice(),
            )
        {
            return true;
        }
    }
    false
}

fn has_all(own: &HashSet<ItemId>, ids: &[ItemId]) -> bool {
    ids.iter().all(|id| own.contains(id))
}

/// Has the trait solver complete each of these impls. It gives `None` if one lacks a witness.
fn add_witnesses(
    definitions: &mut Definitions,
    impls: &Impls,
    locations: &[super::Place<'_>],
) -> Option<()> {
    let mut inference = Inference::new();
    for location in locations {
        complete(definitions.items_mut(), impls, &mut inference, location.id)?;
    }
    if inference.take_flaw() {
        return None;
    }
    Some(())
}

fn complete(
    items: &mut types::Items,
    impls: &Impls,
    inference: &mut Inference,
    id: ItemId,
) -> Option<()> {
    items.close().ok()?;
    if items.has(id, Sort::Impl) && !traits::proved::add_witnesses(items, impls, inference, id) {
        None
    } else {
        Some(())
    }
}
