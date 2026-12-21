// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Brings a scope up to date after an edit, if that needs no new round.

use crate::batch::{Kind, Member};
use crate::error::Failure;
use crate::evaluate::{EVALUATED, evaluated_key, evaluation_key, unnoted_key};
use crate::macros;
use crate::query::Key;
use crate::scope::source;
use crate::session::Session;
use base::ItemId;
use pool::Pool;
use resolve::Changes;
use std::sync::Arc;
use syntax::ParsedFile;
use traits::Impls;
use types::Item;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Update {
    /// The whole crate has to resolve again.
    Refused,
    /// Each item and each batch is as it was, but for its text.
    Bodies,
    Items,
}

/// Stops at the first edit that it has to refuse.
pub(super) fn update_in_place(session: &mut Session, pool: &Pool) -> Result<Update, Failure> {
    let Some(edited) = session.edited.take() else {
        return Ok(Update::Refused);
    };
    let Some(is_unused) = update_below(session) else {
        return Ok(Update::Refused);
    };
    session.are_outputs_kept = is_unused && edited.is_empty();

    // An update from below changes none of the crate's own items.
    let mut keeps_items = true;
    for (module, file) in files_of(session, &edited) {
        let Some((changes, members)) = update_file(session, module, &file, pool) else {
            return Ok(Update::Refused);
        };
        forget_affected(session, &changes);
        let groups = match session.batches.group(session.items(), &[members]) {
            Ok(groups) => groups,
            Err(failure) => {
                mark_affected(session, &changes);
                return Err(failure);
            }
        };
        keeps_items &= changes.is_empty() && session.has_groups(module, &groups);
        session.set_batches(module, file, groups);
        if !absorb(session, changes) {
            return Ok(Update::Refused);
        }
    }
    if !session.are_outputs_kept {
        session.passes.scope.definitions.index_members_again();
    }
    Ok(match session.passes.scope.definitions.close(pool) {
        Ok(()) if keeps_items => Update::Bodies,
        Ok(()) => Update::Items,
        Err(_) => Update::Refused,
    })
}

/// Gives `false` if the update isn't enough.
fn absorb(session: &mut Session, mut changes: Changes) -> bool {
    let is_enough = keeps_constants(session, &changes) && !takes_private_id(session, &changes);
    // A value may have run what changed.
    if !changes.is_empty() {
        add_values(&mut changes);
    }
    note_changes(session, &changes);
    is_enough
}

fn files_of(session: &Session, modules: &[ItemId]) -> Vec<(ItemId, Arc<ParsedFile>)> {
    let mut files = Vec::new();
    for module in &session.modules {
        if modules.contains(&module.id()) {
            files.push((module.id(), module.file().clone()));
        }
    }
    files
}

/// Takes in the dependencies' new interfaces of both kinds, and says whether no output used what has
/// changed.
fn update_below(session: &mut Session) -> Option<bool> {
    let different = update_imported(session)?;
    let Some(mut changes) = update_dependencies(session) else {
        recompute_values(session);
        return None;
    };
    let is_enough = keeps_constants(session, &changes) && !takes_private_id(session, &changes);

    let mut ids: Vec<ItemId> = changes.keys().iter().copied().collect();
    let is_narrow = match &different {
        Some(more) if is_enough && stays_below(session, &changes) => {
            changes.add_children(EVALUATED);
            for &id in more {
                changes.add(evaluated_key(id));
            }
            ids.extend_from_slice(more);
            if !ids.is_empty() {
                changes.add(unnoted_key());
            }
            true
        }
        _ => {
            add_values(&mut changes);
            false
        }
    };
    let was_read = note_changes(session, &changes);
    let is_apart = is_narrow && uses_none(session, &ids);
    session.are_imports_new &= !is_apart;
    session.note_new_imports();
    if !is_apart && !(is_narrow && ids.is_empty()) || was_read && may_be_held(session, &changes) {
        session.forget_outputs();
    } else if was_read {
        session.lasting.forget_exported();
    }
    is_enough.then_some(is_apart && !was_read && !session.is_interface_stale)
}

fn forget_affected(session: &mut Session, changes: &Changes) {
    if changes.is_empty() {
        return;
    }
    if changes.is_of_functions() || changes.only_adds() {
        session.lasting.forget_exported();
    } else {
        session.forget_outputs();
    }
}

/// Whether none of the crate's own items counts as changed.
fn stays_below(session: &Session, changes: &Changes) -> bool {
    changes.is_listed() && !changes.reaches_own(&session.passes.scope.definitions)
}

/// Whether a future or a returned `impl Trait` may hold what has changed. It may then lose a marker that
/// a body assumed, while all MIR stays the same.
fn may_be_held(session: &Session, changes: &Changes) -> bool {
    let readers = session.readers_of(changes);
    readers.iter().any(|it| it.kind == Kind::AsyncFunctions)
}

/// Whether no output of the crate has anything of these items of other crates.
fn uses_none(session: &Session, ids: &[ItemId]) -> bool {
    session.given.omits_unused_impls
        && session.exported.iter().all(|it| it.ignores(ids))
        && ids.iter().all(|&id| {
            session.last_value(Key::Layout(id)).is_none()
                && session.last_value(Key::Header(id)).is_none()
                && session.last_imports.binary_search(&id).is_err()
                && !session.claims.has(id)
                && !session.lasting.has_reached(id)
                && !session.in_frames.contains(&id)
        })
}

/// Gives the ids that have changed, if it can tell.
fn update_imported(session: &mut Session) -> Option<Option<Vec<ItemId>>> {
    let imported = session.imported.clone();
    let scope = &mut session.passes.scope;
    if scope.computing.imported.is_shared(&imported) {
        return Some(Some(Vec::new()));
    }
    let different = scope.computing.imported.differences(&imported);
    let are_distinct = match &different {
        Some(ids) => imported.are_distinct(&scope.definitions, ids),
        None => imported.has_distinct_ids(&scope.definitions),
    };
    if !are_distinct {
        return None;
    }
    scope.computing.replace_imported(imported)?;
    Some(different)
}

/// Has each batch that computed a value checked again.
pub(super) fn recompute_values(session: &mut Session) {
    let mut changes = Changes::none();
    add_values(&mut changes);
    session.mark_stale(&changes);
}

fn add_values(changes: &mut Changes) {
    changes.add(evaluation_key());
    changes.add(unnoted_key());
}

/// Whether a new item has the id of a dependency's private one.
fn takes_private_id(session: &Session, changes: &Changes) -> bool {
    for &id in changes.keys().iter() {
        if session
            .imported
            .collides(&session.passes.scope.definitions, id)
        {
            return true;
        }
    }
    false
}

/// Whether the changes reach no constant and no header's number.
fn keeps_constants(session: &Session, changes: &Changes) -> bool {
    let reads = &session.passes.scope.computing.reads;
    reads.is_empty() || !changes.touches(reads)
}

fn update_dependencies(session: &mut Session) -> Option<Changes> {
    let scope = &mut session.passes.scope;
    if scope.has_dependencies(&session.dependencies) {
        return Some(Changes::none());
    }
    let changes = scope
        .definitions
        .update_dependencies(&scope.dependencies, &session.dependencies)?;
    scope.dependencies = session.dependencies.clone();
    Some(changes)
}

/// Also gives the file's items.
fn update_file(
    session: &mut Session,
    module: ItemId,
    new: &Arc<ParsedFile>,
    pool: &Pool,
) -> Option<(Changes, Vec<Member>)> {
    let old = session.batches.files.get(&module)?.file.clone();

    let mut located = Vec::new();
    for member in session.members_in(module) {
        located.push((member.id, member.span));
    }

    let scope = &mut session.passes.scope;
    let sites = macros::locate_sites(&scope.expansions, module, &mut located);
    let (before, after) = (source(module, &old), source(module, new));
    let mut updated = scope.definitions.update_functions(before, &located, after);
    if updated.is_none() {
        updated = scope.definitions.add_items(before, &located, after, pool);
    }
    let (changes, locations) = match updated {
        Some(updated) => updated,
        // Resolving the file again would forget its constants' values.
        None if scope.computing.files.contains(&module) => return None,
        None => scope
            .definitions
            .update_file(before, &located, after, pool)?,
    };

    let members = macros::move_sites(&mut scope.expansions, &sites, &locations);
    scope.computing.move_sites(&members);
    Some((changes, members))
}

/// Says whether anything had read what has changed.
pub(super) fn note_changes(session: &mut Session, changes: &Changes) -> bool {
    let was_read = mark_affected(session, changes);
    for item in changes.old_impls() {
        session.passes.scope.impls.remove(item);
    }
    add_impls(&mut session.passes.scope.impls, changes.impls());
    was_read
}

fn mark_affected(session: &mut Session, changes: &Changes) -> bool {
    if matches!(&session.interface, Some(interface) if !session.interface_has_names || interface.may_show(changes))
    {
        session.is_interface_stale = true;
    }
    if changes.is_empty() {
        return false;
    }
    session.markers.forget();
    session.mark_stale(changes)
}

fn add_impls(impls: &mut Impls, items: &[Item]) {
    for item in items {
        impls.add(item);
    }
}
