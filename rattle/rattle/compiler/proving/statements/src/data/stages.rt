// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stage of each thread local that has a destructor, and of each type that has `uses`. antt checks every fact about one.

use crate::Stated;
use crate::names::{Library, logic, name_of, part_name};
use antt::Term;
use base::ItemId;
use types::{ClosedItems, FullName, Head, Item, ItemRef, KindRef, LangItem};

/// Adds `NAME-stage`, `NAME-staged`, and `NAME-uses-OTHER` for each declared use.
pub fn state_stage(local: ItemRef<'_>, uses: &[ItemId], stated: &mut Stated) {
    if !is_staged(local) {
        return;
    }

    let item = local.get();
    stated.values.define_opaque(
        &part_name(item.path(), "staged"),
        logic("Stage").apply(Term::Number(item.stage())),
        logic("stage_at").apply(Term::Number(item.stage())),
        None,
    );
    stated.values.define(
        &part_name(item.path(), "stage"),
        logic("ℕ"),
        Term::project(Library::Values.cite(item.path(), "staged"), "number"),
        None,
    );

    let mut seen = Vec::new();
    for &id in uses {
        if let Some(used) = local.items().find(id)
            && is_staged(used)
            && !seen.contains(&id)
        {
            seen.push(id);
            state_use(item, used.get(), stated);
        }
    }
}

pub(crate) fn staged(items: ClosedItems<'_>, ids: &[ItemId]) -> Vec<FullName> {
    let mut found = Vec::new();
    for &id in ids {
        if let Some(local) = items.find(id)
            && is_staged(local)
            && !found.contains(local.path())
        {
            found.push(local.path().clone());
        }
    }
    found
}

pub fn stage_of(local: &FullName) -> Term {
    Library::Values.cite(local, "stage")
}

/// That one is below the other, which antt computes.
pub fn order_of(user: &FullName, used: &FullName) -> Term {
    logic("stage_below")
        .apply(Library::Values.cite(used, "staged"))
        .apply(Library::Values.cite(user, "staged"))
        .apply(logic("it_computes"))
}

/// That `user` declares that it uses the other.
pub fn use_of(user: &FullName, used: &FullName) -> Term {
    Library::Values.cite(user, &use_part(user, used))
}

fn use_part(user: &FullName, used: &FullName) -> String {
    // Only a name at this crate's root is shortened, so that a module can't clash with a crate.
    let name = name_of(used);
    if used.first() == user.first() && !name.as_str().contains("-") {
        format!("uses-{name}")
    } else {
        format!("uses-{}-{name}", used.first())
    }
}

fn state_use(user: &Item, used: &Item, stated: &mut Stated) {
    stated.values.define_opaque(
        &part_name(user.path(), &use_part(user.path(), used.path())),
        logic("IsUsedBy")
            .apply(stage_of(used.path()))
            .apply(stage_of(user.path())),
        order_of(user.path(), used.path()),
        None,
    );
}

pub(crate) fn is_staged(item: ItemRef<'_>) -> bool {
    has_destructor(item) || matches!(item.kind(), KindRef::Type(_)) && item.get().stage() > 0
}

pub(crate) fn has_destructor(item: ItemRef<'_>) -> bool {
    if let KindRef::ThreadLocal(ty) = item.kind()
        && let Head::Named(id) = ty.head()
    {
        return item.items().get().lang(LangItem::Local) == Some(id);
    }
    false
}
