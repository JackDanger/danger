// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a crate's MIR differs from an earlier version of it.

use crate::bodies::{Bodies, Declared, Defined, Source, Visible};
use crate::kept::Offer;
use crate::stock::Stock;
use base::ItemId;
use mir::PackedFunction;
use std::collections::{HashMap, HashSet};

/// An item that differs, or that only one version has.
#[derive(Clone, Copy)]
pub struct Change {
    pub id: ItemId,
    /// Whether it is a function in both, with the same name and header.
    pub is_only_body: bool,
}

impl Change {
    pub(crate) fn whole(id: ItemId) -> Change {
        let is_only_body = false;
        Change { id, is_only_body }
    }

    pub(crate) fn of_function(old: &Defined, new: &Defined) -> Change {
        let is_only_body = old.name == new.name && old.has_header_of(new);
        Change {
            id: new.id,
            is_only_body,
        }
    }
}

pub fn changes_since(old: &Bodies, new: &Bodies) -> Vec<Change> {
    let mut changed = Vec::new();
    add_changed_functions(old.functions(), new.functions(), &mut changed);
    add_changed_declarations(old.declarations(), new.declarations(), &mut changed);
    changed
}

fn add_changed_functions(old: &[Defined], new: &[Defined], out: &mut Vec<Change>) {
    let mut left = HashMap::with_capacity(old.len());
    'old: for function in old {
        left.insert(function.id, function);
    }
    'new: for function in new {
        match left.remove(&function.id) {
            Some(earlier) if earlier.equals(function) => {}
            Some(earlier) => out.push(Change::of_function(earlier, function)),
            None => out.push(Change::whole(function.id)),
        }
    }
    out.extend(left.keys().map(|id| Change::whole(*id)));
}

fn add_changed_declarations(old: &[Declared], new: &[Declared], out: &mut Vec<Change>) {
    let mut left = HashMap::with_capacity(old.len());
    'old: for declared in old {
        left.insert(declared.id, declared);
    }
    'new: for declared in new {
        if !matches!(left.remove(&declared.id), Some(earlier) if earlier.equals(declared)) {
            out.push(Change::whole(declared.id));
        }
    }
    out.extend(left.keys().map(|id| Change::whole(*id)));
}

impl Bodies {
    /// Whether their foreign and linked functions are the same.
    pub fn has_externs_of(&self, other: &Bodies) -> bool {
        self.foreign() == other.foreign() && are_same(self.linked(), other.linked())
    }
}

/// Whether these changes to a crate may change what it exports. That was `export`, for which the ids
/// in `exposed` were looked for.
pub fn shows_changes(
    export: &Offer,
    exposed: &HashSet<ItemId>,
    new: &Stock,
    changes: &[Change],
    visible: Visible,
) -> bool {
    changes.iter().any(|it| {
        exposed.contains(&it.id)
            && !matches!(new.function(it.id), Some(now) if export.has_copy_of(&now.export(visible)))
    })
}

pub(crate) fn are_same(old: &[Defined], new: &[Defined]) -> bool {
    old.len() == new.len() && old.iter().zip(new.iter()).all(|(a, b)| a.equals(b))
}

impl Defined {
    pub(crate) fn equals(&self, other: &Defined) -> bool {
        self.id == other.id
            && self.name == other.name
            && self.has_header_of(other)
            && is_same_source(self.source.as_ref(), other.source.as_ref())
    }

    fn has_header_of(&self, other: &Defined) -> bool {
        is_same_function(self.header.as_ref(), other.header.as_ref())
    }
}

impl Declared {
    fn equals(&self, other: &Declared) -> bool {
        self.id == other.id
            && self.name == other.name
            && self.declaration.is_same(&other.declaration)
    }
}

/// The rest of a summary follows from the function.
fn is_same_source(old: Option<&Source>, new: Option<&Source>) -> bool {
    match (old, new) {
        (Some(a), Some(b)) => a.summary.hint == b.summary.hint && a.function.is_same(&b.function),
        (None, None) => true,
        _ => false,
    }
}

fn is_same_function(old: Option<&PackedFunction>, new: Option<&PackedFunction>) -> bool {
    match (old, new) {
        (Some(a), Some(b)) => a.is_same(b),
        (None, None) => true,
        _ => false,
    }
}
