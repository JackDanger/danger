// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two `dyn`s are compared child by child, so their bindings have to have one order.

ghost { from Rattle.types.specs.Ranges use HasAll, HasBoth };
ghost { from Rattle.types.specs.Table use Has };

use crate::terms::sorted;
use base::SmallVec;
use types::proved::Inference;
use types::{Head, Ty};

pub(crate) fn with_bindings_sorted(types: &Inference, list: &[Ty]) -> SmallVec<Ty>
    requires { HasAll types.now.table list.now }
    ensures { HasAll types.now.table result }
{
    let mut keyed = Vec::with_capacity(list.len());
    for &ty in list {
        keyed.push(((0, count_before(types, list, ty)), ty));
    }
    sorted(keyed)
}

fn count_before(types: &Inference, list: &[Ty], ty: Ty) -> u64
    requires { HasAll types.now.table list.now × Has types.now.table ty }
{
    let mut count = 0u64;
    for &other in list {
        count = count.saturating_add(u64::from(precedes(types, other, ty)));
    }
    count
}

/// The arguments come first. Bindings go by their parts' indices, from the outermost supertrait's on.
fn precedes(types: &Inference, first: Ty, second: Ty) -> bool
    requires { HasBoth types.now.table first second }
{
    let (mut left, mut right) = (first, second);
    while let Head::Binding(later) = types.head(right) {
        match types.head(left) {
            Head::Binding(index) if index == later => {}
            Head::Binding(index) => return index < later,
            _ => return true,
        }
        (left, right) = (types.child(left, 0), types.child(right, 0));
    }
    false
}
