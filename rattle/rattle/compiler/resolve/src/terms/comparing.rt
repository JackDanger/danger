// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether types are, or may be, the same.

ghost { from Rattle.types.specs.Ranges use HasAll, HasBoth };
ghost { from Rattle.types.specs.Table use Has };

use types::proved::Inference;
use types::{Head, Level, Ty};
use walk::Preorder;

pub(super) fn is_projection_at_arguments(types: &Inference, ty: Ty) -> bool
    requires { Has types.now.table ty }
{
    match types.head(ty) {
        Head::Apply(_) => true,
        Head::Part(_) => !types.lifetimes(ty).is_empty(),
        _ => types.is_under_binder(ty),
    }
}

/// Whether two types are the same, apart from their lifetimes.
pub(crate) fn are_same(types: &Inference, a: Ty, b: Ty) -> bool
    requires { HasBoth types.now.table a b }
{
    let mut walk = Preorder::new((a, b));
    while let Some((left, right)) = walk.next() {
        if left == right {
            continue;
        }
        let (first, second) = (types.children(left), types.children(right));
        if types.head(left) != types.head(right) || first.len() != second.len() {
            return false;
        }
        walk.enter_pairs(first, second);
    }
    true
}

/// Whether no level that both give differs.
pub(crate) fn may_be_at_levels_of(types: &Inference, a: Ty, b: Ty) -> bool
    requires { HasBoth types.now.table a b }
{
    if !types.table().has_levels() {
        return true;
    }
    let mut walk = Preorder::new((a, b));
    while let Some((left, right)) = walk.next() {
        if left == right
            || types.head(left).without_binder() != types.head(right).without_binder()
        {
            continue;
        }
        if !may_be_equal(types.levels(left), types.levels(right), types.bare_level()) {
            return false;
        }
        walk.enter_pairs(types.children(left), types.children(right));
    }
    true
}

fn may_be_equal(left: &[Option<Level>], right: &[Option<Level>], bare: Option<Level>) -> bool {
    for index in 0..left.len().max(right.len()) {
        if let Some(first) = left.get(index).copied().unwrap_or(bare)
            && let Some(second) = right.get(index).copied().unwrap_or(bare)
            && first != second
        {
            return false;
        }
    }
    true
}

pub(crate) fn are_all_same(types: &Inference, a: &[Ty], b: &[Ty]) -> bool
    requires a { HasAll types.now.table a.now }
    requires b { HasAll types.now.table b.now }
{
    if a.len() != b.len() {
        return false;
    }
    for index in 0..a.len() {
        if !are_same(types, a[index], b[index]) {
            return false;
        }
    }
    true
}
