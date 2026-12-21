// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests that a family's parts are where its declaration puts them.

ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from Rattle.types.specs.Checks.Declarable use is_family };
ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost { from Rattle.types.specs.Checks.Kinds use shows };
ghost {
  from Rattle.types.specs.Checks.Settled use FitsFamilies, FitsFamily, GivesTerms, IsNoOwnFamily
};
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use and_then as option_and_then };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::scopes::In;
use super::view::{View, asked_at};
use crate::{Head, Item, ItemKind, Ty};

pub(super) fn is_family(view: View<'_>, item: &Item) -> bool
    ensures { result ≡ is_family (seen view) item.now }
{
    matches!(item.kind(), ItemKind::Trait(_)) && 0 < item.generics().inherited()
}

pub fn fits_families(at: In<'_>, is_family: bool) -> bool
    ensures {
        IsTrue result
        ↔ FitsFamilies (seen at.view) at.table.now at.generics.now is_family
    }
{
    for index in 0..at.table().len() {
        if !fits_family(at, is_family, Ty::from_index(index)) {
            return false;
        }
    }
    true
}

#[inline]
fn fits_family(at: In<'_>, is_family: bool, ty: Ty) -> bool
    requires { Has at.table.now ty }
    ensures {
        IsTrue result
        ↔ FitsFamily (seen at.view) at.table.now at.generics.now is_family ty
    }
{
    let children = at.table().children_at(ty);
    match at.table().head_at(ty) {
        Head::Apply(_) => match (shown_item(at, ty), children) {
            (Some(family), [_, own @ ..]) => {
                gives_terms(at, family, family.generics().inherited(), own)
            }
            _ => true,
        },
        Head::Bound { trait_id, .. } => match at.view().find(trait_id) {
            Some(item) => gives_terms(at, item, 0, children),
            None => true,
        },
        Head::Part(_) => is_family || are_no_own_families(at, children) || !at.has_term(ty),
        _ => true,
    }
}

fn shown_item<'a>(at: In<'a>, ty: Ty) -> Option<&'a Item>
    requires { Has at.table.now ty }
    ensures {
        let world = seen at.view in
        option_copied result
        ≡ option_and_then world (shows world at.table.now at.generics.now ty)
    }
{
    at.view().find(at.shows(ty)?)
}

// TODO(slice-bytes): drop `few`, once a goal knows that a slice's bytes fit a `usize`.
fn gives_terms(at: In<'_>, item: &Item, first: u32, terms: &[Ty]) -> bool
    requires { All (Has at.table.now) terms.now }
    requires few { length terms.now ≤ 4294967295 }
    ensures {
        IsTrue result
        ↔ GivesTerms
            (seen at.view)
            at.table.now at.generics.now item.now first terms.now
    }
{
    for index in 0..terms.len() {
        if !at.has_term(terms[index]) && asked_at(item, first as usize + index).is_none() {
            return false;
        }
    }
    true
}

fn are_no_own_families(at: In<'_>, wholes: &[Ty]) -> bool
    requires { All (Has at.table.now) wholes.now }
    ensures {
        IsTrue result
        ↔ All
            (IsNoOwnFamily (seen at.view) at.table.now at.generics.now)
            wholes.now
    }
{
    for whole in wholes {
        if !is_no_own_family(at, *whole) {
            return false;
        }
    }
    true
}

fn is_no_own_family(at: In<'_>, whole: Ty) -> bool
    requires { Has at.table.now whole }
    ensures {
        IsTrue result
        ↔ IsNoOwnFamily (seen at.view) at.table.now at.generics.now whole
    }
{
    if !matches!(at.table().head_at(whole), Head::Parameter(_)) {
        return true;
    }
    match shown_item(at, whole) {
        Some(item) => item.generics().inherited() == 0,
        None => true,
    }
}
