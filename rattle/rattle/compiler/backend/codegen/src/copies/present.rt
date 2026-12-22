// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a program has, of the items that a copy's or a scope's recipe names.

ghost { from Rattle.codegen.specs.Internal.Index use Every, functions_of };
ghost {
  from Rattle.codegen.specs.Internal.Sides use
    AreIdsOf, HasKind, IsNew, IsPlaced, IsPointee, IsThere, function_in, is_among, is_of_kind,
    is_omitted
};
ghost { from Rattle.mir.specs.Items use function_of };
ghost { from RattleLemmas.Options use MatchOption };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.Option use none, some };

use crate::compare::Sides;
use crate::{Named, Unit};
use base::ItemId;
use mir::{Declaration, PackedFunction};
use recipes::Reference;
use std::collections::HashSet;

#[never_panics]
pub(super) fn has_all(sides: &Sides<'_>, references: &[Reference]) -> bool
    requires { IsPlaced sides.now }
    ensures { IsTrue result → Every (IsThere sides.now) references.now }
{
    for it in references {
        if !has(sides, *it) {
            return false;
        }
    }
    true
}

#[never_panics]
pub(crate) fn has(sides: &Sides<'_>, it: Reference) -> bool
    requires { IsPlaced sides.now }
    ensures { IsTrue result → IsThere sides.now it }
{
    match it {
        Reference::Named(id) => has_recipe(sides, id, false),
        Reference::Impl(id) => has_recipe(sides, id, true),
        Reference::Function(id) => has_thunk(sides, id),
        Reference::Thunk(id) => has_thunk(sides, id),
        _ => false,
    }
}

#[never_panics]
fn has_recipe(sides: &Sides<'_>, id: ItemId, is_impl: bool) -> bool
    requires { IsPlaced sides.now }
    ensures { IsTrue result → HasKind sides.now is_impl id }
{
    let Some(found) = sides.declaration(id) else {
        return false;
    };
    if found.id().to_bits() != id.to_bits() {
        return false;
    }
    if !is_of_kind(&found.item().get(), is_impl) {
        return false;
    }
    is_kept(sides, id)
}

#[never_panics]
fn is_of_kind(it: &Declaration<'_>, is_impl: bool) -> bool
    ensures { result ≡ is_of_kind is_impl it.now }
{
    match it {
        Declaration::Type(_) => !is_impl,
        Declaration::Impl(_) => is_impl,
        Declaration::Static(_) => false,
        Declaration::ThreadLocal(_) => false,
    }
}

#[never_panics]
pub(crate) fn has_thunk(sides: &Sides<'_>, id: ItemId) -> bool
    requires { IsPlaced sides.now }
    ensures { IsTrue result → IsPointee sides.now id }
{
    if !sides.functions.contains(&id.to_bits()) {
        return false;
    }
    is_kept(sides, id)
}

#[never_panics]
pub(crate) fn is_kept(sides: &Sides<'_>, id: ItemId) -> bool
    ensures { IsTrue result → is_omitted sides.now id ≡ false }
{
    !sides.omitted.contains(&id.to_bits())
}

#[never_panics]
pub(crate) fn is_new(sides: &Sides<'_>, id: ItemId) -> bool
    requires { IsPlaced sides.now }
    ensures { IsTrue result → IsNew sides.now id }
{
    if sides.functions.contains(&id.to_bits()) {
        return false;
    }
    !sides.index.declares(id)
}

#[never_panics]
pub(crate) fn function_ids(crates: &[Unit]) -> HashSet<u64>
    ensures { AreIdsOf result (functions_of crates.now) }
{
    let mut ids = HashSet::new();
    for unit in crates {
        add_ids_of(unit.functions(), &mut ids);
    }
    ids
}

#[never_panics]
fn add_ids_of(functions: &[Named<PackedFunction>], out: &mut HashSet<u64>)
    ensures {
        (rest : _) (id : ℕ) → is_among out.old (functions.now ++ rest) id ≡ is_among out.new rest id
    }
{
    for it in functions {
        out.insert(it.id().to_bits());
    }
}

#[never_panics]
pub(super) fn function_with(crates: &[Unit], id: ItemId) -> Option<&PackedFunction>
    ensures {
        let found = function_in (functions_of crates.now) id in
        MatchOption result (found ≡ none) (λ it. found ≡ some (function_of it.now))
    }
{
    for unit in crates {
        if let Some(found) = first_with(unit.functions(), id) {
            return Some(found);
        }
    }
    None
}

#[never_panics]
fn first_with(functions: &[Named<PackedFunction>], id: ItemId) -> Option<&PackedFunction>
    ensures {
        (rest : _)
        → let found = function_in (functions.now ++ rest) id in
          MatchOption result (found ≡ function_in rest id) (λ it. found ≡ some (function_of it.now))
    }
{
    for it in functions {
        if it.id().to_bits() == id.to_bits() {
            return Some(it.item());
        }
    }
    None
}
