// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that an executable has no thread locals, or statics with tables, besides the proved program's.

ghost { from Rattle.codegen.specs.Internal.Index use Every, declarations_of };
ghost { from Rattle.codegen.specs.Internal.Maps use EntriesMeet, ValuesMeet };
ghost { from Rattle.codegen.specs.Internal.Parts use IsStoredIn, OwnsData, has_kind };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleTables.Table use IsIn };

use crate::compare::add_declarations;
use crate::{BuildError, Linked, Named, Unit, pointed};
use base::ItemId;
use mir::{Declaration, PackedDeclaration};
use std::collections::HashMap;

#[never_panics]
pub fn check_locals(crates: &[Unit], linked: &Linked) -> Result<(), BuildError>
    ensures {
        IfOk result λ _. OwnsData (declarations_of crates.now) linked.now.locals linked.now.holders
    }
{
    check_both(linked.locals(), linked.holders(), crates)?;
    Ok(())
}

#[never_panics]
pub(crate) fn check_both(
    locals: &[ItemId],
    holders: &[ItemId],
    crates: &[Unit],
) -> Result<(), BuildError>
    ensures { IfOk result λ _. OwnsData (declarations_of crates.now) locals.now holders.now }
{
    let known = declarations_in(crates);
    check_all(true, locals, crates, &known)?;
    check_all(false, holders, crates, &known)?;
    Ok(())
}

#[never_panics]
fn check_all(
    is_local: bool,
    ids: &[ItemId],
    crates: &[Unit],
    known: &Known<'_>,
) -> Result<(), BuildError>
    requires listed { ValuesMeet (λ it. IsIn it.now (declarations_of crates.now)) known.now }
    requires by_id { EntriesMeet (λ id it. it.now.id ≡ id) known.now }
    ensures { IfOk result λ _. Every (IsStoredIn is_local (declarations_of crates.now)) ids.now }
{
    for it in ids {
        check_one(is_local, *it, crates, known)?;
    }
    Ok(())
}

/// The declarations, by their ids.
type Known<'a> = HashMap<u64, &'a Named<PackedDeclaration>>;

#[never_panics]
fn declarations_in<'a>(crates: &'a [Unit]) -> Known<'a>
    ensures listed { ValuesMeet (λ it. IsIn it.now (declarations_of crates.now)) result }
    ensures by_id { EntriesMeet (λ id it. it.now.id ≡ id) result }
{
    let mut known = HashMap::new();
    for position in 0..crates.len() {
        add_declarations(crates, position, &mut known);
    }
    known
}

#[never_panics]
fn check_one(
    is_local: bool,
    id: ItemId,
    _crates: &[Unit],
    known: &Known<'_>,
) -> Result<(), BuildError>
    requires listed { ValuesMeet (λ it. IsIn it.now (declarations_of _crates.now)) known.now }
    requires by_id { EntriesMeet (λ id it. it.now.id ≡ id) known.now }
    ensures { IfOk result λ _. IsStoredIn is_local (declarations_of _crates.now) id }
{
    let Some(own) = known.get(&id.to_bits()) else {
        return Err(BuildError::UnprovedLocal);
    };
    if !has_kind(is_local, own.item()) {
        return Err(BuildError::UnprovedLocal);
    }
    Ok(())
}

#[never_panics]
fn has_kind(is_local: bool, it: &PackedDeclaration) -> bool
    ensures { result ≡ has_kind is_local it.now }
{
    match it.get() {
        Declaration::ThreadLocal(_) => is_local,
        Declaration::Static(item) => !is_local && pointed::holds_table(&item.initial),
        _ => false,
    }
}
