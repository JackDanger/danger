// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The functions of a piece that have no code, and why.

ghost { from Rattle.codegen.specs.Internal.Code use IsOtherThan };
ghost { from Rattle.codegen.specs.Internal.Index use AssumesMore, Every, LacksCode };
ghost { from RattleLemmas.Results use IfOk };

use crate::{BuildError, Named, Refusal};
use base::{ItemId, Name};

#[never_panics]
pub(crate) fn check_has_code(id: ItemId, uncompiled: &[Named<Refusal>]) -> Result<(), BuildError>
    ensures { IfOk result (λ _. Every (IsOtherThan id) uncompiled.now) }
{
    for it in uncompiled {
        check_is_other(id, it)?;
    }
    Ok(())
}

#[never_panics]
fn check_is_other(id: ItemId, other: &Named<Refusal>) -> Result<(), BuildError>
    ensures { IfOk result (λ _. IsOtherThan id other.now) }
{
    if other.id().to_bits() == id.to_bits() {
        return Err(BuildError::refused(other.name(), *other.item()));
    }
    Ok(())
}

#[never_panics]
pub(crate) fn record_uncompiled(
    id: ItemId,
    name: &Name,
    refusal: Refusal,
    uncompiled: &mut Vec<Named<Refusal>>,
)
    ensures keeps { AssumesMore IsOtherThan uncompiled.old uncompiled.new }
    ensures records { LacksCode uncompiled.new id }
{
    let entry = Named::new(id, name.clone(), refusal);
    uncompiled.push(entry);
}
