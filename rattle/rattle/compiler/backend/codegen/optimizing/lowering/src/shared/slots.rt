// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the code around a function's body asks of its table.

ghost { from Rattle.mir.types use ty-Ty as Ty };
ghost { from Rattle.recipes.specs.Slots use is_plain };
ghost { from Rattle.to_mid.specs.Internal.Asking use AreMore };
ghost { from Rattle.to_mid.specs.Internal.Shared.Entry use IsTableTerm, RequiresOpen };
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Wrapping use AreOffsetsOf, AreOffsetsOfEach, chains_of
};
ghost { from RattleLemmas.Results use IfOk };

use super::wrapper::{Chain, Offsets};
use crate::function::slots_for;
use crate::{Declined, generic};
use layout::Layouts;
use limits::MAX_FIXED_VALUE_BYTES;
use mir::{Function, TermIndex, Ty};
use tables::Slots;

/// Where the descriptor has these types.
pub(super) fn offsets_of(slots: &mut Slots, terms: &[TermIndex]) -> Result<Vec<i32>, Declined>
    requires { is_plain slots.old ≡ false }
    ensures more { AreMore slots.old slots.new }
    ensures value { IfOk result λ it. AreOffsetsOf slots.new terms.now it }
{
    let mut offsets = Vec::new();
    for &term in terms {
        match generic::layout_slot(slots, term) {
            Ok(offset) => offsets.push(offset),
            Err(error) => return Err(generic::reason_for(error)),
        }
    }
    Ok(offsets)
}

pub(super) fn offsets_of_chains(
    slots: &mut Slots,
    chains: &[Chain],
) -> Result<Vec<Offsets>, Declined>
    requires { is_plain slots.old ≡ false }
    ensures more { AreMore slots.old slots.new }
    ensures value { IfOk result λ it. AreOffsetsOfEach slots.new (chains_of chains.now) it }
{
    let mut all = Vec::new();
    for chain in chains {
        all.push(Offsets {
            each: offsets_of(slots, &chain.terms)?,
        });
    }
    Ok(all)
}

pub(crate) fn slots_with_locals(
    layouts: &Layouts<'_>,
    function: &Function<'_>,
    tys: &[Ty],
) -> Result<Slots, Declined>
    ensures {
        IfOk result λ it.
          RequiresOpen it function.now.generics.parameter_count layouts.now
            (function.now.result ∷ tys.now)
    }
{
    let mut slots = slots_for(function)?;
    require(&mut slots, layouts, function.result, true)?;
    for index in 0..tys.len() {
        require(
            &mut slots,
            layouts,
            tys[index],
            index < function.parameters.len(),
        )?;
    }
    Ok(slots)
}

/// A thunk measures these types by their tables, even a large one whose shape is known.
fn table_term(layouts: &Layouts<'_>, ty: Ty) -> Option<TermIndex>
    ensures { IsTableTerm layouts.now ty result }
{
    let Ty::Term(term) = ty else {
        return None;
    };
    match layouts.shape(ty) {
        Some(shape) if layouts.layout(shape).size() <= MAX_FIXED_VALUE_BYTES => None,
        _ => Some(term),
    }
}

/// The function can't start unless this local's type has a layout. A thunk reads those that are
/// passed, so they get slots.
fn require(
    slots: &mut Slots,
    layouts: &Layouts<'_>,
    ty: Ty,
    is_passed: bool,
) -> Result<(), Declined>
    ensures {
        (count : ℕ) (types : List Ty)
        → RequiresOpen slots.old count layouts.now types
        → RequiresOpen slots.new count layouts.now (types ++ [ ty ])
    }
{
    let Some(term) = table_term(layouts, ty) else {
        return Ok(());
    };
    let error = if is_passed {
        slots.local(term).err()
    } else {
        slots.require(term).err()
    };
    match error {
        Some(error) => Err(generic::reason_for(error)),
        None => Ok(()),
    }
}
