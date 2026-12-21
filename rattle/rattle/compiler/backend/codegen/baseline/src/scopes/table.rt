// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table of a `with_witness`.

ghost { from Rattle.x64_backend.specs.Emits use HasHomes };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost {
  from Rattle.x64_backend.specs.Frames.Tables use
    AreListed, Each, IsAmongFirst, IsListed, IsOwnRepr, Joins, RequiresOpen
};
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan, open_repr, repr_of };
ghost { from Rattle.x64_refinement.specs.Internal.Prologue use is_open };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::frame::{Frame, Repr};
use crate::generic::OwnTable;
use crate::refusal::Refusal;
use crate::vector::spares::{name_vectors, widest_spares};
use layout::Layouts;
use mir::{Function, List, Local, Preorder, Statement};
use recipes::Slots;

/// Those of one function.
#[derive(Drop)]
pub struct ScopeTables {
    /// How many have begun.
    pub(crate) count: usize,
    pub(crate) finished: Vec<Slots>,
}

impl ScopeTables {
    pub fn new() -> ScopeTables {
        ScopeTables {
            count: 0,
            finished: Vec::new(),
        }
    }
}

/// A function's slots, with its scopes' added.
pub fn with_scopes(table: OwnTable) -> Result<Slots, Refusal>
    ensures { IfOk result (Joins table.slots table.scoped) }
{
    let OwnTable {
        mut slots,
        scoped,
        ..
    } = table;
    let ScopeTables { finished, .. } = scoped;
    if slots.is_scope() {
        return Err(Refusal::IllTyped);
    }

    add_all(&mut slots, finished);
    Ok(slots)
}

fn add_all(slots: &mut Slots, mut finished: Vec<Slots>)
    ensures same { slots.new.own ≡ slots.old.own }
    ensures lists {
        (scopes : _) (id : ℕ)
        → Each (IsListed scopes id) slots.new.scopes
        → AreListed scopes id finished
    }
{
    while let Some(scope) = finished.pop() {
        slots.add_scope(scope);
    }
}

/// A scope lays out every open local as it starts, the outer ones too.
pub fn require_locals(slots: &mut Slots, frame: &Frame<'_>, returned: Repr) -> Result<(), Refusal>
    ensures {
        OnOk result (
          (plan : Plan)
          → HasHomes plan frame.now
          → repr_from returned ≡ repr_of plan.shapes plan.f.result
          → RequiresOpen (IsOwnRepr plan) slots.old slots.new)
    }
{
    require(slots, returned)?;
    require_first(slots, frame, frame.own_count())?;
    Ok(())
}

fn require_first(slots: &mut Slots, frame: &Frame<'_>, count: Local) -> Result<(), Refusal>
    ensures {
        OnOk result (
          (plan : Plan)
          → HasHomes plan frame.now
          → RequiresOpen (IsAmongFirst plan count) slots.old slots.new)
    }
{
    for local in 0..count {
        let home = frame.home(local)?;
        require(slots, home.repr)?;
    }
    Ok(())
}

fn require(slots: &mut Slots, repr: Repr) -> Result<(), Refusal>
    ensures { OnOk result (RequiresOpen (λ it. repr_from repr ≡ it) slots.old slots.new) }
{
    let Some(term) = open_term(repr) else {
        return Ok(());
    };
    slots.require(term)?;
    Ok(())
}

fn open_term(repr: Repr) -> Option<u32>
    ensures open { IfSome result λ term. repr_from repr ≡ open_repr term }
    ensures closed { result ≡ None → is_open (repr_from repr) ≡ false }
{
    match repr {
        Repr::Open(term) => Some(term),
        Repr::Unit => None,
        Repr::Scalar(_) => None,
        Repr::Fixed(..) => None,
    }
}

/// Enough bytes for the homes of a function's locals and of all its scopes' variables.
pub(crate) fn room_for(function: &Function<'_>, layouts: &Layouts<'_>) -> Result<u32, Refusal> {
    let mut frame = Frame::new(function, layouts, Vec::new(), &[])?;
    let mut has_vectors = name_vectors(function.generics.terms.clone());
    let mut has_scopes = false;
    let mut walk = Preorder::new(function.body.clone(), ());
    while let Some((statement, ())) = walk.next() {
        walk.enter(&statement, ());
        if let Statement::WithWitness(_, _, terms, variables, _) = statement {
            has_scopes = true;
            let count = variables.len();
            frame.add_all(variables, &[], false)?;

            has_vectors = has_vectors || name_vectors(terms) || frame.shows_vectors();
            if has_vectors {
                frame.add_all(List::new(&widest_spares(count)), &[], false)?;
            }
        }
    }
    Ok(if has_scopes { frame.size() } else { 0 })
}
