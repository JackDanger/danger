// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tables that a static points to. Each has a slot, which is filled before `main`.

ghost { use Rattle.x64_backend.specs.Statics as spec };
ghost { from Rattle.x64_refinement.specs.Internal.Statics use IsSlotFor };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleTables.Requests use callee_request, vtable_request };

use crate::refusal::Refusal;
use crate::statics::small;
use base::ItemId;
use mir::{Constant, List, TermIndex};
use recipes::Slots;

#[derive(Drop)]
pub struct Tables {
    /// The static's.
    pub(crate) id: ItemId,
    pub(crate) slots: Slots,
}

impl Tables {
    pub fn new(id: ItemId, constant: &Constant<'_>) -> Result<Tables, Refusal>
        ensures id { IfOk result λ it. it.id ≡ id }
        ensures slots { IfOk result λ it. spec.OnlyAsks it.slots }
    {
        let mut slots = Slots::new();
        for part in constant.parts() {
            ask(&mut slots, part)?;
        }
        Ok(Tables { id, slots })
    }

    pub fn vtable(&self, witness: TermIndex) -> Result<u64, Refusal>
        ensures { IfOk result (IsSlotFor (spec.holder_of self.now) (vtable_request witness)) }
    {
        let Some(slot) = self.slots.find_vtable(witness) else {
            return Err(Refusal::IllTyped);
        };
        Ok(8 * small(slot as u64)?)
    }

    pub fn instance(&self, id: ItemId, terms: List<'_, TermIndex>) -> Result<u64, Refusal>
        ensures {
            IfOk result (IsSlotFor (spec.holder_of self.now) (callee_request id terms))
        }
    {
        let Some(slot) = self.slots.find_instance(id, terms) else {
            return Err(Refusal::IllTyped);
        };
        Ok(8 * small(slot as u64)?)
    }
}

fn ask(slots: &mut Slots, part: Constant<'_>) -> Result<(), Refusal>
    requires { spec.OnlyAsks slots.old }
    ensures { spec.OnlyAsks slots.new }
{
    match part {
        Constant::Table(witness) => {
            slots.vtable(witness)?;
        }
        Constant::Function(id, terms) => {
            if terms.len() > 0 {
                slots.instance(id, terms)?;
            }
        }
        _ => {}
    }
    Ok(())
}
