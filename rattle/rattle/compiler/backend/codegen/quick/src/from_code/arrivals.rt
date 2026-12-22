// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Large parameters that may be where the result goes.

ghost { from Rattle.flat.specs.Internal.Code.Entering use SharesUntil, first_owner };
ghost { from Rattle.flat.specs.Internal.Code.Lending use turns };
ghost { from Rattle.flat.specs.Internal.Code.Loans use OnlyNotes };
ghost { from Rattle.flat.specs.Internal.Code.Reading use IsAbout, Source, both, frame_in };
ghost { from Rattle.flat.specs.Internal.Code.Sized use CanRead, RowsFit, row_total };
ghost { from RattleSpecializer.Meaning use at };

use crate::data::Form;
use crate::from_code::{Owner, Reader, loans, ops};
use flat_ir::NONE;
use specializer::Written;

/// For how long they may stay with the caller, or `NONE` if one is needed for longer. The result is
/// written by a return, or by the instruction before one.
pub fn shared_until<level l>(r: &mut Reader, s: &Written<'_, '_>, may_overlap: bool) -> u32
where
    l >= 1,
    logic l
    requires { RowsFit r.old s.now × (length r.old.l.arguments ≤ row_total r.old) }
    ensures keeps { OnlyNotes r.old r.new }
    ensures meaning {
        (source : Source)
        → IsAbout source (both r.old s.now)
        → SharesUntil source r.old r.new result
    }
    ensures same { RowsFit r.new s.now }
{
    if !may_overlap || !has_large(r) {
        return NONE;
    }
    let turn = first_turn(r, s);
    if turn < 2 {
        return NONE;
    }

    loans::note_all_uses(r, s);
    for index in 0..r.l.arguments.len() {
        let is_large = r.l.arguments.item(index).0.ty.form == Form::Memory;
        if is_large && r.own.last_uses.item(index) > turn - 2 {
            return NONE;
        }
    }
    turn - 2
}

fn has_large(r: &Reader) -> bool {
    for index in 0..r.l.arguments.len() {
        if r.l.arguments.item(index).0.ty.form == Form::Memory {
            return true;
        }
    }
    false
}

fn first_turn<level l>(r: &Reader, s: &Written<'_, '_>) -> u32
where
    l >= 1,
    logic l
    requires { CanRead r.now s.now }
    ensures {
        (source : Source)
        → IsAbout source (both r.now s.now)
        → (position : ℕ)
        → position < result
        → turns (at (frame_in source) position).op ≡ false
    }
{
    for position in 0..r.code.instructions.len {
        if ops::turns(r.at(s, position).op) {
            return position;
        }
    }
    r.code.instructions.len
}

#[inline(always)]
#[total]
pub fn first_owner(until: u32, form: Form, objects: u32) -> Owner
    ensures { result ≡ first_owner until form objects }
{
    match form {
        Form::Memory if until != NONE => Owner::Caller(until),
        _ => Owner::Itself(objects),
    }
}
