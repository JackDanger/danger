// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A field of an argument stays in the caller's place. The code writes nothing there.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.to_mid.specs.Internal.Control.Overlays use IsCut, LiesInside };
ghost { from Rattle.to_mid.specs.Internal.Control.Walking use WalksLeaf };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use IsSet as IsSet_, Knows, Stays, named_by_leaf
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use super::ceded::has_own_loan;
use super::{Spot, find, is_area, is_same_base};
use crate::function::Lowering;
use crate::loans::{self, Loan};
use crate::place::address::find_offset;
use mir::{Local, Operand, Rvalue, Statement};

/// The local that the statement gives a field, if it lies where the field is.
pub(super) fn taker(pass: &Lowering<'_>, statement: &Statement<'_>) -> Option<Local>
    requires { IsSet_ pass.now × Knows pass.now (named_by_leaf statement.now) }
    ensures value { IfSome result (IsCut pass.now (statement_of statement.now)) }
    ensures named { IfSome result λ local. suc local ≤ named_by_leaf statement.now }
{
    let Statement::Assign(local, Rvalue::Extract(Operand::Copy(source), variant, index)) = statement
    else {
        return None;
    };
    let part = find(pass, *local)?;
    if is_area(part.base) {
        return None;
    }
    let whole = find(pass, *source)?;
    let shape = pass.shape_of(Operand::Copy(*source));
    let offset = find_offset(pass.layouts, shape, *variant, *index as u64)?;
    if !lies_inside(part, whole, offset) {
        return None;
    }
    if !has_own_loan(pass, *source) {
        return None;
    }
    Some(*local)
}

fn lies_inside(part: Spot, whole: Spot, offset: u64) -> bool
    ensures { IsTrue result → LiesInside part whole offset }
{
    let (room, around) = (
        (part.size as u64 + 7) / 8 * 8,
        (whole.size as u64 + 7) / 8 * 8,
    );
    is_same_base(part.base, whole.base)
        && offset <= around
        && part.start as u64 == whole.start as u64 + offset
        && offset + room <= around
}

pub(super) fn pass_on<level l>(pass: &mut Lowering<'_>, taker: Local)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (suc taker) }
    ensures value {
        (statement : _) (shared : _)
        → IsCut pass.old statement taker
        → shared.is_generic ≡ false
        → WalksLeaf pass.old pass.new shared shared statement
    }
    ensures exists { Stays pass.old pass.new }
{
    loans::lend(&mut pass.loans, Loan::of_buffer(taker));
}
