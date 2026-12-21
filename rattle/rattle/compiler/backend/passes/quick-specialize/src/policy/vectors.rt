// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The work on vectors that `flat` declines. Inlining it would cost the whole caller its code.

ghost { from Rattle.specializer.types use code-Op as Kind };

use crate::code::{Instruction, Op, Store};
use mir::{Mask, Rvalue, Statement, Ty, VectorOp};

#[never_panics]
pub(crate) fn is_rare_work(store: &Store<'_>, it: Instruction) -> bool
    requires { it.op ≡ Kind.Other → it.c < length store.now.others }
{
    if let Op::Other = it.op
        && let Some(Statement::Vector(_, operation)) = store.others[it.c as usize]
            .statement
            .clone()
            .next()
    {
        return is_rare(&operation);
    }
    false
}

#[never_panics]
fn is_rare(operation: &VectorOp<'_>) -> bool {
    match operation {
        VectorOp::EachLane(lane) | VectorOp::AllOnesIf(lane) => matches!(
            lane,
            Rvalue::Intrinsic(..) | Rvalue::Unary(_, Ty::Bool, _) | Rvalue::Binary(_, Ty::Bool, _, _)
        ),
        VectorOp::Select(mask, _, _) => !matches!(mask, Mask::TopBits(_)),
        VectorOp::ShuffleBy(..)
        | VectorOp::ToBools(_)
        | VectorOp::Sha256Rounds(..)
        | VectorOp::Sha256Schedule(_) => true,
        _ => false,
    }
}
