// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A return follows the call that gives its value, so that the call can be a jump. Lowering cuts a
//! narrow result to its width where anything else comes between.

use super::shapes::Shape;
use mir::{Body, IntTy, Local, Operand, Statement, Ty};

const MAX_EDGES: u32 = 8;

pub fn is_narrow(ty: Ty) -> bool {
    match ty {
        Ty::Bool => true,
        Ty::Int(int) => !matches!(int, IntTy::U64 | IntTy::I64 | IntTy::U128 | IntTy::I128),
        _ => false,
    }
}

fn ends_in_call(mut body: Body<'_>, local: Local) -> bool {
    let mut found = false;
    while let Some(statement) = body.next() {
        found = match statement {
            Statement::Call(target, ..) => target == local,
            Statement::Exit(_) => found,
            _ => false,
        };
    }
    found
}

/// Whether `rest` is such a return, for an arm of the first statement of `from`.
pub fn is_answer(from: &Body<'_>, own: Shape, rest: &Body<'_>) -> bool {
    if own.edges > MAX_EDGES || own.is_pinned {
        return false;
    }
    let Some(Statement::Return(Operand::Copy(local))) = rest.clone().next() else {
        return false;
    };
    match from.clone().next() {
        Some(Statement::Cond(_, on_true, on_false)) => {
            ends_in_call(on_true, local) || ends_in_call(on_false, local)
        }
        Some(Statement::Switch(_, mut arms, otherwise)) => {
            let mut found = ends_in_call(otherwise, local);
            while let Some(arm) = arms.next() {
                found |= ends_in_call(arm.body, local);
            }
            found
        }
        _ => false,
    }
}
