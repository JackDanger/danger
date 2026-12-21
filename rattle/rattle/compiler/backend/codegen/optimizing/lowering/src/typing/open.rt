// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statements of a generic function that name an open type, as `shared` lowers them.

use super::{Context, calls, intrinsics, places, rvalues};
use mir::{Operand, Rvalue, Statement};

pub(super) fn leaf(context: &Context<'_>, statement: &Statement<'_>) -> bool {
    match statement {
        Statement::Assign(_, rvalue) => assign(context, rvalue),
        Statement::Store(place, _) => places::is_located(context, place),
        Statement::Call(_, callee, operands) => calls::call(context, callee, operands),
        _ => true,
    }
}

fn assign(context: &Context<'_>, rvalue: &Rvalue<'_>) -> bool {
    match rvalue {
        Rvalue::Extract(whole, variant, index) => extract(context, *whole, *variant, *index),
        Rvalue::Load(place) => places::is_located(context, place),
        Rvalue::Intrinsic(intrinsic, operands) => intrinsics::open(intrinsic, operands.len()),
        _ => true,
    }
}

/// A closed value's field is addressed from the start of the area.
fn extract(context: &Context<'_>, whole: Operand, variant: u32, index: u32) -> bool {
    if context.shape_of(whole).is_none() {
        return true;
    }
    match rvalues::offset_in(context, whole, variant, index) {
        Some(offset) => offset <= i32::MAX as u64,
        None => false,
    }
}
