// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Assignments that name no open type.

use super::{Context, calls, intrinsics, operators, places};
use mir::{List, Local, Operand, Rvalue};

pub(super) fn assign(context: &Context<'_>, local: Local, rvalue: &Rvalue<'_>) -> bool {
    match rvalue {
        Rvalue::Unary(op, ty, operand) => operators::unary(context, *op, *ty, *operand),
        Rvalue::Binary(op, ty, left, right) => operators::binary(context, *op, *ty, *left, *right),
        Rvalue::MulAdd(_, ty, ..) => operators::mul_add(context, *ty),
        Rvalue::Cast(from, to, operand)
        | Rvalue::TruncatingCast(from, to, operand)
        | Rvalue::SaturatingCast(from, to, operand)
        | Rvalue::RoundingCast(_, from, to, operand) => {
            operators::cast(context, *from, *to, *operand)
        }

        Rvalue::Construct(_, variant, fields) => construct(context, local, *variant, fields),
        Rvalue::Extract(whole, variant, index) => {
            offset_in(context, *whole, *variant, *index).is_some()
        }
        Rvalue::VariantOf(whole) => has_fields(context, *whole, 0, 0),
        Rvalue::Load(place) => places::is_located(context, place),
        Rvalue::AddressOf(place) => places::is_located(context, place),
        Rvalue::VariantAt(place) => places::variant_at(context, place),

        Rvalue::FunctionPointer(function) => calls::has_descriptor(context, function),
        Rvalue::Intrinsic(intrinsic, operands) => {
            intrinsics::closed(context, local, intrinsic, operands.len())
        }
        _ => true,
    }
}

pub(super) fn offset_in(
    context: &Context<'_>,
    whole: Operand,
    variant: u32,
    index: u32,
) -> Option<u64> {
    context.field_offset(context.shape_of(whole)?, variant, index as u64)
}

/// Whether it is a struct, an enum or an array, and the variant has room for this many.
pub(super) fn has_fields(
    context: &Context<'_>,
    whole: Operand,
    variant: u32,
    count: usize,
) -> bool {
    let Some(shape) = context.shape_of(whole) else {
        return false;
    };
    match count.checked_sub(1) {
        Some(last) => context.field_offset(shape, variant, last as u64).is_some(),
        None => context.has_parts(shape),
    }
}

/// No value has a field of its own type.
fn construct(
    context: &Context<'_>,
    local: Local,
    variant: u32,
    fields: &List<'_, Operand>,
) -> bool {
    let whole = Operand::Copy(local);
    for field in fields.clone() {
        if field == whole {
            return false;
        }
    }
    has_fields(context, whole, variant, fields.len())
}
