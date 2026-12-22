// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which words of a value are floats. Any answer is right: it only says how to load them.

ghost { from Rattle.layout.specs.Internal.Functions use IsCurrent };
ghost { from RattleLemmas.Options use IfSome };

use crate::data::LARGEST_SPLIT;
use flat_ir::*;
use layout::{Layouts, ShapeId};
use limits::{MAX_FLOAT_FIELDS, MAX_FLOAT_WRAPPERS};
use mir::{Format, Ty};

/// A bit for each word.
pub type Doubles = u8;

pub const NO_DOUBLES: Doubles = 0;

#[inline(never)]
pub fn doubles_in(layouts: &Layouts<'_>, shape: Option<ShapeId>) -> Doubles
    requires { IfSome shape (IsCurrent layouts.now) }
{
    let Some(whole) = shape else {
        return NO_DOUBLES;
    };
    let size = layouts.layout(whole).size();
    if size > LARGEST_SPLIT as u64 {
        return NO_DOUBLES;
    }
    let mut found = 0;
    for index in 0..low(size / 8) {
        if is_double(layouts, whole, index as u64 * 8) {
            found |= bit(index);
        }
    }
    byte(found)
}

fn is_wide_float(ty: Ty) -> bool {
    matches!(
        ty,
        Ty::Float(Format::Binary64) | Ty::MaybeNan(Format::Binary64)
    )
}

/// Whether a float of eight bytes starts there.
fn is_double(layouts: &Layouts<'_>, mut shape: ShapeId, mut offset: u64) -> bool
    requires { IsCurrent layouts.now shape }
{
    for _ in 0..MAX_FLOAT_WRAPPERS {
        if let layout::Kind::Scalar(scalar) = layouts.kind(shape) {
            return is_wide_float(scalar) && offset == 0;
        }
        let Some(field) = field_at(layouts, shape, &mut offset) else {
            return false;
        };
        shape = field;
    }
    false
}

/// The field that has the byte, from whose start the offset then counts.
fn field_at(layouts: &Layouts<'_>, shape: ShapeId, offset: &mut u64) -> Option<ShapeId>
    requires { IsCurrent layouts.now shape }
    ensures { IfSome result (IsCurrent layouts.now) }
{
    let found = layouts.find_shape(shape)?;
    let variant = only_variant(found)?;
    for index in 0..found.field_count(variant)?.min(MAX_FLOAT_FIELDS) {
        let start = found.offset(variant, index)?;
        let field = layouts.field(shape, variant, index)?;
        if start <= *offset && *offset - start < layouts.layout(field).size() {
            *offset -= start;
            return Some(field);
        }
    }
    None
}

/// The one variant that may have fields, of one or two.
fn only_variant(shape: &layout::Shape) -> Option<u32> {
    match shape.variant_count() {
        1 => Some(0),
        2 if shape.field_count(0)? == 0 => Some(1),
        2 if shape.field_count(1)? == 0 => Some(0),
        _ => None,
    }
}
