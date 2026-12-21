// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Places, as `place` follows them.

ghost { from Rattle.layout.specs.Internal.Functions use IsCurrent };
ghost { from Rattle.to_mid.specs.Internal.Typing use shape_at_end };
ghost { from RattleLemmas.Options use IfSome };

use super::Context;
use layout::ShapeId;
use mir::{Local, Operand, Place, Projection};

/// Where a place's projections lead.
#[derive(Clone, Copy)]
enum End {
    /// One of them doesn't apply.
    Stuck,
    /// To a field or an element whose type the function doesn't name.
    Unnamed,
    At(ShapeId),
}

fn arrive(found: Option<ShapeId>) -> End
    ensures { shape_at_end result ≡ found }
{
    match found {
        Some(shape) => End::At(shape),
        None => End::Unnamed,
    }
}

fn project(context: &Context<'_>, from: End, projection: Projection) -> End
    requires { IfSome (shape_at_end from) (IsCurrent context.now.layouts.now) }
    ensures { IfSome (shape_at_end result) (IsCurrent context.now.layouts.now) }
{
    match (from, projection) {
        (_, Projection::Unaligned) | (End::At(_), Projection::Further(_)) => from,
        (End::At(shape), Projection::Field(variant, index)) => {
            match context.field_offset(shape, variant, index as u64) {
                Some(_) => arrive(context.layouts.field(shape, variant, index as u64)),
                None => End::Stuck,
            }
        }
        (End::At(shape), Projection::Element(_)) if context.has_parts(shape) => arrive(
            context.layouts.element(shape),
        ),
        _ => End::Stuck,
    }
}

fn follow(context: &Context<'_>, place: &Place<'_>) -> End
    ensures { IfSome (shape_at_end result) (IsCurrent context.now.layouts.now) }
{
    let mut end = arrive(context.layouts.shape(place.ty));
    for projection in place.projections.clone() {
        end = project(context, end, projection);
    }
    end
}

/// Whether it has an address. Tables lead through an open type.
pub(super) fn is_located(context: &Context<'_>, place: &Place<'_>) -> bool {
    context.layouts.shape(place.ty).is_none() || !matches!(follow(context, place), End::Stuck)
}

pub(super) fn variant_at(context: &Context<'_>, place: &Place<'_>) -> bool {
    match follow(context, place) {
        End::At(shape) => context.has_parts(shape),
        _ => false,
    }
}
