// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The part of a static's first value that a place leads to.

ghost { from Rattle.mir.specs.Constants use constant_of, constants_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, place_of, rvalue_of, ty_of };
ghost { from Rattle.static_loads.specs.Scalars use FoldsWith, GoesOn, HoldsWith, seen_by };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleStaticReads.Folded use AreScalars, constant_at };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::pointers::{Own, Pointers, points_to};
use crate::scalars::{Statics, is_same_scalar};
use crate::types::{array_length, is_same_type};
use mir::{Constant, Constants, Declaration, List, Local, Operand, Place, Projection, Rvalue, Ty};

/// The fields are read one after another, so later ones stay loads.
const MAX_INDEX: u32 = 256;

/// A longer table is cheaper to copy, and no loop over it is written out.
const MAX_FIELDS: usize = 32;

/// So many cost no more than a copy.
const FEW_FIELDS: usize = 4;

pub(crate) fn part_at<'a>(
    place: &Place<'_>,
    pointers: &Pointers,
    statics: &Statics<'a>,
    own: &Own<'_>,
) -> Option<Constant<'a>>
    ensures {
        IfSome result λ it.
          HoldsWith statics.now own.now
            (seen_by pointers.now own.now)
            (place_of place.now)
            (constant_of it)
    }
{
    let Operand::Copy(pointer) = place.pointer else {
        return None;
    };
    let id = points_to(pointer, pointers, own)?;
    let declared = statics.read_only.get(&id)?;
    let Declaration::Static(item) = declared.get() else {
        return None;
    };
    if own.generics.parameter_count != 0
        || !is_same_type(&own.generics.terms, &item.terms, place.ty, item.ty)
    {
        return None;
    }
    let part = along(item.initial, place.projections.clone())?;
    Some(part)
}

/// Where a place lies among the items of an array that it reads through a pointer to the first.
#[derive(Clone, Copy)]
pub(crate) struct Item {
    pub(crate) pointer: Local,
    pub(crate) index: u32,
}

pub(crate) fn item_of(place: &Place<'_>) -> Option<Item>
    ensures {
        IfSome result λ it.
          place_of place.now
          ≡ Syntax.further
              (Syntax.deref (Syntax.copy it.pointer) (ty_of place.now.ty))
              (Syntax.constant Syntax.usize it.index)
    }
{
    let Operand::Copy(pointer) = place.pointer else {
        return None;
    };
    let mut steps = place.projections.clone();
    let Some(Projection::Further(Operand::Constant(Ty::Usize, count))) = steps.next() else {
        return None;
    };
    if steps.len() != 0 || count >= MAX_INDEX as u64 {
        return None;
    }
    let index = count as u32;
    Some(Item { pointer, index })
}

/// The bits of that item, in a static that is an array of `ty`.
pub(crate) fn item_bits(
    at: Item,
    ty: Ty,
    pointers: &Pointers,
    statics: &Statics<'_>,
    own: &Own<'_>,
) -> Option<u128>
    ensures {
        IfSome result λ bits.
          FoldsWith statics.now own.now
            (seen_by pointers.now own.now)
            (Syntax.load (
              Syntax.further
                (Syntax.deref (Syntax.copy at.pointer) (ty_of ty))
                (Syntax.constant Syntax.usize at.index)))
            (Syntax.operand (Syntax.constant (ty_of ty) bits))
    }
{
    let id = points_to(at.pointer, pointers, own)?;
    let declared = statics.read_only.get(&id)?;
    let Declaration::Static(item) = declared.get() else {
        return None;
    };
    let count = array_length(&item.terms, item.ty, ty)?;
    if own.generics.parameter_count != 0 || at.index as u64 >= count {
        return None;
    }
    let Constant::Scalar(made, bits) = past(item.initial, Projection::Field(0, at.index))? else {
        return None;
    };
    if !is_same_scalar(made, ty) {
        return None;
    }
    Some(bits)
}

/// A variant or an array, from scalars.
#[derive(Drop)]
pub(crate) struct Built {
    pub(crate) ty: Ty,
    pub(crate) variant: u32,
    pub(crate) fields: Vec<Operand>,
}

/// All of a static whose value has a few scalars for its fields.
pub(crate) fn built_from(
    target: Local,
    rvalue: &Rvalue<'_>,
    pointers: &Pointers,
    statics: &Statics<'_>,
    own: &Own<'_>,
) -> Option<Built>
    ensures {
        IfSome result λ it.
          FoldsWith statics.now own.now
            (seen_by pointers.now own.now)
            (rvalue_of rvalue.now)
            (Syntax.construct (ty_of it.ty) it.variant (map operand_of it.fields))
    }
{
    let Rvalue::Load(place) = rvalue else {
        return None;
    };
    let Operand::Copy(pointer) = place.pointer else {
        return None;
    };
    let id = points_to(pointer, pointers, own)?;
    let declared = statics.read_only.get(&id)?;
    let Declaration::Static(item) = declared.get() else {
        return None;
    };
    let (terms, whole) = (item.terms, item.ty);
    let Constant::Aggregate(made, variant, parts) = item.initial else {
        return None;
    };
    if own.generics.parameter_count != 0
        || place.projections.len() != 0
        || !is_same_type(&own.generics.terms, &terms, place.ty, whole)
        || !is_same_type(&own.generics.terms, &terms, place.ty, made)
    {
        return None;
    }
    let fields = scalars(parts)?;
    if fields.len() > FEW_FIELDS && own.whole.contains(&(target as u64)) {
        return None;
    }
    Some(Built {
        ty: place.ty,
        variant,
        fields,
    })
}

fn scalars(mut fields: Constants<'_>) -> Option<Vec<Operand>>
    ensures { IfSome result λ it. AreScalars (constants_of fields) (map operand_of it) }
{
    let mut all = Vec::new();
    while let Some(field) = fields.next() {
        let Constant::Scalar(ty, bits) = field else {
            return None;
        };
        if all.len() >= MAX_FIELDS || !is_same_scalar(ty, ty) {
            return None;
        }
        all.push(Operand::constant(ty, bits));
    }
    Some(all)
}

fn along<'a>(whole: Constant<'a>, mut steps: List<'_, Projection>) -> Option<Constant<'a>>
    ensures { IfSome result λ it. GoesOn (constant_of whole) steps (constant_of it) }
{
    let mut part = whole;
    while let Some(step) = steps.next() {
        part = past(part, step)?;
    }
    Some(part)
}

fn past<'a>(outer: Constant<'a>, step: Projection) -> Option<Constant<'a>>
    ensures { IfSome result λ it. GoesOn (constant_of outer) (step ∷ []) (constant_of it) }
{
    let Projection::Field(variant, index) = step else {
        return None;
    };
    match outer {
        Constant::Aggregate(_, own, fields) if own == variant => Some(field_at(fields, index)?),
        Constant::Repeat(_, count, element) if variant == 0 && (index as u64) < count => {
            Some(element.get())
        }
        _ => None,
    }
}

fn field_at<'a>(mut fields: Constants<'a>, index: u32) -> Option<Constant<'a>>
    ensures {
        IfSome result λ it. constant_at (constants_of fields) index ≡ some (constant_of it)
    }
{
    if index >= MAX_INDEX {
        return None;
    }
    let mut left = index;
    while let Some(field) = fields.next() {
        if left == 0 {
            return Some(field);
        }
        left -= 1;
    }
    None
}
