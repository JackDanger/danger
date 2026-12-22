// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locals that point into one of those statics.

ghost { from Rattle.mir.specs.Meaning use operand_of, place_of, rvalue_of, ty_of };
ghost { from Rattle.mir.types use rvalue-Rvalue as Rvalue_variants_ };
ghost { from Rattle.static_loads.specs.Scalars use FoldsWith, known_in, seen_by };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleStaticReads.Folded use Follows, Known, found_by, nothing };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::parts::{Built, item_bits, item_of, part_at};
use crate::scalars::{Statics, is_same_scalar};
use mir::{Constant, Generics, IntTy, List, Local, Operand, Place, Rvalue, Ty};
use std::collections::{HashMap, HashSet};

/// The static's id, by the local.
pub(crate) type Pointers = HashMap<u64, u64>;

/// What a function's body is folded with.
#[derive(Drop)]
pub(crate) struct Own<'a> {
    pub(crate) generics: Generics<'a>,
    /// The locals that point into one static whenever they have a value.
    pub(crate) steady: Pointers,
    pub(crate) whole: HashSet<u64>,
}

pub(crate) fn points_to(local: Local, pointers: &Pointers, own: &Own<'_>) -> Option<u64>
    ensures { IfSome result λ id. seen_by pointers.now own.now local ≡ some id }
{
    match pointers.get(&(local as u64)) {
        Some(id) => Some(*id),
        None => Some(*own.steady.get(&(local as u64))?),
    }
}

pub(crate) fn no_pointers() -> Pointers
    ensures { known_in result ≡ nothing }
{
    HashMap::new()
}

/// The static that its value points to.
pub(crate) fn pointee(
    rvalue: &Rvalue<'_>,
    pointers: &Pointers,
    statics: &Statics<'_>,
    own: &Own<'_>,
) -> Option<u64>
    ensures {
        IfSome result λ id. found_by (seen_by pointers.now own.now) (rvalue_of rvalue.now) ≡ some id
    }
{
    match rvalue {
        Rvalue::StaticPointer(id) if statics.read_only.contains_key(&id.to_bits()) => Some(
            id.to_bits(),
        ),
        Rvalue::Operand(Operand::Copy(other)) => points_to(*other, pointers, own),
        _ => None,
    }
}

pub(crate) fn note(pointers: &mut Pointers, target: Local, found: Option<u64>)
    ensures {
        (seen : Known) (rvalue : Syntax.Rvalue)
        → IfSome found (λ id. found_by seen rvalue ≡ some id)
        → Follows seen (known_in pointers.old) target rvalue (known_in pointers.new)
    }
{
    let key = target as u64;
    match found {
        Some(id) => {
            pointers.insert(key, id);
        }
        None => {
            pointers.remove(&key);
        }
    }
}

pub(crate) fn fold<'a>(
    rvalue: Rvalue<'a>,
    built: &'a Option<Built>,
    pointers: &Pointers,
    statics: &Statics<'_>,
    own: &Own<'_>,
) -> Rvalue<'a>
    requires {
        IfSome built.now λ it.
          FoldsWith statics.now own.now
            (seen_by pointers.now own.now)
            (rvalue_of rvalue)
            (Syntax.construct (ty_of it.ty) it.variant (map operand_of it.fields))
    }
    ensures {
        FoldsWith statics.now own.now
          (seen_by pointers.now own.now)
          (rvalue_of rvalue)
          (rvalue_of result)
    }
{
    if let Some(value) = value_read(&rvalue, pointers, statics, own) {
        return Rvalue::Operand(value);
    }
    match built {
        Some(it) => Rvalue::Construct(it.ty, it.variant, List::new(&it.fields)),
        None => rvalue,
    }
}

fn value_read(
    rvalue: &Rvalue<'_>,
    pointers: &Pointers,
    statics: &Statics<'_>,
    own: &Own<'_>,
) -> Option<Operand>
    ensures {
        IfSome result λ it.
          FoldsWith statics.now own.now
            (seen_by pointers.now own.now)
            (rvalue_of rvalue.now)
            (rvalue_of (Rvalue_variants_.Operand it))
    }
{
    match rvalue {
        Rvalue::Load(place) => match scalar_loaded(place, pointers, statics, own) {
            Some(value) => Some(value),
            None => inner_loaded(place, pointers, statics, own),
        },
        Rvalue::VariantAt(place) => variant_read(place, pointers, statics, own),
        _ => None,
    }
}

/// All of a scalar, which a generic function may load too.
fn scalar_loaded(
    place: &Place<'_>,
    pointers: &Pointers,
    statics: &Statics<'_>,
    own: &Own<'_>,
) -> Option<Operand>
    ensures {
        IfSome result λ it.
          FoldsWith statics.now own.now
            (seen_by pointers.now own.now)
            (Syntax.load (place_of place.now))
            (rvalue_of (Rvalue_variants_.Operand it))
    }
{
    let Operand::Copy(pointer) = place.pointer else {
        return None;
    };
    if place.projections.len() != 0 {
        return None;
    }
    let id = points_to(pointer, pointers, own)?;
    let scalar = statics.scalars.get(&id)?;
    if !is_same_scalar(place.ty, scalar.ty) {
        return None;
    }
    Some(Operand::constant(scalar.ty, scalar.bits))
}

fn inner_loaded(
    place: &Place<'_>,
    pointers: &Pointers,
    statics: &Statics<'_>,
    own: &Own<'_>,
) -> Option<Operand>
    ensures {
        IfSome result λ it.
          FoldsWith statics.now own.now
            (seen_by pointers.now own.now)
            (Syntax.load (place_of place.now))
            (rvalue_of (Rvalue_variants_.Operand it))
    }
{
    let Some(at) = item_of(place) else {
        return part_loaded(place, pointers, statics, own);
    };
    let bits = item_bits(at, place.ty, pointers, statics, own)?;
    Some(Operand::constant(place.ty, bits))
}

fn part_loaded(
    place: &Place<'_>,
    pointers: &Pointers,
    statics: &Statics<'_>,
    own: &Own<'_>,
) -> Option<Operand>
    ensures {
        IfSome result λ it.
          FoldsWith statics.now own.now
            (seen_by pointers.now own.now)
            (Syntax.load (place_of place.now))
            (rvalue_of (Rvalue_variants_.Operand it))
    }
{
    let Constant::Scalar(ty, bits) = part_at(place, pointers, statics, own)? else {
        return None;
    };
    if !is_same_scalar(ty, ty) {
        return None;
    }
    Some(Operand::constant(ty, bits))
}

fn variant_read(
    place: &Place<'_>,
    pointers: &Pointers,
    statics: &Statics<'_>,
    own: &Own<'_>,
) -> Option<Operand>
    ensures {
        IfSome result λ it.
          FoldsWith statics.now own.now
            (seen_by pointers.now own.now)
            (Syntax.variant_at (place_of place.now))
            (rvalue_of (Rvalue_variants_.Operand it))
    }
{
    let Constant::Aggregate(_, variant, _) = part_at(place, pointers, statics, own)? else {
        return None;
    };
    Some(Operand::Constant(Ty::Int(IntTy::U32), variant as u64))
}
