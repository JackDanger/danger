// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Aggregates of up to 16 bytes, as pairs of words. Bytes outside a value's own are arbitrary.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.layout.specs.Internal.Functions use answers_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, ty_of };
ghost { from Rattle.to_mid.specs.Internal.Code use Instructions, Writes };
ghost { from Rattle.to_mid.specs.Internal.Functions use normalizing };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Grows, HasLong, HasRegister, IsSet as IsSet_, Knows, Stays, greatest, named_by
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use AreSized, HasLayout, IsSized };
ghost {
  from Rattle.to_mid.specs.Internal.Statements use
    LowersStatement, is_open, operand_type, pair_for, register_of, scalar_of, types_of, width_for,
    words_in
};
ghost {
  from Rattle.to_mid.specs.Internal.Words.Kinds use
    covers_local, covers_slot, covers_word, is_pair_shape, is_pair_size, is_scalar_kind,
    is_unit_type
};
ghost { from Rattle.to_mid.specs.Internal.Words.Pairs use HasSize, IsShort };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from std.List use map };

use crate::Declined;
use crate::builder::{Builder, number, word};
use crate::call::parameters;
use crate::function::{Lowering, is_general, is_unit, word_for};
use crate::operator::long::Long;
use crate::place::address::has_fields;
use crate::place::storage;
use crate::scalar::integer_width;
use layout::{Kind, Layouts, ShapeId};
use machine::Width;
use mid::Reg;
use mir::{List, Local, Operand, Ty};

/// Whether the type's values take up to two general registers, and as many loads.
pub fn is_slot(layouts: &Layouts<'_>, ty: Ty) -> bool
    ensures { result ≡ covers_slot layouts.now (ty_of ty) }
{
    match ty {
        Ty::Term(_) => is_pair(layouts, layouts.shape(ty)),
        _ => is_general(ty),
    }
}

fn is_pair(layouts: &Layouts<'_>, ty: Option<ShapeId>) -> bool
    ensures { result ≡ is_pair_shape layouts.now ty }
{
    let Some(shape) = ty else { return false };
    !is_scalar(layouts.kind(shape)) & is_pair_size(layouts.layout(shape).size())
}

fn is_scalar(kind: Kind) -> bool
    ensures { result ≡ is_scalar_kind kind }
{
    matches!(kind, Kind::Scalar(_))
}

fn is_pair_size(size: u64) -> bool
    ensures { result ≡ is_pair_size size }
{
    size <= 2 || size == 4 || (8 <= size && size <= 10) || size == 12 || size == 16
}

pub fn shape_for(layouts: &Layouts<'_>, ty: Ty) -> ShapeId
    requires { HasLayout layouts.now ty }
    ensures { (answers_of layouts.now).shape ty ≡ Some result }
{
    layouts.shape(ty).unwrap()
}

pub(crate) fn size_in(layouts: &Layouts<'_>, ty: Ty) -> u64
    requires { HasLayout layouts.now ty }
    ensures { HasSize layouts.now ty result }
{
    layouts.layout(shape_for(layouts, ty)).size()
}

pub fn words_in(layouts: &Layouts<'_>, ty: Ty) -> u64
    requires { HasLayout layouts.now ty }
    ensures { result ≡ words_in layouts.now (ty_of ty) }
{
    if let Ty::Term(_) = ty {
        let size = layouts.layout(shape_for(layouts, ty)).size();
        return size / 8 + (size % 8 + 7) / 8;
    }
    if is_unit(ty) { 0 } else { 1 }
}

/// What a register is cut to, when it gets a value of this type with other bits above.
pub fn register_width(ty: Ty) -> Width
    requires { covers_word (ty_of ty) || is_open (ty_of ty) ≡ true }
    ensures { result ≡ width_for (scalar_of (ty_of ty)) }
{
    if let Ty::Term(_) = ty {
        return Width::W64;
    }
    integer_width(ty).unwrap()
}

pub(crate) fn second_register(pass: &Lowering<'_>, local: Local) -> Reg
    requires { IsSet_ pass.now × Knows pass.now (suc local) }
    ensures value { result ≡ register_of (local + length (types_of pass.now)) }
    ensures exists { HasRegister pass.now.out result }
{
    Reg {
        id: local + pass.types.len() as u32,
    }
}

pub(crate) fn pair(pass: &Lowering<'_>, source: Operand) -> Long
    requires { IsSet_ pass.now × Knows pass.now (named_by source) }
    ensures words { result ≡ pair_for (length (types_of pass.now)) source }
    ensures short { IsShort result.low }
    ensures exists { HasLong pass.now.out result }
{
    match source {
        Operand::Copy(local) => Long {
            low: word_for(source),
            high: word(second_register(pass, local)),
        },
        _ => Long {
            low: word_for(source),
            high: number(0),
        },
    }
}

pub(crate) fn has_slot(pass: &Lowering<'_>, source: Operand) -> bool
    requires { Knows pass.now (named_by source) }
    ensures {
        result ≡ covers_slot pass.now.layouts.now
          (operand_type (types_of pass.now) (operand_of source))
    }
{
    is_slot(pass.layouts, pass.type_of(source))
}

pub(crate) fn extract<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    source: Operand,
    variant: u32,
    index: u32,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by source)
        × IsSized pass.old source
    }
    ensures value {
        LowersStatement pass.old pass.new
          (Mir.assign local (Mir.extract (operand_of source) variant index))
    }
    ensures exists { Stays pass.old pass.new }
{
    storage::extract_any(pass, local, source, variant, index);
}

pub(crate) fn construct<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    variant: u32,
    fields: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (greatest named_by fields)
        × AreSized pass.old fields
    }
    ensures value {
        (ty : Mir.Ty)
        → LowersStatement pass.old pass.new
            (Mir.assign local (Mir.construct ty variant (map operand_of fields)))
    }
    ensures exists { Stays pass.old pass.new }
{
    let shape = shape_for(pass.layouts, pass.local_type(local));
    if !has_fields(pass.layouts, shape, variant, fields.len()) {
        return pass.out.declined = Some(Declined::IllTyped);
    }
    storage::construct_any(pass, local, shape, variant, fields);
}

/// Clears the bits above a scalar's own.
pub(crate) fn normalize(out: &mut Builder, own: Reg, ty: Ty)
    requires exist { HasRegister out.old own }
    requires given { covers_local (ty_of ty) || is_open (ty_of ty) ≡ true }
    ensures value {
        Writes out.old out.new (
          Instructions
            (normalizing (is_unit_type (ty_of ty)) (width_for (scalar_of (ty_of ty))) own))
    }
    ensures exists { Grows out.old out.new }
{
    if is_unit(ty) {
        return out.set(own, mid::Operand::Imm { bits: 0 });
    }
    parameters::cut(out, register_width(ty), own);
}
