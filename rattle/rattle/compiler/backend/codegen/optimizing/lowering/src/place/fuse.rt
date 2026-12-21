// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds a value where the next statement stores it, so that it needs no copy.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Meaning use intrinsic_of, operand_of, place_of, rvalue_of };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    IsSet as IsSet_, Knows, Stays, greatest, named_by, named_by_place, named_by_rvalue
};
ghost { from Rattle.to_mid.specs.Internal.Places.Relaying use HasVariant, Relays, Wraps };
ghost { from Rattle.to_mid.specs.Internal.Shaped use AreSized, IsSized, ReadsSized };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };

use crate::builder::number;
use crate::function::Lowering;
use crate::place::{access, address, blank, bulk, storage};
use crate::value::{Source, Value};
use crate::{Declined, intrinsic, pair, value};
use mir::{Intrinsic, List, Local, Operand, Place, Rvalue};

/// Refuses a plan that asks this of another kind of value.
pub(crate) fn build_at<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    rvalue: Rvalue<'_>,
    place: Place<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_rvalue rvalue)
        × Knows pass.old (named_by_place place)
        × ReadsSized pass.old rvalue
    }
    ensures value { Relays pass.old pass.new local (rvalue_of rvalue) (place_of place) }
    ensures exists { Stays pass.old pass.new }
{
    match rvalue {
        Rvalue::Construct(_, variant, fields) => construct_at(pass, local, variant, fields, place),
        Rvalue::Intrinsic(name, operands) => intrinsic_at(pass, local, &name, operands, place),
        _ => pass.out.declined = Some(Declined::Borrow),
    }
}

fn intrinsic_at<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    name: &Intrinsic<'_>,
    operands: List<'_, Operand>,
    place: Place<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (greatest named_by operands)
        × Knows pass.old (named_by_place place)
        × AreSized pass.old operands
    }
    ensures value {
        Relays pass.old pass.new local
          (Mir.intrinsic (intrinsic_of name.now) (map operand_of operands))
          (place_of place)
    }
    ensures exists { Stays pass.old pass.new }
{
    if operands.len() != 1 {
        return pass.out.declined = Some(Declined::Borrow);
    }
    match *name {
        Intrinsic::Repeat(_) => repeat_at(pass, local, intrinsic::only(operands), place),
        Intrinsic::Transmute(..) => transmute_at(pass, local, intrinsic::only(operands), place),
        _ => pass.out.declined = Some(Declined::Borrow),
    }
}

fn repeat_at<level l>(pass: &mut Lowering<'_>, local: Local, operand: Operand, place: Place<'_>)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by operand)
        × Knows pass.old (named_by_place place)
        × IsSized pass.old operand
    }
    ensures value {
        (ty : Mir.Ty)
        → Relays pass.old pass.new local
            (Mir.intrinsic (Mir.Intrinsic.repeat ty) [ operand_of operand ])
            (place_of place)
    }
    ensures exists { Stays pass.old pass.new }
{
    let Some(root) = pass.layouts.shape(place.ty) else {
        return pass.out.declined = Some(Declined::TooLarge);
    };
    access::pause_for(&mut pass.out, place.ty);
    let Some(found) = address::locate(&mut pass.out, pass.layouts, root, place) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };

    let size = pass.home(local).size;
    let element = pass.value(operand);
    let count = bulk::fitting(size, element.size);
    blank::fill(&mut pass.out, found.0, element, number(count as u64));
}

fn transmute_at<level l>(pass: &mut Lowering<'_>, local: Local, operand: Operand, place: Place<'_>)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by operand)
        × Knows pass.old (named_by_place place)
        × IsSized pass.old operand
    }
    ensures value {
        (from to : Mir.Ty)
        → Relays pass.old pass.new local
            (Mir.intrinsic (Mir.Intrinsic.transmute from to) [ operand_of operand ])
            (place_of place)
    }
    ensures exists { Stays pass.old pass.new }
{
    let Some(root) = pass.layouts.shape(place.ty) else {
        return pass.out.declined = Some(Declined::TooLarge);
    };
    access::pause_for(&mut pass.out, place.ty);
    let Some(found) = address::locate(&mut pass.out, pass.layouts, root, place) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };

    let value = pass.value(operand);
    value::write(&mut pass.out, found.0, value);
}

/// Whether the local's type has a variant of so many fields.
pub(crate) fn fits(pass: &Lowering<'_>, local: Local, variant: u32, count: usize) -> bool
    requires { IsSet_ pass.now × Knows pass.now (suc local) }
    ensures { IsTrue result → HasVariant pass.now local variant count }
{
    let shape = pair::shape_for(pass.layouts, pass.local_type(local));
    address::has_fields(pass.layouts, shape, variant, count)
}

fn construct_at<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    variant: u32,
    fields: List<'_, Operand>,
    place: Place<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (greatest named_by fields)
        × Knows pass.old (named_by_place place)
        × AreSized pass.old fields
    }
    ensures value {
        (ty : Mir.Ty)
        → Relays pass.old pass.new local
            (Mir.construct ty variant (map operand_of fields))
            (place_of place)
    }
    ensures exists { Stays pass.old pass.new }
{
    let shape = pair::shape_for(pass.layouts, pass.local_type(local));
    if !address::has_fields(pass.layouts, shape, variant, fields.len()) {
        return pass.out.declined = Some(Declined::IllTyped);
    }
    let Some(root) = pass.layouts.shape(place.ty) else {
        return pass.out.declined = Some(Declined::TooLarge);
    };
    access::pause_for(&mut pass.out, place.ty);
    let Some(found) = address::locate(&mut pass.out, pass.layouts, root, place) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };

    let there = Value::new(Source::Memory(found.0), pass.home(local).size);
    let values = storage::values_of(pass, fields);
    storage::construct_in(pass, local, shape, variant, &values, there);
}

/// A value of these fields, and the value whose only field it is.
#[derive(Drop)]
pub(crate) struct Wrapped<'a> {
    pub(crate) inner: Local,
    pub(crate) inner_variant: u32,
    pub(crate) fields: List<'a, Operand>,
    pub(crate) outer: Local,
    pub(crate) variant: u32,
}

pub(crate) fn wrap_at<level l>(pass: &mut Lowering<'_>, it: Wrapped<'_>, place: Place<'_>)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc it.inner)
        × Knows pass.old (suc it.outer)
        × Knows pass.old (greatest named_by it.fields)
        × Knows pass.old (named_by_place place)
        × AreSized pass.old it.fields
    }
    ensures value {
        (inner outer : Mir.Ty)
        → Wraps pass.old pass.new it.inner
            (Mir.construct inner it.inner_variant (map operand_of it.fields))
            it.outer outer it.variant
            (place_of place)
    }
    ensures exists { Stays pass.old pass.new }
{
    let shape = pair::shape_for(pass.layouts, pass.local_type(it.inner));
    let around = pair::shape_for(pass.layouts, pass.local_type(it.outer));
    if !(address::has_fields(pass.layouts, shape, it.inner_variant, it.fields.len())
        & address::has_fields(pass.layouts, around, it.variant, 1))
    {
        return pass.out.declined = Some(Declined::IllTyped);
    }
    let Some(root) = pass.layouts.shape(place.ty) else {
        return pass.out.declined = Some(Declined::TooLarge);
    };
    access::pause_for(&mut pass.out, place.ty);
    let Some(found) = address::locate(&mut pass.out, pass.layouts, root, place) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };

    let offset = address::field_offset(pass.layouts, around, it.variant, 0);
    let at = address::advance(&mut pass.out, found.0, offset);
    let within = Value::new(Source::Memory(at), pass.home(it.inner).size);
    let there = Value::new(Source::Memory(found.0), pass.home(it.outer).size);
    let values = storage::values_of(pass, it.fields);
    storage::construct_in(pass, it.inner, shape, it.inner_variant, &values, within);
    storage::construct_in(pass, it.outer, around, it.variant, &[within], there);
}
