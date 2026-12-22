// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds a value where the next statement stores it. Once the first bytes are written, the code
//! calls only routines that copy or write a tag.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, place_of };
ghost { from Rattle.o3_tracking.specs.Admitting use place_is_closed };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasOpen, HoldsFrame, IsSet as IsSet_, Knows, Stays, greatest, named_by, named_by_any_place,
    named_by_field, named_by_place
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Closing use Closes };
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Fusing use
    BuildsAndStores, FindsStore, IsFieldAt, IsOther, WritesOneClosed, WritesOpen, WritesOthers
};
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Routing use
    AreClosedBut, IsOpenLocal, MayBorrow, SameLocals, is_open, open_among
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };

use super::place::Located;
use super::{Shared, aggregate, closed, copy, place, tag};
use crate::function::{Lowering, names};
use crate::loans::Source;
use crate::{Declined, loans, value};
use mir::{Body, List, Local, Operand, Place, Statement};

/// The place that the next statement stores the local to, if the value may be built there.
pub(super) fn take_store<'a, level l>(
    pass: &Lowering<'_>,
    shared: &Shared,
    local: Local,
    fields: List<'_, Operand>,
    rest: &mut Body<'a>,
) -> Option<Place<'a>>
where
    l >= 1,
    logic l
    requires exist {
        HoldsFrame pass.now shared.now
        × Knows pass.now (suc local)
        × Knows pass.now (greatest named_by fields)
    }
    requires begun { MayBorrow pass.now shared.now local }
    ensures value {
        FindsStore pass.now shared.now local (body_of rest.old) (body_of rest.new) result
    }
    ensures named { Knows pass.now (named_by_any_place result) }
    ensures open {
        IfSome result λ _.
          IsOpenLocal pass.now shared.now local × (open_among pass.now shared.now fields ≤ 1)
    }
{
    if !shared.is_borrowing || !has_few_open(pass, shared, fields) {
        return None;
    }
    let mut later = rest.clone();
    match later.next() {
        Some(Statement::Store(place, Operand::Copy(stored)))
            if stored == local && can_fuse(pass, shared, &place) => {
            *rest = later;
            Some(place)
        }
        _ => None,
    }
}

/// The walk has yet to test what the next statement names.
fn can_fuse<level l>(pass: &Lowering<'_>, shared: &Shared, place: &Place<'_>) -> bool
where
    l >= 1,
    logic l
    requires { HoldsFrame pass.now shared.now }
    ensures closed {
        Closes pass.now shared.now result λ is_open. place_is_closed is_open (place_of place.now)
    }
    ensures named { IsTrue result → Knows pass.now (named_by_place place.now) }
{
    if names::named_by_place(place) > pass.types.len() as u64 {
        return false;
    }
    closed::place(pass, shared, place)
}

/// Whether at most one is open.
fn has_few_open(pass: &Lowering<'_>, shared: &Shared, fields: List<'_, Operand>) -> bool
    requires { HoldsFrame pass.now shared.now × Knows pass.now (greatest named_by fields) }
    ensures { IsTrue result → open_among pass.now shared.now fields ≤ 1 }
{
    let mut has_one = false;
    for value in fields {
        if shared.is_open(pass, value) {
            if has_one {
                return false;
            }
            has_one = true;
        }
    }
    true
}

pub(super) fn construct_at<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    variant: u32,
    fields: List<'_, Operand>,
    place: Place<'_>,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (greatest named_by fields)
        × Knows pass.old (named_by_place place)
    }
    requires open {
        IsOpenLocal pass.old shared.old local × (open_among pass.old shared.old fields ≤ 1)
    }
    ensures value {
        BuildsAndStores pass.old pass.new shared.old shared.new local variant
          (map operand_of fields)
          (place_of place)
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    let Some(term) = shared.open_type(pass, Operand::Copy(local)) else {
        unreachable!()
    };

    loans::release(&mut pass.loans, local);
    let to = place::address(pass, place, true);
    let whole = aggregate::place_at(pass, to, term);
    let open_field = find_open(pass, shared, fields.clone());
    write_open(pass, shared, whole, variant, open_field);
    loans::forget(&mut pass.loans, Source::Memory);
    write_others(pass, shared, whole, variant, fields, open_field);
    tag::write_open_tag(&mut pass.out, whole, variant);
}

fn find_open(
    pass: &Lowering<'_>,
    shared: &Shared,
    mut fields: List<'_, Operand>,
) -> Option<(u64, Operand)>
    requires exist { HoldsFrame pass.now shared.now × Knows pass.now (greatest named_by fields) }
    requires few { open_among pass.now shared.now fields ≤ 1 }
    ensures value { IsFieldAt (map operand_of fields) result }
    ensures named { named_by_field result ≤ greatest named_by fields }
    ensures only { AreClosedBut pass.now shared.now result fields }
{
    for index in 0..fields.len() as u64 {
        let Some(value) = fields.next() else {
            unreachable!()
        };
        if shared.is_open(pass, value) {
            return Some((index, value));
        }
    }
    None
}

/// It goes first, since it may be borrowing the place.
fn write_open<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    whole: Located,
    variant: u32,
    open_field: Option<(u64, Operand)>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × HasOpen pass.old.out whole
        × Knows pass.old (named_by_field open_field)
    }
    ensures value { WritesOpen pass.old pass.new shared.old shared.new whole variant open_field }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
    ensures locals { SameLocals shared.old shared.new }
{
    if let Some((index, value)) = open_field {
        let to = aggregate::field_address(&mut pass.out, &mut pass.slots, whole, variant, index);
        copy::write(pass, shared, to, Source::Memory, value);
    }
}

fn write_others<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    whole: Located,
    variant: u32,
    mut fields: List<'_, Operand>,
    open_field: Option<(u64, Operand)>,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.now
        × HasOpen pass.old.out whole
        × Knows pass.old (greatest named_by fields)
    }
    requires closed { AreClosedBut pass.old shared.now open_field fields }
    ensures value {
        WritesOthers pass.old pass.new shared.now whole variant
          (map operand_of fields)
          open_field
    }
    ensures exists { Stays pass.old pass.new }
{
    for index in 0..fields.len() as u64 {
        let Some(value) = fields.next() else {
            unreachable!()
        };
        if is_other(open_field, index) {
            write_closed(pass, shared, whole, variant, index, value);
        }
    }
}

fn is_other(open_field: Option<(u64, Operand)>, index: u64) -> bool
    ensures { IsTrue result ↔ IsOther open_field index }
{
    match open_field {
        Some((at, _)) => index != at,
        None => true,
    }
}

fn write_closed<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    whole: Located,
    variant: u32,
    index: u64,
    operand: Operand,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.now
        × HasOpen pass.old.out whole
        × Knows pass.old (named_by operand)
    }
    requires closed { is_open pass.old shared.now operand ≡ false }
    ensures value {
        WritesOneClosed pass.old pass.new shared.now whole variant index (operand_of operand)
    }
    ensures exists { Stays pass.old pass.new }
{
    if pass.is_too_large(operand) {
        return pass.out.declined = Some(Declined::TooLarge);
    }
    let to = aggregate::field_address(&mut pass.out, &mut pass.slots, whole, variant, index);
    let value = pass.value(operand);
    value::write(&mut pass.out, to, value);
}
