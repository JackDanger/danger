// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds and takes apart values whose layout is in a table.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { from Rattle.mir.types use rvalue-Rvalue as Rvalue_variants_ };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasAddress, HasOpen, HoldsFrame, IsSet as IsSet_, Knows, MakesAddress, Stays, greatest, named_by
};
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Aggregates use
    Builds, FindsWhole, Places, TellsOpenLocal, WritesField, WritesFields
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Closing use WalksOpen };
ghost { from Rattle.to_mid.specs.Internal.Shared.Lending use source_of };
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Routing use
    InvolvesOpen, IsLoose, IsOpen, MayBorrow, SameBorrowing
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Tables.Parts use AddressesField };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from std.List use map };

use super::place::Located;
use super::{Shared, copy, place, room, tag, taking};
use crate::builder::Builder;
use crate::function::Lowering;
use crate::loans::{Loan, Need, Source};
use crate::place::address;
use crate::{Declined, loans};
use mid::{Addr, BinOp};
use mir::{List, Local, Operand, TermIndex};
use tables::Slots;

pub(super) fn construct<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    variant: u32,
    fields: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (greatest named_by fields)
    }
    requires begun { MayBorrow pass.old shared.old local }
    ensures value {
        (ty : Mir.Ty)
        → WalksOpen pass.old pass.new shared.old shared.new
            (Mir.assign local (Mir.construct ty variant (map operand_of fields)))
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    let Some(term) = shared.open_type(pass, Operand::Copy(local)) else {
        return pass.out.declined = Some(Declined::Generic);
    };

    let (room, within) = room::room_for(pass, shared, local);
    loans::release(&mut pass.loans, local);
    let whole = place_at(pass, room, term);
    build(pass, shared, whole, within, variant, fields);
    room::leave_room(pass, shared, local, room, within);
}

/// An open field goes first, since it may be borrowing the room.
fn build<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    whole: Located,
    within: Source,
    variant: u32,
    fields: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × HasOpen pass.old.out whole
        × Knows pass.old (greatest named_by fields)
    }
    ensures value {
        Builds pass.old pass.new shared.old shared.new whole
          (source_of within)
          variant
          (map operand_of fields)
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    write_fields(pass, shared, whole, within, variant, fields.clone(), true);
    write_fields(pass, shared, whole, within, variant, fields, false);
    loans::forget(&mut pass.loans, within);
    tag::write_open_tag(&mut pass.out, whole, variant);
}

fn write_fields<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    whole: Located,
    within: Source,
    variant: u32,
    mut fields: List<'_, Operand>,
    are_open: bool,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × HasOpen pass.old.out whole
        × Knows pass.old (greatest named_by fields)
    }
    ensures value {
        WritesFields pass.old pass.new shared.old shared.new whole
          (source_of within)
          variant
          (map operand_of fields)
          are_open
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    for index in 0..fields.len() as u64 {
        let Some(value) = fields.next() else {
            unreachable!()
        };
        if is_open_local(pass, shared, value) == are_open {
            write_field(pass, shared, whole, within, variant, index, value);
        }
    }
}

fn write_field<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    whole: Located,
    within: Source,
    variant: u32,
    index: u64,
    value: Operand,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × HasOpen pass.old.out whole
        × Knows pass.old (named_by value)
    }
    ensures value {
        WritesField pass.old pass.new shared.old shared.new whole
          (source_of within)
          variant index
          (operand_of value)
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    let to = field_address(&mut pass.out, &mut pass.slots, whole, variant, index);
    copy::write(pass, shared, to, within, value);
    loans::forget(&mut pass.loans, within);
}

fn is_open_local<level l>(pass: &Lowering<'_>, shared: &Shared, operand: Operand) -> bool
where
    l >= 1,
    logic l
    requires { HoldsFrame pass.now shared.now × Knows pass.now (named_by operand) }
    ensures { TellsOpenLocal pass.now shared.now (operand_of operand) result }
{
    match operand {
        Operand::Copy(_) => shared.is_open(pass, operand),
        _ => false,
    }
}

pub(super) fn extract<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    operand: Operand,
    variant: u32,
    index: u32,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by operand)
    }
    requires open { InvolvesOpen pass.old shared.old local (Rvalue_variants_.Extract operand variant index) }
    requires loose { IsLoose shared.old local }
    ensures value {
        WalksOpen pass.old pass.new shared.old shared.new
          (Mir.assign local (Mir.extract (operand_of operand) variant index))
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    if !shared.is_open(pass, operand) {
        if pass.is_too_large(operand) {
            return pass.out.declined = Some(Declined::TooLarge);
        }
        return taking::extract_closed(pass, shared, local, operand, variant, index);
    }

    let (whole, loan) = locate_local(pass, shared, operand);
    let from = field_address(&mut pass.out, &mut pass.slots, whole, variant, index as u64);
    taking::take(pass, shared, from, loan.passed_to(local, false));
}

pub(super) fn locate_local<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    operand: Operand,
) -> (Located, Loan)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old × HoldsFrame pass.old shared.old × Knows pass.old (named_by operand)
    }
    requires open { IsOpen pass.old shared.old operand }
    ensures value { FindsWhole pass.old pass.new shared.old shared.new operand result.0 result.1 }
    ensures exists {
        Stays pass.old pass.new × HoldsFrame pass.new shared.new × HasOpen pass.new.out result.0
    }
    ensures same { SameBorrowing shared.old shared.new }
{
    let Some(term) = shared.open_type(pass, operand) else {
        unreachable!()
    };
    let (start, loan) = copy::open_source(pass, shared, operand, Need::Bytes);
    (place_at(pass, start, term), loan)
}

pub(super) fn place_at<level l>(pass: &mut Lowering<'_>, start: Addr, term: TermIndex) -> Located
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × HasAddress pass.old.out start }
    ensures value { Places pass.old pass.new start term result }
    ensures exists { Stays pass.old pass.new × HasOpen pass.new.out result }
{
    let pointer = address::pointer(&mut pass.out, start);
    place::value_at(pass, pointer, term)
}

pub(super) fn field_address(
    out: &mut Builder,
    slots: &mut Slots,
    whole: Located,
    variant: u32,
    index: u64,
) -> Addr
    requires { HasOpen out.old whole }
    ensures value { AddressesField out.old out.new slots.old slots.new whole variant index result }
    ensures exists { MakesAddress out.old out.new result }
{
    if index > u32::MAX as u64 {
        return address::nowhere(out, Declined::TooLarge);
    }
    let offset = place::offset(out, slots, whole, &[(variant, index as u32)]);
    let pointer = out.whole(BinOp::Add, whole.pointer, offset);
    address::at(out, pointer)
}
