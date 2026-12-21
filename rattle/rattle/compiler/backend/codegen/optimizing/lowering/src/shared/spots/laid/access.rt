// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads and stores through a pointer whose storage has its bytes in a spot.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, place_of };
ghost { from Rattle.mir.types use rvalue-Rvalue as Rvalue_variants_ };
ghost { from Rattle.o3_tracking.specs.Shared.Open use own_loan };
ghost {
  from Rattle.to_mid.specs.Internal.Control.Laying use
    FindsInSpot, HasSize, IsInPlace, IsRoot, IsWhole, PassesOn, Shares, UsesLaid
};
ghost { from Rattle.to_mid.specs.Internal.Control.Overlays use IsSpot };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasAddress, IsSet as IsSet_, Knows, Stays, borrowers, named_by, named_by_leaf, named_by_place
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use IsSized, NamesSized };
ghost { from Rattle.to_mid.specs.Internal.Shared.Lending use loans_of };
ghost { from Rattle.to_mid.specs.Internal.Slots use fixed };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleTables.Table use IsIn };

use super::super::{Spot, find, is_same_base};
use crate::function::Lowering;
use crate::loans::{Loan, Source};
use crate::place::{access, address};
use crate::{Declined, loans, value};
use mid::Addr;
use mir::{Local, Operand, Place, Rvalue, Statement};

fn holds(loans: &[Loan], local: Local) -> bool
    ensures { IsTrue result → IsIn (own_loan local) (loans_of loans.now) }
{
    match loans::find(loans, local) {
        Some(loan) => loan.is_whole && loan.source.is_same(Source::Buffer(local)),
        None => false,
    }
}

fn is_whole(pass: &Lowering<'_>, place: &Place<'_>, spot: Spot) -> bool
    ensures { IsTrue result → IsWhole pass.now place.now spot }
{
    match pass.layouts.shape(place.ty) {
        Some(shape) => {
            place.projections.len() == 0 && pass.layouts.layout(shape).size() == spot.size as u64
        }
        None => false,
    }
}

fn shares(pass: &Lowering<'_>, local: Local, spot: Spot) -> bool
    ensures { IsTrue result → Shares pass.now local spot }
{
    match find(pass, local) {
        Some(other) => {
            is_same_base(other.base, spot.base)
                && other.start == spot.start
                && other.size == spot.size
                && local != spot.local
        }
        None => false,
    }
}

/// The local that gets the bytes, if they are already where the statement puts them.
pub(super) fn taker(pass: &Lowering<'_>, statement: &Statement<'_>, spot: Spot) -> Option<Local>
    requires { Knows pass.now (named_by_leaf statement.now) × Knows pass.now (suc spot.local) }
    ensures value { IfSome result (IsInPlace pass.now statement.now spot) }
    ensures named { IfSome result λ local. Knows pass.now (suc local) }
{
    match statement {
        Statement::Assign(target, value)
            if is_loaded(pass, value, spot, *target) && holds(&pass.loans, spot.local) => {
            Some(*target)
        }
        Statement::Store(place, Operand::Copy(source))
            if is_same(pass, place, spot, *source) && holds(&pass.loans, *source) => {
            Some(spot.local)
        }
        _ => None,
    }
}

fn is_loaded(pass: &Lowering<'_>, value: &Rvalue<'_>, spot: Spot, local: Local) -> bool
    ensures {
        IsTrue result
        → (place : _) × (value.now ≡ Rvalue_variants_.Load place)
          × (IsWhole pass.now place spot × Shares pass.now local spot)
    }
{
    matches!(value, Rvalue::Load(place) if is_same(pass, place, spot, local))
}

fn is_same(pass: &Lowering<'_>, place: &Place<'_>, spot: Spot, local: Local) -> bool
    ensures { IsTrue result → IsWhole pass.now place.now spot × Shares pass.now local spot }
{
    is_whole(pass, place, spot) && shares(pass, local, spot)
}

pub(super) fn pass_on<level l>(pass: &mut Lowering<'_>, taker: Local)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (suc taker) }
    ensures value {
        (statement : _) (pointer : _) (spot : _)
        → IsRoot pass.old pointer spot
        → IsInPlace pass.old statement spot taker
        → PassesOn pass.old pass.new pointer (statement_of statement)
    }
    ensures exists { Stays pass.old pass.new }
{
    loans::lend(&mut pass.loans, Loan::of_buffer(taker));
}

pub(super) fn lower<level l>(
    pass: &mut Lowering<'_>,
    lent: &mut Vec<Loan>,
    statement: Statement<'_>,
    pointer: Local,
    spot: Spot,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × Knows pass.old (named_by_leaf statement)
        × Knows pass.old (suc spot.local)
        × NamesSized pass.old statement
    }
    requires spot { IsSpot (fixed pass.old) spot }
    ensures value {
        UsesLaid pass.old pass.new
          (loans_of lent.old)
          (loans_of lent.new)
          pointer spot
          (statement_of statement)
    }
    ensures named { borrowers lent.new ≤ max (borrowers lent.old) (suc spot.local) }
    ensures exists { Stays pass.old pass.new }
{
    match statement {
        Statement::Assign(local, Rvalue::Load(place)) => load(pass, lent, local, place, spot),
        Statement::Store(place, value) => store(pass, lent, place, value, spot),
        _ => pass.out.declined = Some(Declined::Borrow),
    }
}

fn load<level l>(pass: &mut Lowering<'_>, lent: &[Loan], local: Local, place: Place<'_>, spot: Spot)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_place place)
        × Knows pass.old (suc spot.local)
    }
    requires spot { IsSpot (fixed pass.old) spot }
    ensures value {
        (pointer : _)
        → UsesLaid pass.old pass.new
            (loans_of lent.now)
            (loans_of lent.now)
            pointer spot
            (Mir.assign local (Mir.load (place_of place)))
    }
    ensures exists { Stays pass.old pass.new }
{
    if !holds(lent, spot.local) || pass.home(local).size == 0 {
        return pass.out.declined = Some(Declined::Borrow);
    }
    let from = locate(pass, place, spot);
    access::load_any(pass, local, from);
}

fn store<level l>(
    pass: &mut Lowering<'_>,
    lent: &mut Vec<Loan>,
    place: Place<'_>,
    operand: Operand,
    spot: Spot,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × Knows pass.old (named_by operand)
        × Knows pass.old (named_by_place place)
        × Knows pass.old (suc spot.local)
        × IsSized pass.old operand
    }
    requires spot { IsSpot (fixed pass.old) spot }
    ensures value {
        (pointer : _)
        → UsesLaid pass.old pass.new
            (loans_of lent.old)
            (loans_of lent.new)
            pointer spot
            (Mir.store (place_of place) (operand_of operand))
    }
    ensures named { borrowers lent.new ≤ max (borrowers lent.old) (suc spot.local) }
    ensures exists { Stays pass.old pass.new }
{
    let size = size_of(pass, operand);
    if !may_store(lent, spot, size) {
        return pass.out.declined = Some(Declined::Borrow);
    }
    let to = locate(pass, place, spot);
    let value = pass.value(operand);
    value::write(&mut pass.out, to, value);
    loans::lend(lent, Loan::of_buffer(spot.local));
}

/// A store to a part keeps the rest, so that has to be there.
fn may_store(lent: &[Loan], spot: Spot, size: u64) -> bool
    ensures {
        IsTrue result
        → (0 < size) × (IsIn (own_loan spot.local) (loans_of lent.now) ⊎ (size ≡ spot.size))
    }
{
    size > 0 && (holds(lent, spot.local) || size == spot.size as u64)
}

fn size_of(pass: &Lowering<'_>, operand: Operand) -> u64
    requires { IsSet_ pass.now × Knows pass.now (named_by operand) × IsSized pass.now operand }
    ensures { HasSize pass.now operand result }
{
    pass.layouts.layout(pass.shape_of(operand)).size()
}

/// A new register stands for the pointer.
fn locate<level l>(pass: &mut Lowering<'_>, place: Place<'_>, spot: Spot) -> Addr
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old × Knows pass.old (named_by_place place) × Knows pass.old (suc spot.local)
    }
    requires spot { IsSpot (fixed pass.old) spot }
    ensures value { FindsInSpot pass.old pass.new place spot result }
    ensures exists { Stays pass.old pass.new × HasAddress pass.new.out result }
{
    let Some(root) = pass.layouts.shape(place.ty) else {
        return address::nowhere(&mut pass.out, Declined::TooLarge);
    };
    let value::Source::Memory(first) = pass.home(spot.local).source else {
        unreachable!()
    };
    let mid::Operand::Reg { reg: start } = address::pointer(&mut pass.out, first) else {
        unreachable!()
    };
    let moved = Place {
        pointer: Operand::Copy(start.id),
        ty: place.ty,
        projections: place.projections,
    };
    match address::locate(&mut pass.out, pass.layouts, root, moved) {
        Some(found) => found.0,
        None => address::nowhere(&mut pass.out, Declined::IllTyped),
    }
}
