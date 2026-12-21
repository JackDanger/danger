// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Storage that starts where the value that fills it already is. No local uses those bytes until it
//! ends.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mid.types use Base };
ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.o3_tracking.specs.Shared.Loans use AreAmong };
ghost { from Rattle.o3_tracking.specs.Shared.Open use own_loan };
ghost {
  from Rattle.to_mid.specs.Internal.Control.Ceding use
    AllMiss, IsBesideCeded, IsClearOf, LiesBeside, MayCede, Misses, TakesSpot, part_of
};
ghost { from Rattle.to_mid.specs.Internal.Existing use IsSet as IsSet_, Knows, Stays, borrowers };
ghost { from Rattle.to_mid.specs.Internal.Shared.Lending use loans_of };
ghost { from Rattle.to_mid.specs.Internal.Statements use loans_in };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };
ghost { from RattleTables.Table use IsIn };
ghost { from native.List use get_or };

use super::{Spot, find};
use crate::builder::in_area;
use crate::function::Lowering;
use crate::loans::{self, Loan, Source};
use crate::place::{address, filled};
use limits::MAX_OFFSET;
use mid::Base;
use mir::{Body, Local, Ty};

pub(crate) fn wanted(spots: &[o3_homes::Spot]) -> Vec<Option<Spot>>
    requires { length spots.now < 2 ^ 32 }
{
    let mut wanted = Vec::new();
    for local in 0..u32::try_from(spots.len()).unwrap() {
        wanted.push(spot_for(local, spots[local as usize]));
    }
    wanted
}

fn spot_for(local: Local, spot: o3_homes::Spot) -> Option<Spot> {
    let o3_homes::Spot::Storage(start, size) = spot else {
        return None;
    };
    Some(Spot {
        local,
        base: Base::Area,
        start: u32::try_from(start).ok()?,
        size: u32::try_from(size).ok()?,
    })
}

pub(crate) fn place(pass: &Lowering<'_>, pointer: Local) -> Option<Spot>
    ensures { result ≡ get_or pass.now.ceding pointer None }
{
    *pass.ceding.get(pointer as usize)?
}

pub(super) fn is_taken(pass: &Lowering<'_>, target: Option<Spot>) -> bool
    ensures { IsFalse result → IfSome target (IsBesideCeded pass.now) }
{
    let Some(target) = target else {
        return false;
    };
    for &(pointer, _) in &pass.owned {
        if !is_clear(pass, target, pointer) {
            return true;
        }
    }
    false
}

fn is_clear(pass: &Lowering<'_>, target: Spot, pointer: Local) -> bool
    ensures { IsTrue result → IsClearOf pass.now target pointer }
{
    match place(pass, pointer) {
        Some(taken) => misses(pass, target, taken),
        None => true,
    }
}

fn misses(pass: &Lowering<'_>, target: Spot, taken: Spot) -> bool
    ensures { IsTrue result → Misses pass.now target taken }
{
    let end = taken.start as u64 + taken.size as u64;
    match target.base {
        Base::Area => {
            let room = (target.size as u64 + 7) / 8 * 8;
            target.start as u64 + room <= taken.start as u64 || end <= target.start as u64
        }
        Base::Reg { .. } => end <= pass.out.depth as u64,
    }
}

/// The spot of the local that fills the storage, if it is the one that the plan wants.
pub(crate) fn offer(
    pass: &Lowering<'_>,
    pointer: Local,
    ty: Ty,
    body: &Body<'_>,
    wanted: Spot,
) -> Option<Spot>
    ensures {
        IfSome result λ spot.
          MayCede pass.now pointer ty (body_of body.now) spot × (part_of spot ≡ part_of wanted)
    }
{
    let source = filled::filler(body.clone(), pointer, ty)?;
    let spot = find(pass, source)?;
    let size = filled::large_size(pass.layouts, ty);
    if is_placed(spot, wanted, size, pass.out.depth) && has_own_loan(pass, source) {
        Some(spot)
    } else {
        None
    }
}

fn is_placed(spot: Spot, wanted: Spot, size: u64, depth: u32) -> bool
    ensures {
        IsTrue result
        → ((spot.base ≡ Base.Area) × (0 < size) × (size ≡ spot.size))
          × ((spot.start % 8 ≡ 0) × (spot.start + spot.size ≤ depth) × (spot.start < 2 ^ 31))
          × ((spot.start ≡ wanted.start) × (spot.size ≡ wanted.size))
    }
{
    let end = spot.start as u64 + spot.size as u64;
    matches!(spot.base, Base::Area)
        && spot.start == wanted.start
        && spot.size == wanted.size
        && size > 0
        && size == spot.size as u64
        && spot.start % 8 == 0
        && end <= depth as u64
        && spot.start as u64 <= MAX_OFFSET as u64
}

pub(super) fn has_own_loan(pass: &Lowering<'_>, local: Local) -> bool
    ensures { IsTrue result → IsIn (own_loan local) (loans_in pass.now) }
{
    match loans::find(&pass.loans, local) {
        Some(loan) => loan.is_whole && loan.source.is_same(Source::Buffer(local)),
        None => false,
    }
}

/// It stands for the first statement too.
pub(crate) fn take<level l>(pass: &mut Lowering<'_>, pointer: Local, spot: Spot)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (suc pointer) × (spot.start < 2 ^ 31) }
    ensures value { TakesSpot pass.old pass.new pointer spot }
    ensures exists { Stays pass.old pass.new }
{
    let start = address::pointer(&mut pass.out, in_area(spot.start as i32));
    pass.set_word(pointer, start);
    pass.loans = beside(pass, spot);
    loans::forget(&mut pass.loans, Source::Memory);
}

fn beside(pass: &Lowering<'_>, taken: Spot) -> Vec<Loan>
    ensures value { AllMiss pass.now taken (loans_of result) }
    ensures among { AreAmong (loans_of result) (loans_in pass.now) }
    ensures named { borrowers result ≤ borrowers pass.now.loans }
{
    let mut kept = Vec::new();
    for &loan in pass.loans.iter() {
        if lies_beside(pass, loan.local, taken) {
            kept.push(loan);
        }
    }
    kept
}

fn lies_beside(pass: &Lowering<'_>, local: Local, taken: Spot) -> bool
    ensures { IsTrue result → LiesBeside pass.now taken local }
{
    match find(pass, local) {
        Some(other) => misses(pass, other, taken),
        None => true,
    }
}
