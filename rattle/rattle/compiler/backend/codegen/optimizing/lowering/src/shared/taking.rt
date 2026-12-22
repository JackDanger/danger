// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values that pass between open and closed locals.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasAddress, HoldsFrame, IsSet as IsSet_, Knows, Stays, named_by
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use IsSized };
ghost { from Rattle.to_mid.specs.Internal.Shared.Closing use WalksOpen };
ghost { from Rattle.to_mid.specs.Internal.Shared.Open use IsOpenOperand };
ghost { use Rattle.to_mid.specs.Internal.Shared.Routing };
ghost { from Rattle.to_mid.specs.Internal.Shared.Routing use IsLoose, SameBorrowing };
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Taking use
    CopiesClosed, FillsBuffer, FindsInArea, IsOpenLocal, TakesOffer
};
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };

use super::{Shared, closed, copy, frame};
use crate::function::Lowering;
use crate::loans::{Loan, Source};
use crate::place::address::find_offset;
use crate::place::{access, address};
use crate::value::Value;
use crate::{Declined, assign, loans, value};
use mid::Addr;
use mir::{Local, Operand};

pub(super) fn open_local<level l>(
    pass: &Lowering<'_>,
    shared: &Shared,
    operand: Operand,
) -> Option<Local>
where
    l >= 1,
    logic l
    requires { HoldsFrame pass.now shared.now × Knows pass.now (named_by operand) }
    ensures value { IsOpenLocal pass.now shared.now operand result }
    ensures open { IfSome result (Routing.IsOpenLocal pass.now shared.now) }
{
    let Operand::Copy(local) = operand else {
        return None;
    };
    if shared.is_open(pass, operand) {
        return Some(local);
    }
    None
}

/// Defines the local that may take this loan, which may be closed.
pub(super) fn take<level l>(pass: &mut Lowering<'_>, shared: &mut Shared, from: Addr, offer: Loan)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × HasAddress pass.old.out from
        × Knows pass.old (suc offer.local)
    }
    requires loose { IsLoose shared.old offer.local }
    ensures value { TakesOffer pass.old pass.new shared.old shared.new from offer }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
    ensures same { SameBorrowing shared.old shared.new }
{
    if shared.is_open(pass, Operand::Copy(offer.local)) {
        return copy::read(pass, shared, from, offer);
    }
    access::load_any(pass, offer.local, from);
}

/// Writes a closed value or a constant to an open local's buffer.
pub(super) fn fill<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    operand: Operand,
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
    requires open { Routing.IsOpenLocal pass.old shared.old local }
    ensures value { FillsBuffer pass.old pass.new shared.old shared.new local (operand_of operand) }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
    ensures same { SameBorrowing shared.old shared.new }
{
    let to = frame::buffer(pass, shared, local);
    loans::forget(&mut pass.loans, Source::Buffer(local));
    copy::write(pass, shared, to, Source::Buffer(local), operand);
    copy::end_definition(pass, shared, local, to);
}

/// The operand names no open local, but it may be a constant of an open type.
pub(super) fn copy_closed<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    local: Local,
    operand: Operand,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.now
        × Knows pass.old (suc local)
        × Knows pass.old (named_by operand)
    }
    ensures value { CopiesClosed pass.old pass.new shared.now local (operand_of operand) }
    ensures exists { Stays pass.old pass.new }
{
    let Some(term) = shared.open_type(pass, operand) else {
        if pass.is_too_large(operand) {
            return pass.out.declined = Some(Declined::TooLarge);
        }
        return assign::copy_any(pass, local, operand);
    };
    if !closed::is_uninit_term(pass.generics, term) {
        return pass.out.declined = Some(Declined::Generic);
    }
    let size = pass.home(local).size;
    pass.set(local, Value::uninit(size));
}

/// The compiler may not know the field's size, since only the local names its type.
pub(super) fn extract_closed<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    whole: Operand,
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
        × Knows pass.old (named_by whole)
        × IsSized pass.old whole
    }
    requires open { Routing.IsOpenLocal pass.old shared.old local }
    ensures value {
        IsOpenOperand pass.old.layouts.now shared.old whole None
        → WalksOpen pass.old pass.new shared.old shared.new
            (Mir.assign local (Mir.extract (operand_of whole) variant index))
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    let Some(term) = shared.open_type(pass, Operand::Copy(local)) else {
        unreachable!()
    };
    let shape = pass.shape_of(whole);
    let Some(offset) = find_offset(pass.layouts, shape, variant, index as u64) else {
        return pass.out.declined = Some(Declined::IllTyped);
    };

    let to = frame::buffer(pass, shared, local);
    loans::forget(&mut pass.loans, Source::Buffer(local));
    let size = copy::size_of_term(pass, term);
    let from = part_in_area(pass, whole, offset);
    copy::copy_open(&mut pass.out, to, from, size);
    copy::end_definition(pass, shared, local, to);
}

fn part_in_area<level l>(pass: &mut Lowering<'_>, whole: Operand, offset: u64) -> Addr
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (named_by whole) × IsSized pass.old whole }
    ensures value { FindsInArea pass.old pass.new whole offset result }
    ensures exists { Stays pass.old pass.new × HasAddress pass.new.out result }
{
    let value = pass.value(whole);
    let start = value::spill(&mut pass.out, value);
    address::advance(&mut pass.out, start, offset)
}
