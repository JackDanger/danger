// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where an open local's value is built.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.o3_tracking.specs.Shared.Open use FindsRoom, room_loan };
ghost { from Rattle.to_mid.specs.Internal.Builtins.Acting use taken_by };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasAddress, HoldsFrame, IsSet as IsSet_, Knows, Stays
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Copies use Defining };
ghost { from Rattle.to_mid.specs.Internal.Shared.Lending use source_of };
ghost { from Rattle.to_mid.specs.Internal.Shared.Routing use IsOpenLocal, MayBorrow, MayStay };
ghost { from Rattle.to_mid.specs.Internal.Shared.Steps use Addresses };

use super::{Shared, copy, frame};
use crate::builder::word;
use crate::function::Lowering;
use crate::loans::{Loan, Source};
use crate::place::address;
use mid::Addr;
use mir::Local;

/// The place, and whose bytes those are. If the local borrows, it is the result's place.
pub(super) fn room_for<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
) -> (Addr, Source)
where
    l >= 1,
    logic l
    requires exist { IsSet_ pass.old × HoldsFrame pass.old shared.old × Knows pass.old (suc local) }
    requires open { IsOpenLocal pass.old shared.old local × MayBorrow pass.old shared.old local }
    ensures value {
        Addresses pass.old pass.new shared.old shared.new result.0 λ it _ from to.
          it.plan.is_open local ≡ true
          → FindsRoom it (taken_by pass.old.out) from to local (source_of result.1) result.0
    }
    ensures exists {
        Stays pass.old pass.new × HoldsFrame pass.new shared.new × HasAddress pass.new.out result.0
    }
    ensures suits { MayStay shared.old local result.1 }
{
    match pass.result_address {
        Some(result) if shared.is_borrowing && shared.may_be_result(local) => {
            (address::at(&mut pass.out, word(result)), Source::Caller)
        }
        _ => (frame::buffer(pass, shared, local), Source::Buffer(local)),
    }
}

/// The value has been built there.
pub(super) fn leave_room<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    local: Local,
    room: Addr,
    within: Source,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.now
        × HasAddress pass.old.out room
        × Knows pass.old (suc local)
    }
    requires suits { MayStay shared.now local within }
    ensures value {
        Defining pass.old pass.new shared.now shared.now (room_loan local (source_of within)) room
    }
    ensures exists { Stays pass.old pass.new }
{
    if within.is_same(Source::Buffer(local)) {
        return copy::end_definition(pass, shared, local, room);
    }

    let loan = Loan {
        local,
        source: within,
        is_whole: true,
    };
    copy::point(pass, loan, room);
}
