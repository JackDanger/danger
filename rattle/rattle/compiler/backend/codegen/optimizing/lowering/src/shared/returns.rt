// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Returns a value of an open type.

ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { from Rattle.to_mid.specs.Internal.Code use ReturnsWords, Writes };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Grows, HasRegister, HoldsFrame, IsSet as IsSet_, IsSound, Knows, Stays, named_by
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Closing use WalksOpen };
ghost { from Rattle.to_mid.specs.Internal.Shared.Returns use MayReturn, ReturnsCopy };
ghost { use RattleLanguage.Syntax as Mir };

use super::{Shared, copy, leaves};
use crate::builder::{Builder, test, word};
use crate::function::Lowering;
use crate::loans::Source;
use crate::place::address;
use crate::{Declined, loans};
use machine::Width;
use mid::{Cond, Reg, Term};
use mir::{Operand, Statement};

pub(super) fn return_value<level l>(pass: &mut Lowering<'_>, shared: &mut Shared, operand: Operand)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × HoldsFrame pass.old shared.old × Knows pass.old (named_by operand) }
    ensures value {
        WalksOpen pass.old pass.new shared.old shared.new (Mir.return (operand_of operand))
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    if !shared.is_open(pass, operand) {
        return leaves::lower_closed(pass, shared, Statement::Return(operand));
    }
    let Some(place) = pass.result_address else {
        return pass.out.declined = Some(Declined::Generic);
    };

    let Some(before) = shared.returning.take() else {
        return return_copy(pass, shared, place, operand);
    };
    return_if_there(pass, shared, place, operand);
    return_copy(pass, shared, place, operand);
    // Nothing runs after a return, so the loans may be any.
    pass.loans = before;
}

/// The optimizer sees that the value was built in its place.
fn return_if_there<level l>(pass: &mut Lowering<'_>, shared: &Shared, place: Reg, operand: Operand)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.now
        × HasRegister pass.old.out place
        × Knows pass.old (named_by operand)
    }
    ensures value { MayReturn pass.old pass.new shared.now shared.now place (operand_of operand) }
    ensures exists { Stays pass.old pass.new }
{
    let Operand::Copy(local) = operand else {
        return;
    };
    if shared.is_fixed(local) {
        return;
    }
    let Some(loan) = loans::find(&pass.loans, local) else {
        return;
    };

    let start = word(Reg { id: loan.local });
    let other = pass
        .out
        .skip_unless(test(Cond::Eq, Width::W64, start, word(place)));
    return_no_words(&mut pass.out);
    pass.out.bind(other);
}

fn return_copy<level l>(pass: &mut Lowering<'_>, shared: &mut Shared, place: Reg, operand: Operand)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × HasRegister pass.old.out place
        × Knows pass.old (named_by operand)
    }
    ensures value { ReturnsCopy pass.old pass.new shared.old shared.new place (operand_of operand) }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    let to = address::at(&mut pass.out, word(place));
    copy::write(pass, shared, to, Source::Caller, operand);
    return_no_words(&mut pass.out);
}

fn return_no_words(out: &mut Builder)
    requires { IsSound out.old }
    ensures value { Writes out.old out.new (ReturnsWords []) }
    ensures exists { Grows out.old out.new }
{
    let values = out.list_words(&[]);
    out.end(Term::Return { values });
}
