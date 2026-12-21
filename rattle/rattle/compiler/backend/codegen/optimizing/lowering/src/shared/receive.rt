// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Open parameters. The address of each arrives in its local's own register.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.to_mid.specs.Internal.Existing use HoldsFrame, IsSet as IsSet_, Knows, Stays };
ghost { from Rattle.to_mid.specs.Internal.Shared.Hints use HasHints, Takes };
ghost { from Rattle.to_mid.specs.Internal.Shared.Receiving use Receives, ReceivesNext };

use super::hints::Hints;
use super::{Shared, copy};
use crate::builder::word;
use crate::function::Lowering;
use crate::loans::{Loan, Source};
use crate::place::address;
use mid::Reg;
use mir::{Local, Operand};

pub(super) fn copy_parameters<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    hints: &mut Hints,
    count: u32,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old count
        × HasHints pass.old shared.old hints.old count
    }
    ensures hints { Takes hints.old hints.new count }
    ensures value { Receives pass.old pass.new shared.old shared.new count }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    for local in 0..count {
        copy_parameter(pass, shared, hints, local);
    }
}

fn copy_parameter<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    hints: &mut Hints,
    local: Local,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × HasHints pass.old shared.old hints.old 1
    }
    ensures hints { Takes hints.old hints.new 1 }
    ensures value { ReceivesNext pass.old pass.new shared.old shared.new local }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    let hint = hints.take();
    if shared.is_open(pass, Operand::Copy(local)) {
        let from = address::at(&mut pass.out, word(Reg { id: local }));
        let loan = Loan {
            local,
            source: Source::Caller,
            is_whole: true,
        };
        copy::begin_definition(pass, shared, hints, hint, local);
        copy::read(pass, shared, from, loan);
    }
}
