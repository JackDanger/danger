// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An array of uninitialized elements, which any bytes stand for.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mid.specs.Meaning use Regs };
ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { from Rattle.to_mid.specs.Internal.Builtins.Loops use FillsMemory };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Grows, Has, HasAddress, HasValue, IsSet as IsSet_, Knows, Stays, named_by
};
ghost { from Rattle.to_mid.specs.Internal.Moves use byte_of };
ghost { from Rattle.to_mid.specs.Internal.Shaped use IsSized };
ghost { from Rattle.to_mid.specs.Internal.Statements use LowersStatement };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use World };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.Option use none };

use crate::builder::{Builder, Word};
use crate::function::Lowering;
use crate::place::bulk;
use crate::value::{Source, Value};
use mid::Addr;
use mir::{Local, Operand};

pub(crate) fn repeat<level l>(pass: &mut Lowering<'_>, local: Local, operand: Operand)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by operand)
        × IsSized pass.old operand
    }
    ensures value {
        (ty : Mir.Ty)
        → LowersStatement pass.old pass.new
            (Mir.assign local (Mir.intrinsic (Mir.Intrinsic.repeat ty) [ operand_of operand ]))
    }
    ensures exists { Stays pass.old pass.new }
{
    if !needs_no_code(pass, local, operand) {
        bulk::repeat(pass, local, operand);
    }
}

fn needs_no_code<level l>(pass: &mut Lowering<'_>, local: Local, operand: Operand) -> bool
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by operand)
        × IsSized pass.old operand
    }
    ensures same { pass.new ≡ pass.old }
    ensures value {
        IsTrue result
        → (ty : Mir.Ty)
        → LowersStatement pass.old pass.old
            (Mir.assign local (Mir.intrinsic (Mir.Intrinsic.repeat ty) [ operand_of operand ]))
    }
{
    let home = pass.home(local);
    let Source::Memory(_) = home.source else {
        return false;
    };
    let Operand::Constant(..) = operand else {
        return false;
    };
    is_blank(pass.value(operand))
}

pub(crate) fn fill(out: &mut Builder, start: Addr, element: Value, count: Word)
    requires { HasAddress out.old start × HasValue out.old element × Has out.old count }
    ensures value { FillsMemory out.old out.new start element count }
    ensures exists { Grows out.old out.new }
{
    if !is_blank(element) {
        bulk::fill_memory(out, start, element, count);
    }
}

fn is_blank(value: Value) -> bool
    ensures {
        IsTrue result → (world : World) (regs : Regs) (i : ℕ) → byte_of world regs value i ≡ none
    }
{
    match value.source {
        Source::Pieces(run) => run.len == 0,
        _ => false,
    }
}
