// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call whose result the next statement returns, so that the call can be a jump.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Size use body_size };
ghost { from Rattle.to_mid.specs.Internal.Control.Walking use CoversNames, WalksLeaves };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasFrame, IsSet as IsSet_, Knows, Stays, named_by_leaf
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Hints use Takes };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };

use super::lent;
use crate::call::plain;
use crate::function::Lowering;
use crate::shared::hints::Hints;
use crate::shared::{Shared, closed};
use mir::{Body, FunctionRef, Local, Operand, Statement};

/// What follows the next statement, if that returns this local.
fn after_return<'a>(rest: &Body<'a>, local: Local) -> Option<Body<'a>>
    ensures value {
        IfSome result
          λ later. body_of rest.now ≡ Mir.◌⨾◌ (Mir.return (Mir.copy local)) (body_of later)
    }
    ensures shorter {
        IfSome result λ later. body_size (body_of later) ≤ body_size (body_of rest.now)
    }
{
    let mut later = rest.clone();
    match later.next() {
        Some(Statement::Return(Operand::Copy(returned))) if returned == local => Some(later),
        _ => None,
    }
}

/// Returns whether the statement is such a call, which needs no loan. It has then taken the return.
pub(crate) fn answer<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    hints: &mut Hints,
    statement: &Statement<'_>,
    rest: &mut Body<'_>,
) -> bool
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.now
        × Knows pass.old (named_by_leaf statement.now)
        × (shared.now.is_generic ≡ false)
    }
    ensures value {
        IsTrue result
        → CoversNames pass.old shared.now (statement_of statement.now)
        → WalksLeaves pass.old pass.new shared.now shared.now
            (statement_of statement.now)
            (body_of rest.old)
            (body_of rest.new)
    }
    ensures same { IsFalse result → (pass.new ≡ pass.old) × (rest.new ≡ rest.old) }
    ensures shorter { body_size (body_of rest.new) ≤ body_size (body_of rest.old) }
    ensures hints { Takes hints.old hints.new 0 }
    ensures exists { Stays pass.old pass.new }
{
    let Statement::Call(local, FunctionRef::Function(id, generic_args), operands) = statement else {
        return false;
    };
    let Some(later) = after_return(rest, *local) else {
        return false;
    };
    let target = super::target_of(pass, statement);
    if generic_args.len() > 0 || !pass.loans.is_empty() || target.is_some() {
        return false;
    }
    if !closed::statement(pass, shared, statement) || lent::is_written(pass, statement) {
        return false;
    }
    if !plain::answer(pass, *local, *id, operands.clone()) {
        return false;
    }
    pass.loans = super::joining(pass, hints);
    *rest = later;
    true
}
