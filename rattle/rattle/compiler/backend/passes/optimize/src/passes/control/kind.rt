// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a statement leads to the next.

ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.mir_optimizer.specs.Control.Progress use IsKindOf };

use mir::Statement;

#[derive(Clone, Copy)]
pub enum Kind {
    Straight,
    Ending,
    Exit(u32),
    Compound,
}

pub fn kind_of(statement: &Statement<'_>) -> Kind
    ensures { IsKindOf result (statement_of statement.now) }
{
    match statement {
        Statement::Assign(..)
        | Statement::Store(..)
        | Statement::Vector(..)
        | Statement::Bulk(..)
        | Statement::Call(..)
        | Statement::ReadConstant(..)
        | Statement::Label(_) => Kind::Straight,
        Statement::Return(_) | Statement::Abort(_) | Statement::Unreachable => Kind::Ending,
        Statement::Exit(depth) => Kind::Exit(*depth),
        _ => Kind::Compound,
    }
}
