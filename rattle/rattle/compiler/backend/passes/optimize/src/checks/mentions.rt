// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lists the functions that a body calls or points to.

ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.mir.specs.Meaning use rvalue_of };
ghost { from Rattle.mir_optimizer.specs.Checks.Mentions use AddsMentions, of_any, of_statement };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use HoldsBodies };
ghost { from RattleLanguage.Syntax use assign };

use mir::{FunctionRef, Rvalue, Statement};

#[derive(Drop)]
pub enum Mention<'a> {
    Call(FunctionRef<'a>),
    Pointer(FunctionRef<'a>),
}

pub fn add_leaf<'a>(leaf: Statement<'a>, out: &mut Vec<Mention<'a>>)
    requires { HoldsBodies (statement_of leaf) → ⊥ }
    ensures { AddsMentions out.old out.new (of_statement (statement_of leaf)) }
{
    match leaf {
        Statement::Assign(_, value) => add(in_value(value), out),
        Statement::Call(_, name, _) => add(Some(Mention::Call(name)), out),
        _ => {}
    }
}

fn add<'a>(found: Option<Mention<'a>>, out: &mut Vec<Mention<'a>>)
    ensures { AddsMentions out.old out.new (of_any found) }
{
    match found {
        Some(mention) => out.push(mention),
        None => {}
    }
}

fn in_value<'a>(value: Rvalue<'a>) -> Option<Mention<'a>>
    ensures { of_any result ≡ of_statement (assign 0 (rvalue_of value)) }
{
    match value {
        Rvalue::FunctionPointer(name) => Some(Mention::Pointer(name)),
        _ => None,
    }
}
