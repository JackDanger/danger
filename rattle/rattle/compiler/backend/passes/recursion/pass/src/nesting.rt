// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the pass keeps for a statement while it rewrites a body inside it.

ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.recursion.specs.Nesting use IsFirstBody, IsNextArm };
ghost { from RattleLemmas.Options use IfSome };

use mir::{Arm, ArmBuf, Body, BodyBuf, Element, List, Operand, Statement};

/// A body that is partly rewritten.
#[derive(Drop)]
pub(crate) struct Partway<'a> {
    pub rest: Body<'a>,
    pub out: BodyBuf,
    pub depth: u32,
    /// How many variables had values at its start.
    pub known: usize,
}

/// Which body of a statement is being rewritten.
#[derive(Drop)]
pub(crate) enum Inner<'a> {
    Block,
    Loop,
    /// Keeps the false arm, not yet rewritten.
    OnTrue(Operand, Body<'a>),
    /// Keeps the true arm, already rewritten.
    OnFalse(Operand, BodyBuf),
    Arm(Switch<'a>, List<'a, u128>),
    Otherwise(Operand, ArmBuf),
}

#[derive(Drop)]
pub(crate) struct Switch<'a> {
    pub test: Operand,
    pub written: ArmBuf,
    pub left: List<'a, Arm<'a>>,
    pub otherwise: Body<'a>,
}

impl<'a> Switch<'a> {
    pub fn next_arm(mut self) -> (Body<'a>, Inner<'a>)
        ensures { IsNextArm self result.0 result.1 }
    {
        match self.left.next() {
            Some(arm) => (arm.body, Inner::Arm(self, arm.keys)),
            None => (self.otherwise, Inner::Otherwise(self.test, self.written)),
        }
    }
}

/// `None` if the statement has no body to rewrite.
pub(crate) fn first_body<'a>(statement: &Statement<'a>) -> Option<(Body<'a>, Inner<'a>)>
    ensures { IfSome result λ it. IsFirstBody (statement_of statement.now) it.0 it.1 }
{
    match statement {
        Statement::Block(body) => Some((body.clone(), Inner::Block)),
        Statement::Loop(body) => Some((body.clone(), Inner::Loop)),
        Statement::Cond(test, on_true, on_false) => {
            Some((on_true.clone(), Inner::OnTrue(*test, on_false.clone())))
        }
        Statement::Switch(test, arms, otherwise) => {
            let switch = Switch {
                test: *test,
                written: ArmBuf::new(),
                left: arms.copy(),
                otherwise: otherwise.clone(),
            };
            Some(switch.next_arm())
        }
        _ => None,
    }
}
