// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rewrites a body, and each body inside it.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.one_thread.specs.Pass use is_alone };
ghost {
  from Rattle.plain_atomics.specs.Nesting use
    Entered, IsNextArm, IsReady, Steps, StepsIfReady, before_closing, before_statement, place_of
};
ghost { from Rattle.plain_atomics.specs.Rewriting use HasRoom, IsPlain };
ghost { from Rattle.plain_atomics.specs.Surveyed use Covers, HasUpdate };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use OnTrue };

use crate::rewrite::{Variables, plain_assign};
use mir::{Arm, ArmBuf, Body, BodyBuf, List, Local, Operand, Statement, Ty, Walk};
use std::mem::replace;

/// Which body of a statement is being rewritten.
#[derive(Drop)]
pub(crate) enum Inner<'a> {
    Storage(Local, Ty),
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
    test: Operand,
    written: ArmBuf,
    left: List<'a, Arm<'a>>,
    otherwise: Body<'a>,
}

impl<'a> Switch<'a> {
    fn next_arm(mut self) -> (Body<'a>, Inner<'a>)
        ensures { IsNextArm self result.0 result.1 }
    {
        match self.left.next() {
            Some(arm) => (arm.body, Inner::Arm(self, arm.keys)),
            None => (self.otherwise, Inner::Otherwise(self.test, self.written)),
        }
    }
}

#[derive(Drop)]
pub(crate) struct Rewrite<'a> {
    /// Each frame has what is written of the body around it.
    walk: Walk<'a, (Inner<'a>, BodyBuf)>,
    /// What is written of the innermost body.
    out: BodyBuf,
}

/// `None` if the body has a `WithWitness` at any depth.
pub(crate) fn plain_body(body: Body<'_>, new: Variables<'_>) -> Option<BodyBuf>
    requires room { HasRoom new }
    requires alone { is_alone (body_of body) ≡ true }
    requires covered { Covers new.types.now λ ty. HasUpdate ty (body_of body) }
    ensures { IfSome result (λ it. IsPlain new (body_of body) (body_of it)) }
{
    let mut rewrite = Rewrite {
        walk: Walk::new(body),
        out: BodyBuf::new(),
    };
    'steps: loop {
        if let Some(statement) = rewrite.walk.next() {
            if !rewrite.statement(statement, new) {
                return None;
            }
        } else if let Some((inner, outer)) = rewrite.walk.leave() {
            rewrite.close(inner, outer);
        } else {
            return Some(rewrite.out);
        }
    }
}

impl<'a> Rewrite<'a> {
    fn statement(&mut self, statement: Statement<'a>, new: Variables<'_>) -> bool
        requires room { HasRoom new }
        requires ready { IsReady new (before_statement self.old (statement_of statement)) }
        ensures {
            OnTrue result (
              Steps new
                (before_statement self.old (statement_of statement))
                (place_of self.new))
        }
    {
        match statement {
            Statement::Assign(target, rvalue) => plain_assign(target, rvalue, new, &mut self.out),
            Statement::WithWitness(..) => return false,
            Statement::WithStorage(pointer, ty, body) => {
                self.enter(body, Inner::Storage(pointer, ty));
            }
            Statement::Cond(test, on_true, on_false) => {
                self.enter(on_true, Inner::OnTrue(test, on_false));
            }
            Statement::Switch(test, left, otherwise) => {
                let switch = Switch {
                    test,
                    written: ArmBuf::new(),
                    left,
                    otherwise,
                };
                let (body, inner) = switch.next_arm();
                self.enter(body, inner);
            }
            Statement::Block(body) => self.enter(body, Inner::Block),
            Statement::Loop(body) => self.enter(body, Inner::Loop),
            other => self.out.push(&other),
        }
        true
    }

    fn enter(&mut self, body: Body<'a>, inner: Inner<'a>)
        ensures { Entered self.old body inner self.new }
    {
        let outer = replace(&mut self.out, BodyBuf::new());
        self.walk.enter(body, (inner, outer));
    }

    /// Writes the statement whose body has ended, or enters its next arm.
    fn close(&mut self, inner: Inner<'a>, outer: BodyBuf)
        ensures { StepsIfReady (before_closing self.old inner outer) (place_of self.new) }
    {
        let mut written = replace(&mut self.out, outer);
        match inner {
            Inner::Storage(pointer, ty) => self.out.push_storage(pointer, ty, &mut written),
            Inner::Block => self.out.push_block(&mut written),
            Inner::Loop => self.out.push_loop(&mut written),
            Inner::OnTrue(test, on_false) => self.enter(on_false, Inner::OnFalse(test, written)),
            Inner::OnFalse(test, mut on_true) => {
                self.out.push_cond(test, &mut on_true, &mut written);
            }
            Inner::Arm(mut switch, keys) => {
                switch.written.push_arm(keys, &mut written);
                let (body, next) = switch.next_arm();
                self.enter(body, next);
            }
            Inner::Otherwise(test, mut arms) => {
                self.out.push_switch(test, &mut arms, &mut written);
            }
        }
    }
}
