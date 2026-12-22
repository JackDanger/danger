// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rewrites a body, and each body inside it.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use rvalue_of };
ghost {
  from Rattle.static_loads.specs.Nesting use
    AlwaysSteps, Entered, IsNextArm, Passes, Steps, before_closing, before_statement, place_of
};
ghost { from Rattle.static_loads.specs.Scalars use IsFoldedWith, known_in };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleStaticReads.Folded use nothing };

use crate::parts::built_from;
use crate::pointers::{Own, Pointers, fold, no_pointers, note, pointee};
use crate::scalars::Statics;
use crate::steady::{is_free, keeps, spares};
use mir::{Arm, ArmBuf, Body, BodyBuf, List, Local, Operand, Rvalue, Statement, Ty, Walk};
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
    /// What the assignments just before have shown.
    pointers: Pointers,
}

/// `None` if a statement gives a steady local another value.
pub(crate) fn fold_body(body: Body<'_>, statics: &Statics<'_>, own: &Own<'_>) -> Option<BodyBuf>
    ensures {
        IfSome result λ it. IsFoldedWith statics.now own.now (body_of body) (body_of it)
    }
{
    let mut rewrite = Rewrite {
        walk: Walk::new(body),
        out: BodyBuf::new(),
        pointers: no_pointers(),
    };
    'steps: loop {
        if let Some(statement) = rewrite.walk.next() {
            if !rewrite.statement(statement, statics, own) {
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
    fn statement(&mut self, statement: Statement<'a>, statics: &Statics<'_>, own: &Own<'_>) -> bool
        ensures {
            IsTrue result
            → Steps statics.now own.now
                (before_statement self.old (statement_of statement))
                (place_of self.new)
        }
    {
        match statement {
            Statement::Assign(target, rvalue) => self.assign(target, rvalue, statics, own),
            other => {
                self.pointers = no_pointers();
                self.other(other, own)
            }
        }
    }

    fn assign(
        &mut self,
        target: Local,
        rvalue: Rvalue<'a>,
        statics: &Statics<'_>,
        own: &Own<'_>,
    ) -> bool
        ensures {
            IsTrue result
            → Steps statics.now own.now
                (before_statement self.old (Syntax.assign target (rvalue_of rvalue)))
                (place_of self.new)
        }
    {
        let found = pointee(&rvalue, &self.pointers, statics, own);
        if !keeps(&own.steady, target, found) {
            return false;
        }
        let built = built_from(target, &rvalue, &self.pointers, statics, own);
        let folded = fold(rvalue, &built, &self.pointers, statics, own);
        self.out.push(&Statement::Assign(target, folded));
        note(&mut self.pointers, target, found);
        true
    }

    fn other(&mut self, statement: Statement<'a>, own: &Own<'_>) -> bool
        requires { known_in self.old.pointers ≡ nothing }
        ensures {
            IsTrue result
            → Passes own.now self.old (statement_of statement) (place_of self.new)
        }
    {
        match statement {
            Statement::WithStorage(pointer, ty, body) => {
                if !is_free(&own.steady, pointer as u64) {
                    return false;
                }
                self.enter(body, Inner::Storage(pointer, ty));
                true
            }
            Statement::Cond(test, on_true, on_false) => {
                self.enter(on_true, Inner::OnTrue(test, on_false));
                true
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
                true
            }
            Statement::Block(body) => {
                self.enter(body, Inner::Block);
                true
            }
            Statement::Loop(body) => {
                self.enter(body, Inner::Loop);
                true
            }
            other => {
                if !spares(&own.steady, &other) {
                    return false;
                }
                self.out.push(&other);
                true
            }
        }
    }

    fn enter(&mut self, body: Body<'a>, inner: Inner<'a>)
        ensures { Entered self.old body inner self.new }
    {
        let outer = replace(&mut self.out, BodyBuf::new());
        self.walk.enter(body, (inner, outer));
    }

    /// Writes the statement whose body has ended, or enters its next arm.
    fn close(&mut self, inner: Inner<'a>, outer: BodyBuf)
        ensures { AlwaysSteps (before_closing self.old inner outer) (place_of self.new) }
    {
        self.pointers = no_pointers();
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
