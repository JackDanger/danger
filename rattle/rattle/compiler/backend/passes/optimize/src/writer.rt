// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes nested bodies, and reuses their memory.

ghost { from Rattle.mir.specs.Bodies use append, arms_with, body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, rvalue_of, ty_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Writing use
    Closes, IsWhole, Writes, arm_bodies, first_body, new_branch, new_cond, new_switch,
    numbered_arms, other_bodies, stacked, text as text_, texts, with_bodies
};
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Syntax use skip, ◌⨾◌ };
ghost { from RattleMirOptimizer.Copying use is_skip };

use crate::walk::Branch;
use mir::{
    Arm, ArmBuf, BodyBuf, GenericArg, List, Local, Operand, Projection, Rvalue, Statement, Ty,
};

#[derive(Drop)]
pub struct Writer {
    /// The body that is open. Whoever opened it holds the one around it.
    pub body: BodyBuf,
    spare: Vec<BodyBuf>,
    spare_lists: Vec<Vec<BodyBuf>>,

    // The arms of the branch that is being written move from the end of one to the other.
    closed: Vec<BodyBuf>,
    arms: ArmBuf,

    // These hold the lists of the statement that is being put together.
    pub operands: Vec<Operand>,
    pub projections: Vec<Projection>,
    pub arguments: Vec<GenericArg>,
}

impl Writer {
    pub fn new() -> Self {
        Writer {
            body: BodyBuf::new(),
            spare: Vec::new(),
            spare_lists: Vec::new(),
            closed: Vec::new(),
            arms: ArmBuf::new(),
            operands: Vec::new(),
            projections: Vec::new(),
            arguments: Vec::new(),
        }
    }

    pub fn push(&mut self, statement: &Statement<'_>)
        ensures { Writes self.old self.new (statement_of statement.now ⨾ skip) }
    {
        self.body.push(statement);
    }

    pub fn assign(&mut self, target: Local, rvalue: Rvalue<'_>)
        ensures { Writes self.old self.new (Syntax.assign target (rvalue_of rvalue) ⨾ skip) }
    {
        self.body.push(&Statement::Assign(target, rvalue));
    }

    pub fn copy(&mut self, target: Local, source: Operand)
        ensures {
            Writes self.old self.new
              (Syntax.assign target (Syntax.operand (operand_of source)) ⨾ skip)
        }
    {
        self.body
            .push(&Statement::Assign(target, Rvalue::Operand(source)));
    }

    /// Starts a nested body, and gives the one around it, which closing takes back.
    pub fn open(&mut self) -> BodyBuf
        ensures inner { text_ self.new ≡ skip }
        ensures outer { result ≡ self.old.body }
    {
        let mut inner = self.spare.pop().unwrap_or(BodyBuf::new());
        inner.clear();
        std::mem::replace(&mut self.body, inner)
    }

    pub fn close(&mut self, outer: BodyBuf) -> BodyBuf
        ensures inner { result ≡ self.old.body }
        ensures outer { self.new.body ≡ outer }
    {
        std::mem::replace(&mut self.body, outer)
    }

    pub fn recycle(&mut self, buffer: BodyBuf)
        ensures { self.new.body ≡ self.old.body }
    {
        self.spare.push(buffer);
    }

    pub fn append(&mut self, mut statements: BodyBuf)
        ensures { Writes self.old self.new (body_of statements) }
    {
        self.body.append(&mut statements);
        self.spare.push(statements);
    }

    pub fn close_block(&mut self, outer: BodyBuf)
        ensures { Closes self.old self.new outer Syntax.block }
    {
        let mut inner = self.close(outer);
        self.body.push_block(&mut inner);
        self.spare.push(inner);
    }

    pub fn close_loop(&mut self, outer: BodyBuf)
        ensures { Closes self.old self.new outer Syntax.loop }
    {
        let mut inner = self.close(outer);
        self.body.push_loop(&mut inner);
        self.spare.push(inner);
    }

    pub fn close_storage(&mut self, outer: BodyBuf, pointer: Local, ty: Ty)
        ensures { Closes self.old self.new outer (Syntax.with_storage pointer (ty_of ty)) }
    {
        let mut inner = self.close(outer);
        self.body.push_storage(pointer, ty, &mut inner);
        self.spare.push(inner);
    }

    /// Closes the body, and drops its statements.
    pub fn discard(&mut self, outer: BodyBuf) {
        let inner = self.close(outer);
        self.spare.push(inner);
    }

    /// A list for the arms of a branch.
    pub fn no_arms(&mut self) -> Vec<BodyBuf>
        ensures empty { result ≡ [] }
        ensures same { self.new.body ≡ self.old.body }
    {
        let mut arms = self.spare_lists.pop().unwrap_or(Vec::new());
        arms.clear();
        arms
    }

    pub fn close_arm(&mut self, outer: BodyBuf, arms: &mut Vec<BodyBuf>)
        ensures arms { arms.new ≡ arms.old ++ [ self.old.body ] }
        ensures outer { self.new.body ≡ outer }
    {
        arms.push(self.close(outer));
    }

    /// Writes a branch with the keys of `original`. If all the arms are empty, it writes nothing.
    pub fn write_branch(&mut self, test: Operand, original: &Branch<'_>, mut arms: Vec<BodyBuf>)
        requires whole { IsWhole original.now }
        requires count { length arms ≡ length (arm_bodies original.now) }
        ensures {
            Writes self.old self.new (new_branch (operand_of test) original.now (texts arms))
        }
    {
        if original.is_cond() {
            self.stack_arms(arms);
            self.write_cond(test);
        } else {
            let last = arms.pop().unwrap();
            self.stack_arms(arms);
            self.write_switch(test, original.keyed(), last);
        }
    }

    /// Writes a switch with one arm for each variant.
    pub fn write_match(&mut self, tag: Local, arms: Vec<BodyBuf>, otherwise: &Statement<'_>)
        ensures {
            Writes self.old self.new (
              Syntax.switch
                (Syntax.copy tag)
                (numbered_arms 0 (texts arms) (statement_of otherwise.now ⨾ skip))
              ⨾ skip)
        }
    {
        let outer = self.open();
        self.push(otherwise);
        let last = self.close(outer);

        self.stack_arms(arms);
        self.write_numbered(tag, last);
    }

    /// The first arm ends up on top.
    fn stack_arms(&mut self, mut arms: Vec<BodyBuf>)
        ensures arms { stacked self.new.closed ≡ texts arms }
        ensures same { self.new.body ≡ self.old.body }
    {
        self.closed.clear();
        'arms: while let Some(body) = arms.pop() {
            self.closed.push(body);
        }
        self.spare_lists.push(arms);
    }

    fn write_cond(&mut self, test: Operand)
        requires { length (stacked self.old.closed) ≡ 2 }
        ensures {
            let arms = stacked self.old.closed in
            Writes self.old self.new
              (new_cond (operand_of test) (first_body arms) (first_body (other_bodies arms)))
        }
    {
        let mut on_true = pop(&mut self.closed);
        let mut on_false = pop(&mut self.closed);
        let (first, second) = (is_empty(&on_true), is_empty(&on_false));
        push_cond(
            &mut self.body,
            first & second,
            test,
            &mut on_true,
            &mut on_false,
        );
        self.spare.push(on_true);
        self.spare.push(on_false);
    }

    fn write_switch<'b>(&mut self, test: Operand, mut keyed: List<'b, Arm<'b>>, mut last: BodyBuf)
        requires { length (stacked self.old.closed) ≡ length keyed }
        ensures {
            Writes self.old self.new (
              new_switch
                (operand_of test)
                (with_bodies keyed (stacked self.old.closed ++ [ body_of last ])))
        }
    {
        self.arms.clear();
        let mut are_empty = true;
        while let Some(arm) = keyed.next() {
            let mut body = pop(&mut self.closed);
            are_empty &= is_empty(&body);
            self.arms.push_arm(arm.keys.clone(), &mut body);
            self.spare.push(body);
        }

        are_empty &= is_empty(&last);
        push_switch(&mut self.body, are_empty, test, &mut self.arms, &mut last);
        self.spare.push(last);
    }

    fn write_numbered(&mut self, tag: Local, mut last: BodyBuf)
        ensures {
            Writes self.old self.new (
              Syntax.switch
                (Syntax.copy tag)
                (numbered_arms 0 (stacked self.old.closed) (body_of last))
              ⨾ skip)
        }
    {
        self.arms.clear();
        let mut variant = 0usize;
        while !self.closed.is_empty() {
            let mut body = pop(&mut self.closed);
            self.arms.push_arm(List::new(&[variant as u128]), &mut body);
            self.spare.push(body);
            variant += 1;
        }

        self.body
            .push_switch(Operand::Copy(tag), &mut self.arms, &mut last);
        self.spare.push(last);
    }
}

fn pop(stack: &mut Vec<BodyBuf>) -> BodyBuf
    requires { 0 < length (stacked stack.old) }
    ensures { stacked stack.old ≡ body_of result ∷ stacked stack.new }
{
    stack.pop().unwrap()
}

fn is_empty(body: &BodyBuf) -> bool
    ensures { result ≡ is_skip (body_of body.now) }
{
    body.as_body().is_empty()
}

fn push_cond(
    out: &mut BodyBuf,
    is_dropped: bool,
    test: Operand,
    on_true: &mut BodyBuf,
    on_false: &mut BodyBuf,
)
    ensures {
        body_of out.new
        ≡ append (body_of out.old) (
            cond is_dropped skip
              (Syntax.cond (operand_of test) (body_of on_true.old) (body_of on_false.old) ⨾ skip))
    }
{
    if !is_dropped {
        out.push_cond(test, on_true, on_false);
    }
}

fn push_switch(
    out: &mut BodyBuf,
    is_dropped: bool,
    test: Operand,
    arms: &mut ArmBuf,
    last: &mut BodyBuf,
)
    ensures {
        body_of out.new
        ≡ append (body_of out.old) (
            cond is_dropped skip
              (Syntax.switch (operand_of test) (arms_with body_of arms.old last.old) ⨾ skip))
    }
{
    if !is_dropped {
        out.push_switch(test, arms, last);
    }
}
