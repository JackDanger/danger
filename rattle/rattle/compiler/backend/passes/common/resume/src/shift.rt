// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies code into a piece, where its exits have other blocks to leave.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost {
  from Rattle.resume.specs.Shifting use
    Entered, IsNextArm, above, before_closing, before_statement, outcome
};
ghost { from Rattle.specializer_rules.specs.Shifting use shifted };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::pieces::Target;
use base::ItemId;
use mir::{Arm, ArmBuf, Body, BodyBuf, List, Local, Operand, Statement, Term, Ty, Walk};
use std::mem::replace;

/// Where the exits that leave some code go.
#[derive(Clone, Copy)]
pub(crate) struct Exits<'a> {
    /// Innermost first. Any further exit leaves every piece too.
    pub(crate) targets: &'a [Target],
    /// The piece that follows the copy.
    pub(crate) nearest: Target,
}

/// `None` if a depth overflows.
pub(crate) fn with_exits<'a>(body: Body<'a>, by: Exits<'a>) -> Option<BodyBuf>
    ensures { IfSome result λ it. body_of it ≡ shifted (above by 0) (body_of body) }
{
    let mut shift = Shift {
        by,
        depth: 0,
        walk: Walk::new(body),
        out: BodyBuf::new(),
    };
    'steps: loop {
        if let Some(statement) = shift.walk.next() {
            if !shift.statement(statement) {
                return None;
            }
        } else if let Some(frame) = shift.walk.leave() {
            shift.close(frame);
        } else {
            return Some(shift.out);
        }
    }
}

#[derive(Drop)]
struct Shift<'a> {
    by: Exits<'a>,
    /// The blocks and loops of the body that are open.
    depth: u32,
    walk: Walk<'a, Open<'a>>,
    /// What is written of the innermost body.
    out: BodyBuf,
}

/// A statement that is being copied, and the body around it.
#[derive(Drop)]
struct Open<'a> {
    inner: Inner<'a>,
    outer: BodyBuf,
    depth: u32,
}

/// Which body of the statement is being copied.
#[derive(Drop)]
enum Inner<'a> {
    Storage(Local, Ty),
    Witness(Operand, ItemId, List<'a, Term<'a>>, List<'a, Ty>),
    Block,
    Loop,
    /// Keeps the false arm, not yet copied.
    OnTrue(Operand, Body<'a>),
    /// Keeps the true arm, already copied.
    OnFalse(Operand, BodyBuf),
    Arm(Switch<'a>, List<'a, u128>),
    Otherwise(Operand, ArmBuf),
}

#[derive(Drop)]
struct Switch<'a> {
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

impl<'a> Shift<'a> {
    /// Gives `false` if a depth overflows.
    fn statement(&mut self, statement: Statement<'a>) -> bool
        ensures {
            IsTrue result
            → outcome self.new ≡ before_statement self.old (statement_of statement)
        }
    {
        let depth = self.depth;
        match statement {
            Statement::WithStorage(pointer, ty, body) => {
                self.enter(body, Inner::Storage(pointer, ty), depth);
            }
            Statement::WithWitness(table, id, terms, variables, body) => {
                self.enter(body, Inner::Witness(table, id, terms, variables), depth);
            }
            Statement::Cond(test, on_true, on_false) => {
                self.enter(on_true, Inner::OnTrue(test, on_false), depth);
            }
            Statement::Switch(test, left, otherwise) => {
                let switch = Switch {
                    test,
                    written: ArmBuf::new(),
                    left,
                    otherwise,
                };
                let (body, inner) = switch.next_arm();
                self.enter(body, inner, depth);
            }
            Statement::Block(body) => {
                let Some(inside) = depth.checked_add(1) else {
                    return false;
                };
                self.enter(body, Inner::Block, inside);
            }
            Statement::Loop(body) => {
                let Some(inside) = depth.checked_add(1) else {
                    return false;
                };
                self.enter(body, Inner::Loop, inside);
            }
            Statement::Exit(levels) => {
                let Some(moved) = moved(levels, depth, self.by) else {
                    return false;
                };
                self.out.push(&Statement::Exit(moved));
            }
            other => self.out.push(&other),
        }
        true
    }

    fn enter(&mut self, body: Body<'a>, inner: Inner<'a>, inside: u32)
        ensures { Entered self.old body inner inside self.new }
    {
        let outer = replace(&mut self.out, BodyBuf::new());
        let depth = replace(&mut self.depth, inside);
        let frame = Open {
            inner,
            outer,
            depth,
        };
        self.walk.enter(body, frame);
    }

    /// Writes the statement whose body has ended, or enters its next arm.
    fn close(&mut self, frame: Open<'a>)
        ensures { outcome self.new ≡ before_closing self.old frame }
    {
        let Open {
            inner,
            outer,
            depth,
        } = frame;
        let mut written = replace(&mut self.out, outer);
        self.depth = depth;
        match inner {
            Inner::Storage(pointer, ty) => self.out.push_storage(pointer, ty, &mut written),
            Inner::Witness(table, id, terms, variables) => {
                self.out
                    .push_witness(table, id, &terms, &variables, &mut written);
            }
            Inner::Block => self.out.push_block(&mut written),
            Inner::Loop => self.out.push_loop(&mut written),
            Inner::OnTrue(test, on_false) => {
                self.enter(on_false, Inner::OnFalse(test, written), depth);
            }
            Inner::OnFalse(test, mut on_true) => {
                self.out.push_cond(test, &mut on_true, &mut written);
            }
            Inner::Arm(mut switch, keys) => {
                switch.written.push_arm(keys, &mut written);
                let (body, next) = switch.next_arm();
                self.enter(body, next, depth);
            }
            Inner::Otherwise(test, mut arms) => {
                self.out.push_switch(test, &mut arms, &mut written);
            }
        }
    }
}

fn moved(levels: u32, depth: u32, by: Exits<'_>) -> Option<u32>
    ensures { IfSome result λ it. it ≡ above by depth levels }
{
    if levels < depth {
        return Some(levels);
    }
    leaving(levels - depth, by)?.checked_add(depth)
}

fn leaving(levels: u32, by: Exits<'_>) -> Option<u32>
    ensures { IfSome result λ it. it ≡ above by 0 levels }
{
    let count = u32::try_from(by.targets.len()).ok()?;
    if levels < count {
        return by.nearest.checked_sub(by.targets[levels as usize]);
    }
    (levels - count).checked_add(by.nearest)?.checked_add(1)
}
