// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opening and closing statements.

ghost {
  from Rattle.elaborate.specs.Internal.Balance use Allows, IsAt, IsOpener, after_arm, mark_of
};
ghost { from Rattle.elaborate.specs.Internal.Drafting use HasOp, IsBalanced };
ghost {
  from Rattle.elaborate.specs.Internal.Emitting use
    Advances, CanEmit, Continues, IsBefore, IsInBody, IsInScope, IsInnermost, IsOutermost, Reaches,
    beneath, takes_in
};
ghost { from Rattle.elaborate.specs.Internal.Ends use op_terms, run_end };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends };
ghost { from Rattle.elaborate.types use draft-balance-Mark as Mark, emit-nesting-Open as Open };
ghost { from native.List use length as vec_len };

use crate::context::Context;
use crate::draft::balance::{Mark, mark, read};
use crate::emit::Emitter;
use crate::op::{List, Name, Op};
use crate::place::Place;
use base::Span;
use body::{Level, Site, Statement, Variable};
use stack::Stack;

/// What is left to do when a statement closes.
#[derive(Clone, Copy)]
pub(crate) enum Open {
    /// A scope with no variables, which isn't written.
    Empty,
    Scope,
    /// One that isn't written yet, since it begins with its first arm.
    Switch(Site, body::Place),
    /// With its destination, and the variable that its result goes to.
    Await(Place, Variable),
    Other,
}

/// The open statements, each with how many variables were in scope before it.
type Around = Stack<(Open, usize)>;

impl Emitter {
    #[inline(never)]
    pub(crate) fn statements(&mut self, cx: &mut Context<'_>)
        requires nests { IsBalanced self.old.draft × IsInBody self.old × IsOutermost self.old }
        requires known { CanEmit self.old cx.old.types }
        ensures advances { Advances self.old self.new × IsOutermost self.new }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        let (mut around, mut position) = (Stack::new(), 0);
        while let Some((op, span, name)) = read(&self.draft, position) {
            self.move_to(position, span);
            self.find_residents();
            self.follow(cx, position, op, name, &mut around);
            position += 1;
        }
    }

    #[inline(always)]
    pub(super) fn move_to(&mut self, position: usize, span: Span)
        ensures { Continues self.old self.new }
    {
        self.position = position;
        self.span = span;
    }

    #[inline(always)]
    fn follow(
        &mut self,
        cx: &mut Context<'_>,
        position: usize,
        op: Op,
        name: Name,
        around: &mut Around,
    )
        requires op { HasOp self.old.draft op × IsInBody self.old }
        requires at {
            IsAt self.old.draft.written position op × IsBefore self.old around.old position
        }
        requires known { CanEmit self.old cx.old.types × (op_terms op ≤ cx.old.types.terms) }
        ensures advances {
            Advances self.old self.new × IsBefore self.new around.new (position + 1)
        }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        if let Op::Arm(keys) = op {
            let (innermost, start) = around.pop().unwrap();
            return around.push((self.arm(innermost, keys), start));
        }
        match mark(op) {
            Mark::Opens(_) => {
                let start = self.in_scope.len();
                around.push((self.open(cx, op, name), start));
            }
            Mark::Close => {
                let (innermost, start) = around.pop().unwrap();
                self.close(cx, innermost, start);
            }
            _ if self.liveness.has_awaits() => self.op_in_coroutine(cx, op, name),
            _ => self.op(cx, op, name),
        }
    }

    fn open(&mut self, cx: &mut Context<'_>, op: Op, name: Name) -> Open
        requires op { HasOp self.old.draft op × IsOpener op × IsInBody self.old }
        requires known { CanEmit self.old cx.old.types × (op_terms op ≤ cx.old.types.terms) }
        ensures reaches {
            Reaches self.old self.new self.new.builder.opened × IsInnermost self.new result
        }
        ensures nests {
            (mark_of op ≡ Mark.Opens (takes_in result self.new.builder.opened))
            × (beneath result self.new.builder.opened ≡ self.old.builder.opened)
        }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        let site = self.site(cx, name);
        match op {
            Op::Scope(scope) if self.draft.variables_of(scope).is_empty() => return Open::Empty,
            Op::Scope(scope) => {
                self.begin_scope(cx, scope);
                return Open::Scope;
            }
            Op::Switch(place) => return Open::Switch(site, self.place(cx, place)),
            Op::Await {
                destination,
                future,
                polled,
                witness,
                live,
            } => {
                let result = self.begin_await(cx, site, destination, future, polled, witness, live);
                return Open::Await(destination, result);
            }
            Op::Branch(value) => {
                let condition = self.operand(cx, value);
                self.builder.begin_branch(site, condition);
            }
            Op::Block => self.builder.begin_block(site),
            Op::Loop => self.builder.begin_loop(site),
            _ => unreachable!(),
        }
        Open::Other
    }

    fn arm(&mut self, it: Open, list: List) -> Open
        requires keys { run_end list ≤ self.old.draft.keys }
        requires fits {
            IsInnermost self.old it
            × Allows (Mark.Arm list.len) (takes_in it self.old.builder.opened ∷ [])
        }
        ensures reaches {
            Reaches self.old self.new self.new.builder.opened × IsInnermost self.new result
        }
        ensures nests {
            (takes_in result self.new.builder.opened ≡ after_arm list.len)
            × (beneath result self.new.builder.opened ≡ beneath it self.old.builder.opened)
        }
    {
        let keys = self.draft.keys(list);
        if let Open::Switch(site, subject) = it {
            self.builder.begin_switch(site, subject, keys);
        } else if keys.is_empty() {
            self.builder.begin_otherwise();
        } else {
            self.builder.begin_arm(keys);
        }
        Open::Other
    }

    fn close(&mut self, cx: &mut Context<'_>, it: Open, start: usize)
        requires it { IsInnermost self.old it × (start ≤ vec_len self.old.in_scope) }
        requires known { CanEmit self.old cx.old.types }
        ensures advances { Advances self.old self.new × (start ≤ vec_len self.new.in_scope) }
        ensures nests { self.new.builder.opened ≡ beneath it self.old.builder.opened }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        match it {
            Open::Empty => {}
            Open::Scope => self.end_scope(start),
            Open::Switch(site, subject) => {
                self.builder.begin_switch(site, subject, &[]);
                self.builder
                    .push(Site::at(self.span), Statement::Unreachable);
                self.builder.end();
            }
            Open::Await(destination, output) => {
                self.builder.end();
                self.deliver(cx, destination, output);
            }
            Open::Other => self.end_statement(),
        }
    }

    fn end_statement(&mut self)
        requires { IsInnermost self.old Open.Other }
        ensures { Reaches self.old self.new (drop 1 self.old.builder.opened) }
    {
        if let Some(
            Level::Switch {
                has_otherwise: false,
            },
        ) = self.builder.innermost()
        {
            self.builder.begin_otherwise();
            self.builder
                .push(Site::at(self.span), Statement::Unreachable);
        }
        self.builder.end();
    }

    pub(crate) fn end_scope(&mut self, start: usize)
        requires { IsInScope self.old × (start ≤ vec_len self.old.in_scope) }
        ensures advances { Advances self.old self.new × (vec_len self.new.in_scope ≡ start) }
        ensures nests { self.new.builder.opened ≡ drop 1 self.old.builder.opened }
    {
        self.builder.end_scope(&self.in_scope[start..]);
        self.in_scope.truncate(start);
        self.slots.end_scope(start);
        self.macro_names.truncate(start);
    }
}
