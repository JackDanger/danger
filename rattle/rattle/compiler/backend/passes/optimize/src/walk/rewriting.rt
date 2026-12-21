// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps of `rewrite`.

ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost {
  from Rattle.mir_optimizer.specs.Steps.Rewriting use
    CanGoOn, CanOpen, GoesOnWith, OpensBefore, steps
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use IsBranch };
ghost { from Rattle.mir_optimizer.types use walk-tasks-Task as Task };
ghost { from Rattle.stack.specs.Machine use CanResume, Goes, GoesOn, borrowed, lifted };

use super::tasks::{Arms, Frame, Rest, Task};
use super::{Branch, Nesting, Rewriter, holds_bodies};
use crate::writer::Writer;
use limits::MAX_IDS;
use mir::{Body, Statement};
use stack::{Machine, Step};

pub struct Rewrite<'x, R> {
    pub rewriter: &'x mut R,
    pub out: &'x mut Writer,
}

/// A derive would bound every parameter.
impl<'x, level m, R> Drop<m> for Rewrite<'x, R> {
    ghost dropped = { λ it. Lift {0, m} ((it.rewriter.new ≡ it.rewriter.old) × (it.out.new ≡ it.out.old)) };

    #[partial]
    fn drop(&mut self);
}

type Next<'b> = Step<Task<'b>, Frame<'b>, ()>;

impl<'x, 'b, R: Rewriter> Machine<Task<'b>> for Rewrite<'x, R> {
    type Frame = Frame<'b>;

    type Value = ();

    ghost contract = {
        borrowed {Names = _ × _}
          (λ it. (it.rewriter.old, it.out.old))
          (λ it. (it.rewriter.new, it.out.new))
          (lifted (steps (record { rewriting = R-Rewriter.rewriting; table = R-Rewriter.table; scoping = R-Rewriter.scoping; exits = R-Rewriter.exits; reading = R-Rewriter.reading; typing = R-Rewriter.typing })))
    };

    #[inline(always)]
    fn start(&mut self, task: Task<'b>) -> Next<'b> {
        match task {
            Task::Body(body, nesting) => leaves(body, nesting, self.rewriter, self.out),
            Task::Inside(statement, nesting) => alone(statement, nesting, self.rewriter, self.out),
        }
    }

    #[inline(always)]
    fn resume(&mut self, frame: Frame<'b>, value: ()) -> Next<'b> {
        close(frame, self.rewriter, self.out)
    }
}

/// Rewrites as far as the first statement that holds bodies.
#[inline(always)]
fn leaves<'b, R: Rewriter>(
    mut body: Body<'b>,
    nesting: Nesting,
    rewriter: &mut R,
    out: &mut Writer,
) -> Next<'b>
    requires { (steps (record { rewriting = R-Rewriter.rewriting; table = R-Rewriter.table; scoping = R-Rewriter.scoping; exits = R-Rewriter.exits; reading = R-Rewriter.reading; typing = R-Rewriter.typing })).Pre (rewriter.old, out.old) (Task.Body body nesting) }
    ensures {
        Goes
          (steps (record { rewriting = R-Rewriter.rewriting; table = R-Rewriter.table; scoping = R-Rewriter.scoping; exits = R-Rewriter.exits; reading = R-Rewriter.reading; typing = R-Rewriter.typing }))
          (rewriter.old, out.old)
          (Task.Body body nesting)
          (rewriter.new, out.new)
          result
    }
{
    while let Some(statement) = body.next() {
        if holds_bodies(&statement) {
            return open(&statement, Rest { body, nesting }, rewriter, out);
        }
        rewriter.leaf(statement, nesting, out);
    }
    Step::Done(())
}

/// Rewrites one statement, with nothing after it.
fn alone<'b, R: Rewriter>(
    statement: &'b Statement<'b>,
    nesting: Nesting,
    rewriter: &mut R,
    out: &mut Writer,
) -> Next<'b>
    requires { (steps (record { rewriting = R-Rewriter.rewriting; table = R-Rewriter.table; scoping = R-Rewriter.scoping; exits = R-Rewriter.exits; reading = R-Rewriter.reading; typing = R-Rewriter.typing })).Pre (rewriter.old, out.old) (Task.Inside statement nesting) }
    ensures {
        Goes
          (steps (record { rewriting = R-Rewriter.rewriting; table = R-Rewriter.table; scoping = R-Rewriter.scoping; exits = R-Rewriter.exits; reading = R-Rewriter.reading; typing = R-Rewriter.typing }))
          (rewriter.old, out.old)
          (Task.Inside statement nesting)
          (rewriter.new, out.new)
          result
    }
{
    let body = Body::empty();
    open(statement, Rest { body, nesting }, rewriter, out)
}

/// Starts on the statement's first body. If it is nested too deeply, refuses and goes on after it.
#[inline(always)]
fn open<'b, R: Rewriter>(
    statement: &Statement<'b>,
    rest: Rest<'b>,
    rewriter: &mut R,
    out: &mut Writer,
) -> Next<'b>
    requires { CanOpen (record { rewriting = R-Rewriter.rewriting; table = R-Rewriter.table; scoping = R-Rewriter.scoping; exits = R-Rewriter.exits; reading = R-Rewriter.reading; typing = R-Rewriter.typing }) rewriter.old rest.nesting.targets (statement_of statement.now) }
    ensures {
        OpensBefore (record { rewriting = R-Rewriter.rewriting; table = R-Rewriter.table; scoping = R-Rewriter.scoping; exits = R-Rewriter.exits; reading = R-Rewriter.reading; typing = R-Rewriter.typing })
          (rewriter.old, out.old)
          (statement_of statement.now)
          rest
          (rewriter.new, out.new)
          result
    }
{
    let nesting = rest.nesting;
    if nesting.targets >= MAX_IDS {
        rewriter.refuse();
        return Step::Tail(Task::Body(rest.body, nesting));
    }
    match statement {
        Statement::Block(inner) => {
            let outer = out.open();
            Step::Call(
                Task::Body(inner.clone(), nesting.in_target()),
                Frame::Block(outer, rest),
            )
        }
        Statement::Loop(inner) => {
            let outer = out.open();
            Step::Call(
                Task::Body(inner.clone(), nesting.in_target()),
                Frame::Loop(outer, rest),
            )
        }
        Statement::WithStorage(pointer, ty, inner) => {
            let outer = out.open();
            let kept = rewriter.storage(*pointer, *ty, out);
            let frame = Frame::Storage(outer, kept.0, kept.1, rest);
            Step::Call(Task::Body(inner.clone(), nesting), frame)
        }
        Statement::Cond(..) => open_branch(statement, rest, rewriter, out),
        Statement::Switch(..) => open_branch(statement, rest, rewriter, out),
        _ => unreachable!(),
    }
}

fn open_branch<'b, R: Rewriter>(
    statement: &Statement<'b>,
    rest: Rest<'b>,
    rewriter: &mut R,
    out: &mut Writer,
) -> Next<'b>
    requires branch { IsBranch (statement_of statement.now) }
    requires ready {
        CanOpen (record { rewriting = R-Rewriter.rewriting; table = R-Rewriter.table; scoping = R-Rewriter.scoping; exits = R-Rewriter.exits; reading = R-Rewriter.reading; typing = R-Rewriter.typing }) rewriter.old rest.nesting.targets (statement_of statement.now)
    }
    ensures {
        OpensBefore (record { rewriting = R-Rewriter.rewriting; table = R-Rewriter.table; scoping = R-Rewriter.scoping; exits = R-Rewriter.exits; reading = R-Rewriter.reading; typing = R-Rewriter.typing })
          (rewriter.old, out.old)
          (statement_of statement.now)
          rest
          (rewriter.new, out.new)
          result
    }
{
    let original = Branch::of(statement);
    let arms = Box::new(Arms {
        test: rewriter.test(original.test()),
        left: original.copy(),
        original,
        written: out.no_arms(),
        nesting: rest.nesting,
        rest,
    });
    next_arm(arms, rewriter, out)
}

#[inline(always)]
fn next_arm<'b, R: Rewriter>(mut arms: Box<Arms<'b>>, rewriter: &R, out: &mut Writer) -> Next<'b>
    requires { CanGoOn (record { rewriting = R-Rewriter.rewriting; table = R-Rewriter.table; scoping = R-Rewriter.scoping; exits = R-Rewriter.exits; reading = R-Rewriter.reading; typing = R-Rewriter.typing }) rewriter.now arms }
    ensures { GoesOnWith (record { rewriting = R-Rewriter.rewriting; table = R-Rewriter.table; scoping = R-Rewriter.scoping; exits = R-Rewriter.exits; reading = R-Rewriter.reading; typing = R-Rewriter.typing }) rewriter.now arms out.old out.new result }
{
    let it = &mut *arms;
    match it.left.next_arm() {
        Some(arm) => {
            let inner = Task::Body(arm.body, it.nesting);
            let outer = out.open();
            Step::Call(inner, Frame::Arm(outer, arms))
        }
        None => {
            let Arms {
                test,
                original,
                written,
                rest,
                ..
            } = Box::into_inner(arms);
            out.write_branch(test, &original, written);
            Step::Tail(Task::Body(rest.body, rest.nesting))
        }
    }
}

#[inline(always)]
fn close<'b, R: Rewriter>(frame: Frame<'b>, rewriter: &R, out: &mut Writer) -> Next<'b>
    requires { CanResume (steps (record { rewriting = R-Rewriter.rewriting; table = R-Rewriter.table; scoping = R-Rewriter.scoping; exits = R-Rewriter.exits; reading = R-Rewriter.reading; typing = R-Rewriter.typing })) frame (rewriter.now, out.old) tt }
    ensures {
        GoesOn
          (steps (record { rewriting = R-Rewriter.rewriting; table = R-Rewriter.table; scoping = R-Rewriter.scoping; exits = R-Rewriter.exits; reading = R-Rewriter.reading; typing = R-Rewriter.typing }))
          frame
          (rewriter.now, out.old)
          tt
          (rewriter.now, out.new)
          result
    }
{
    match frame {
        Frame::Block(outer, rest) => {
            out.close_block(outer);
            Step::Tail(Task::Body(rest.body, rest.nesting))
        }
        Frame::Loop(outer, rest) => {
            out.close_loop(outer);
            Step::Tail(Task::Body(rest.body, rest.nesting))
        }
        Frame::Storage(outer, pointer, ty, rest) => {
            out.close_storage(outer, pointer, ty);
            Step::Tail(Task::Body(rest.body, rest.nesting))
        }
        Frame::Arm(outer, mut arms) => {
            out.close_arm(outer, &mut arms.written);
            next_arm(arms, rewriter, out)
        }
    }
}
