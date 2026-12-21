// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Follows scopes, branches, loops and awaits. A statement with a body inside it leaves a frame,
//! which says what to do when that body ends.

ghost { use Rattle.body.specs.Ranges as body };
ghost { from Rattle.body.specs.Ranges use AwaitIn, CanWalk, IsInside };
ghost { from Rattle.borrowck.specs.Ids.Body use CanChoose, body_of };
ghost { from Rattle.borrowck.specs.Ids.Facts use Counts, HasLabel, IsControl };
ghost { from Rattle.borrowck.specs.Ids.Flow use Enters, HasBegun, IsOpen, IsWithin, Waits, around };
ghost { from Rattle.borrowck.specs.Ids.Rows use IsBelow };
ghost { from Rattle.borrowck.specs.Ids.Walk use Advances, GoesOn, IsWalk, IsWalkOf };
ghost { from Rattle.borrowck.specs.Internal.Known.Typed use IsPlainWitness };

use crate::context::Context;
use crate::facts::graph::{Action, Control};
use crate::ids::{LabelId, LocalId, StepId};
use crate::walk::Walk;
use base::Id;
use body::{Arms, Await, Body, Point, Variable, Variables};
use std::collections::HashSet;

/// A statement that has begun.
#[derive(Clone, Copy)]
pub struct Frame {
    point: Point,
    before: StepId,
    waiting: Waiting,
}

/// What a statement does when the body inside it ends.
#[derive(Clone, Copy)]
pub enum Waiting {
    Scope {
        variables: Variables,
        outer: Option<LocalId>,
        first_inner: LocalId,
    },
    OnTrue {
        on_false: Body,
        skipped: LabelId,
        end: LabelId,
    },
    Arm {
        arms: Arms,
        index: u32,
        otherwise: Body,
        skipped: LabelId,
        end: LabelId,
    },
    /// What runs if every arm is skipped.
    Otherwise { end: LabelId },
    Block { end: LabelId },
    Loop { head: LabelId },
    OnCancel { resumed: LabelId },
}

impl Walk {
    pub(super) fn body(&mut self, context: &Context<'_>, body: Body)
        requires ready { IsWalkOf context.now self.old }
        requires begun { 0 < self.old.facts.steps }
        requires body { CanWalk (body_of context.now) self.old.facts.targets body }
        ensures { GoesOn self.old self.new }
    {
        let mut bodies = std::mem::replace(&mut self.spare, body::Walk::new());
        bodies.start(body);
        loop {
            if self.is_reachable
                && let Some((point, statement)) = context.function.advance(&mut bodies)
            {
                self.point = point;
                let before = self.facts.next_step();
                let inner = self.statement(context, statement);
                self.go_on(context, &mut bodies, point, before, inner);
            } else if let Some(frame) = bodies.leave() {
                let inner = self.resume(context, frame.point, frame.waiting);
                self.go_on(context, &mut bodies, frame.point, frame.before, inner);
            } else {
                break;
            }
        }
        self.spare = bodies;
    }

    /// Enters the next body inside a statement, or ends the statement.
    #[inline(always)]
    fn go_on(
        &mut self,
        context: &Context<'_>,
        bodies: &mut body::Walk<Frame>,
        point: Point,
        before: StepId,
        inner: Option<(Body, Waiting)>,
    )
        requires ready { IsWalkOf context.now self.old }
        requires begun { HasBegun self.old.facts point before }
        ensures goes_on { GoesOn self.old self.new }
        ensures bodies {
            (outermost : Counts)
            → IsWithin context.now outermost bodies.old self.old.facts inner
            → IsOpen context.now outermost bodies.new self.new.facts
        }
    {
        if let Some((body, waiting)) = inner {
            let frame = Frame {
                point,
                before,
                waiting,
            };
            bodies.enter(body, frame);
        } else if self.relations.tables.is_traced() {
            self.trace(context, point, before);
        }
    }

    /// Gives the statement's next body, if it has another.
    #[inline(always)]
    fn resume(
        &mut self,
        context: &Context<'_>,
        point: Point,
        waiting: Waiting,
    ) -> Option<(Body, Waiting)>
        requires ready { IsWalkOf context.now self.old }
        requires point { point.field-0 < self.old.facts.points }
        requires waits { Waits context.now self.old.facts waiting }
        ensures advances { Advances self.old self.new }
        ensures enters {
            Enters context.now (around waiting self.old.facts.targets) self.new.facts result
        }
    {
        match waiting {
            Waiting::Scope {
                variables,
                outer,
                first_inner,
            } => self.close_scope(context, variables, outer, first_inner),
            Waiting::OnTrue {
                on_false,
                skipped,
                end,
            } => {
                self.close_arm(skipped, end);
                return Some((on_false, Waiting::Otherwise { end }));
            }
            Waiting::Arm {
                arms,
                index,
                otherwise,
                skipped,
                end,
            } => {
                self.close_arm(skipped, end);
                return Some(self.arm(context, arms, index + 1, otherwise, end));
            }
            Waiting::Otherwise { end } => self.land(end),
            Waiting::Block { end } => self.close_block(end),
            Waiting::Loop { head } => self.close_loop(head),
            Waiting::OnCancel { resumed } => self.close_cancel(point, resumed),
        }
        None
    }

    // Scopes

    #[inline(always)]
    pub(super) fn open_scope(&mut self, context: &Context<'_>, variables: Variables) -> Waiting
        requires ready { IsWalkOf context.now self.old }
        requires variables { IsInside (body_of context.now).tables.variables variables.field-0 }
        ensures goes_on { GoesOn self.old self.new }
        ensures waits { Waits context.now self.new.facts result }
        ensures targets { around result self.new.facts.targets ≡ self.old.facts.targets }
    {
        let (outer, first_inner) = (self.facts.innermost(), self.facts.next_local());
        for variable in context.function.variables(variables) {
            self.declare(context, *variable);
        }
        Waiting::Scope {
            variables,
            outer,
            first_inner,
        }
    }

    fn close_scope(
        &mut self,
        context: &Context<'_>,
        variables: Variables,
        outer: Option<LocalId>,
        first_inner: LocalId,
    )
        requires ready { IsWalkOf context.now self.old }
        requires variables { IsInside (body_of context.now).tables.variables variables.field-0 }
        requires outer { IsBelow outer self.old.facts.locals }
        ensures { GoesOn self.old self.new }
    {
        self.leave(outer, first_inner);
        self.facts.set_innermost(outer);
        for variable in context.function.variables(variables) {
            self.end_scope(*variable);
        }
    }

    // Branches

    /// Control either runs the arm at `index` and goes to `end`, or skips it.
    pub(super) fn arm(
        &mut self,
        context: &Context<'_>,
        arms: Arms,
        index: u32,
        otherwise: Body,
        end: LabelId,
    ) -> (Body, Waiting)
        requires ready { IsWalk self.old }
        requires arms { CanChoose (body_of context.now) self.old.facts.targets arms otherwise }
        requires end { HasLabel self.old.facts end }
        ensures goes_on { GoesOn self.old self.new }
        ensures enters { Enters context.now self.old.facts.targets self.new.facts (Some result) }
    {
        let listed = context.function.arms(arms);
        if index as usize >= listed.len() {
            return (otherwise, Waiting::Otherwise { end });
        }
        let waiting = Waiting::Arm {
            arms,
            index,
            otherwise,
            skipped: self.fork(),
            end,
        };
        (listed[index as usize].body(), waiting)
    }

    fn close_arm(&mut self, skipped: LabelId, end: LabelId)
        requires ready { IsWalk self.old }
        requires labels { HasLabel self.old.facts skipped × HasLabel self.old.facts end }
        ensures { GoesOn self.old self.new }
    {
        self.jump(Control::Goto(end));
        self.land(skipped);
    }

    /// Control either goes on, or goes to a new label.
    #[inline]
    pub(super) fn fork(&mut self) -> LabelId
        requires { IsWalk self.old }
        ensures goes_on { GoesOn self.old self.new }
        ensures valid { HasLabel self.new.facts result }
    {
        let label = self.facts.new_label();
        self.step(Control::Fork(label));
        label
    }

    // Blocks and loops

    pub(super) fn open_block(&mut self) -> LabelId
        requires { IsWalk self.old }
        ensures advances { Advances self.old self.new }
        ensures targets { self.new.facts.targets ≡ self.old.facts.targets + 1 }
        ensures valid { HasLabel self.new.facts result }
    {
        let end = self.facts.new_label();
        self.facts.push_target(end);
        end
    }

    fn close_block(&mut self, end: LabelId)
        requires ready { IsWalk self.old }
        requires end { HasLabel self.old.facts end }
        ensures advances { Advances self.old self.new }
        ensures targets { self.new.facts.targets ≡ self.old.facts.targets - 1 }
    {
        self.facts.pop_target();
        self.land(end);
    }

    pub(super) fn open_loop(&mut self) -> LabelId
        requires { IsWalk self.old }
        ensures advances { Advances self.old self.new }
        ensures targets { self.new.facts.targets ≡ self.old.facts.targets + 1 }
        ensures valid { HasLabel self.new.facts result }
    {
        let head = self.facts.new_label();
        self.step(Control::Label(head));
        self.facts.push_target(head);
        head
    }

    fn close_loop(&mut self, head: LabelId)
        requires ready { IsWalk self.old }
        requires head { HasLabel self.old.facts head }
        ensures advances { Advances self.old self.new }
        ensures targets { self.new.facts.targets ≡ self.old.facts.targets - 1 }
    {
        self.facts.pop_target();
        self.jump(Control::Goto(head));
    }

    // Coroutines. A linear one can't be canceled, and has no bodies for that.

    /// Walks what runs if the function is canceled before it starts.
    pub(super) fn may_cancel(&mut self, context: &Context<'_>, on_cancel: Body)
        requires ready { IsWalkOf context.now self.old }
        requires begun { 0 < self.old.facts.steps }
        requires body { CanWalk (body_of context.now) self.old.facts.targets on_cancel }
        ensures { GoesOn self.old self.new }
    {
        if !on_cancel.is_empty() {
            let (point, resumed) = (self.point, self.fork());
            self.body(context, on_cancel);
            self.close_cancel(point, resumed);
        }
    }

    pub(super) fn suspend(
        &mut self,
        context: &Context<'_>,
        it: Await,
        on_cancel: Body,
    ) -> Option<(Body, Waiting)>
        requires ready { IsWalkOf context.now self.old }
        requires it { AwaitIn (body_of context.now) it }
        requires witness { IsPlainWitness context.now it.witness }
        requires body { CanWalk (body_of context.now) self.old.facts.targets on_cancel }
        ensures goes_on { GoesOn self.old self.new }
        ensures enters { Enters context.now self.old.facts.targets self.new.facts result }
    {
        self.forget_all_but(context, context.function.variables(it.kept));

        // A canceled future has been polled too, even if nothing can follow the `await`.
        self.poll(context, it);
        if on_cancel.is_empty() {
            return None;
        }
        let resumed = self.fork();
        Some((on_cancel, Waiting::OnCancel { resumed }))
    }

    fn forget_all_but(&mut self, context: &Context<'_>, kept: &[Variable])
        requires { IsWalkOf context.now self.old }
        ensures { GoesOn self.old self.new }
    {
        let kept: HashSet<Variable> = kept.iter().copied().collect();
        let mut next = self.facts.innermost();
        while let Some(id) = next {
            let local = self.facts.local(id);
            let variable = context
                .function
                .places()
                .root(self.facts.place(local.root).source);
            if !kept.contains(&variable) {
                self.facts.add_access(Action::EndStorage, local.root);
            }
            next = local.outer;
        }
        self.step(Control::Next);
    }

    fn close_cancel(&mut self, point: Point, resumed: LabelId)
        requires ready { IsWalk self.old }
        requires point { point.field-0 < self.old.facts.points }
        requires resumed { HasLabel self.old.facts resumed }
        ensures { GoesOn self.old self.new }
    {
        self.stop();
        self.point = point;
        self.land(resumed);
    }

    // Jumps

    pub(super) fn exit(&mut self, depth: u32)
        requires ready { IsWalk self.old }
        requires depth { depth < self.old.facts.targets }
        ensures { GoesOn self.old self.new }
    {
        let target = self.facts.target(depth);
        let label = self.facts.label(target);
        self.leave(label.innermost, label.first_inner);
        self.jump(Control::Goto(target));
    }

    pub(super) fn stop(&mut self)
        requires { IsWalk self.old }
        ensures { GoesOn self.old self.new }
    {
        self.leave(None, Id::new(0));
        self.jump(Control::Stop);
    }

    /// Ends, on this path, the locals from `outermost` on. Plain temporaries may lie between `outer` and it.
    #[inline(always)]
    fn leave(&mut self, outer: Option<LocalId>, outermost: LocalId)
        requires { IsWalk self.old }
        ensures { GoesOn self.old self.new }
    {
        if self.facts.innermost().is_some()
            && self.is_reachable
            && self.facts.innermost() != outer
        {
            self.step(Control::Leave { outermost });
        }
    }

    pub(super) fn jump(&mut self, control: Control)
        requires ready { IsWalk self.old }
        requires control { IsControl self.old.facts control }
        ensures { GoesOn self.old self.new }
    {
        if self.is_reachable {
            self.step(control);
            self.is_reachable = false;
        }
    }

    fn land(&mut self, label: LabelId)
        requires ready { IsWalk self.old }
        requires label { HasLabel self.old.facts label }
        ensures { GoesOn self.old self.new }
    {
        if self.facts.label(label).last_jump.is_some() {
            // The path that falls through gets a step of its own, at which a loan can end.
            self.jump(Control::Next);
            self.step(Control::Label(label));
            self.is_reachable = true;
        }
    }
}
