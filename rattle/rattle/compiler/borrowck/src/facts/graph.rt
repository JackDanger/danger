// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A body's control flow, and what each step does to which place.

ghost { from Rattle.borrowck.specs.Ids.Facts use HasStep, NamesNothing };
ghost { from RattleLemmas.Options use IfSome };

use crate::facts::Facts;
use crate::ids::{AccessId, JumpId, LabelId, LocalId, PlaceId, StepId, key};
use crate::range::IdRange;
use base::Id;
use body::Point;

#[derive(Clone, Copy)]
pub enum Action {
    /// Names the place and no more, as in `let _ = x` or an unpacking.
    Mention,
    ReadTag,
    Read,
    Borrow,
    BorrowMut,
    Pin,
    Move,
    /// Hands the value over where it lies, which a pinned value allows.
    MoveInPlace,
    Write,
    Drop,
    /// The first half of an assignment to a place that is never empty.
    DropOldValue,
    EndStorage,
}

#[derive(Clone, Copy)]
pub struct Access {
    pub action: Action,
    pub place: PlaceId,
    pub local: LocalId,
    pub step: StepId,
    /// The one before it with the same local.
    pub earlier: Option<AccessId>,
}

/// Control goes on to the next step, except after `Goto` and `Stop`.
#[derive(Clone, Copy)]
pub enum Control {
    Next,
    /// The step gives the whole local a new value.
    Define(LocalId),
    /// The locals in scope from `outermost` on end.
    Leave { outermost: LocalId },
    Label(LabelId),
    Fork(LabelId),
    Goto(LabelId),
    Stop,
}

#[derive(Clone, Copy)]
pub struct Step {
    pub point: Point,
    pub accesses: IdRange<key::Access>,
    pub control: Control,
}

impl Step {
    /// Until a step is built it does nothing, and stops. The one after the last stays so.
    #[inline]
    pub fn unbuilt(point: Point) -> Self
        ensures nothing { NamesNothing result }
        ensures point { result.point ≡ point }
    {
        Step {
            point,
            accesses: IdRange::empty(),
            control: Control::Stop,
        }
    }
}

#[derive(Clone, Copy)]
pub struct Label {
    pub step: StepId,
    /// The last local that is in scope there.
    pub innermost: Option<LocalId>,
    /// The first local that a jump there can end.
    pub first_inner: LocalId,
    pub last_jump: Option<JumpId>,
}

#[derive(Clone, Copy)]
pub struct Jump {
    pub from: StepId,
    /// The one before it to the same label.
    pub earlier: Option<JumpId>,
}

impl Facts {
    #[inline]
    pub fn steps(&self) -> IdRange<key::Step>
        ensures start { result.start ≡ 0 }
        ensures end { result.end ≡ self.now.steps }
    {
        IdRange::new(Id::new(0), self.next_step())
    }

    /// The step that is written after this one.
    #[inline]
    pub fn after(&self, step: StepId) -> Option<StepId>
        requires { HasStep self.now step }
        ensures { IfSome result (HasStep self.now) }
    {
        let index = step.index();
        if index < self.next_step().index() {
            Some(Id::new(index + 1))
        } else {
            None
        }
    }

    /// The step before this one, if control goes on from there.
    #[inline]
    pub fn falls_from(&self, step: StepId) -> Option<StepId>
        requires { HasStep self.now step }
        ensures { IfSome result (HasStep self.now) }
    {
        let index = step.index();
        if index == 0 {
            return None;
        }

        let before = Id::new(index - 1);
        match self.step(before).control {
            Control::Goto(_) | Control::Stop => None,
            _ => Some(before),
        }
    }

    #[inline]
    pub fn push_jumps_to(&self, step: StepId, out: &mut Vec<StepId>)
        requires { HasStep self.now step }
    {
        if let Control::Label(label) = self.step(step).control {
            let mut next = self.label(label).last_jump;
            while let Some(id) = next {
                let jump = self.jump(id);
                out.push(jump.from);
                next = jump.earlier;
            }
        }
    }

    pub fn push_predecessors(&self, step: StepId, out: &mut Vec<StepId>)
        requires { HasStep self.now step }
    {
        self.push_jumps_to(step, out);
        if let Some(before) = self.falls_from(step) {
            out.push(before);
        }
    }

    pub fn push_successors(&self, step: StepId, out: &mut Vec<StepId>)
        requires { HasStep self.now step }
    {
        let control = self.step(step).control;
        if let Control::Fork(label) | Control::Goto(label) = control {
            out.push(self.label(label).step);
        }
        if !matches!(control, Control::Goto(_) | Control::Stop) {
            out.push(self.following(step));
        }
    }
}
