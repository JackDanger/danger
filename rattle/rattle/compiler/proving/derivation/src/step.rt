// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derivation's steps.

use crate::join::Join;
use crate::lifetime::Atoms;
use crate::path::{Paths, Projection};
use body::{Place, Point, Variable};
use borrowck::LocalLifetime;

#[derive(Drop)]
pub enum Rule {
    // One for each statement. A last list of lifetimes is for the variable that it sets.
    Read(Vec<Atoms>),
    Take(Vec<Atoms>),
    Write(Vec<Atoms>),
    /// It `is_like_move` if it reborrows all of a `&mut` variable that is never used again, and has
    /// no other state.
    Borrow {
        local: Option<LocalLifetime>,
        lifetimes: Vec<Atoms>,
        is_like_move: bool,
    },
    /// An operator, cast, constructor or coercion. It has a name only if it has a goal.
    Compute(Vec<Atoms>),
    /// With the callee's lifetime arguments.
    Call(Vec<Atoms>, Vec<Atoms>),
    /// With the positions of the variable's lifetimes that it uses.
    Drop(Vec<usize>),
    SkipDrop,
    Unpack,
    Replace,
    Prove,

    // Control flow. Each arm or body follows, and ends with `Close`. The first three have the join at
    // their end, if control gets there.
    Branch(Option<Box<Join>>),
    Switch(Option<Box<Join>>),
    Block(Option<Box<Join>>),
    /// With its head, and the lifetimes that begin inside it.
    Loop(Box<Join>, Vec<LocalLifetime>),
    /// With what it has while it waits.
    Await(Box<Join>, Vec<Atoms>),
    /// Begins what runs if a coroutine is dropped: at its start, and after each `Await`. A linear
    /// coroutine has none.
    Cancel,
    /// Begins a switch's arm, counting from 0.
    Arm(usize),
    Close,
    Exit,
    Return,
    Unreachable,

    // Ghost steps, which go between statements.
    BeginLifetime(LocalLifetime),
    EndLifetime(LocalLifetime),
    /// A value with a lifetime always gets one. Any other may just go out of scope.
    Discard(Variable),
    /// Takes the last values of the references in a part, before it is overwritten or a join loses it.
    /// It leaves whatever a flag may still drop.
    DiscardPart(Place),
    /// A local isn't discarded at the end of its scope, since a field is lent from under its invariant.
    KeepPastScope(Variable),
    /// Takes the last values of a variable's references with this lifetime, which is about to end. The
    /// variable can still be dropped.
    Release(Variable, LocalLifetime),
    /// From here until it is dropped, the whole variable can only be lent by `&pin mut` or `&`.
    Pin(Variable),
    /// That this part of the place is there.
    ShowExists(Place, Projection),
    RestoreInvariant(Place),
    Shorten(Variable, Vec<Atoms>),
    GiveToCaller(LocalLifetime),

    /// The author proves this statement, and all that it contains. The join is at its end.
    ByHand(Cause, Option<Box<Join>>),
}

/// A statement that has no rule.
#[derive(Clone, Copy, Debug)]
pub struct Cause {
    pub(crate) reason: Reason,
    pub(crate) point: Point,
    pub(crate) obstacle: Option<Obstacle>,
}

/// Why a statement can't be proved by hand on its own.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Obstacle {
    Returns,
    Awaits,
    Exits,
    BusyVariable,
    UnusualStart,
}

impl Cause {
    pub(crate) fn new(reason: Reason, point: Point) -> Self
        ensures { result.point ≡ point }
    {
        Cause {
            reason,
            point,
            obstacle: None,
        }
    }

    /// Why the statement can't be proved by hand on its own.
    pub fn obstacle(self) -> Option<&'static str> {
        Some(match self.obstacle? {
            Obstacle::Returns => "it returns",
            Obstacle::Awaits => "it awaits",
            Obstacle::Exits => "it leaves an outer block or loop",
            Obstacle::BusyVariable =>
                "at its start or end, a variable that it uses is lent, pinned or partly moved, or may break an invariant",
            Obstacle::UnusualStart => "it is empty, or begins with a jump or by making a `dyn`",
        })
    }

    pub fn reason(self) -> Reason {
        self.reason
    }

    pub fn point(self) -> Point
        ensures { result ≡ self.point }
    {
        self.point
    }
}

/// Why a statement is proved by hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    Requested,
    RawPointer,
    CustomOwnership,
    StillLent,
    FixedLifetime,
    Pinned,
    MayBeMissing,
    IllFormed,
}

impl Reason {
    pub fn message(self) -> &'static str {
        match self {
            Reason::Requested => "`Invariants.antt` asks for a proof by hand of this block",
            Reason::RawPointer => "this makes or follows a raw pointer",
            Reason::CustomOwnership => "this enters a type that defines its own ownership",
            Reason::StillLent => "something behind one of this value's references is still lent",
            Reason::FixedLifetime => "a lifetime has to change here, in a type where it can't",
            Reason::Pinned =>
                "a variable is pinned while it is lent or partly moved, or is used by other than `&pin mut` afterwards",
            Reason::MayBeMissing =>
                "a value that this needs may have been moved, or its lifetime may have ended",
            Reason::IllFormed =>
                "the body or its lifetimes are ill formed, which is a bug in the compiler",
        }
    }
}

#[derive(Drop)]
pub struct Step {
    pub(crate) rule: Rule,
    pub(crate) point: Point,
    pub(crate) name: Option<String>,
    /// Whether it may say anything that earlier steps haven't.
    pub(crate) has_facts: bool,
}

impl Step {
    ghost { from Rattle.derivation.specs.Handles.Steps use HasRule, HasStep };

    #[inline]
    pub(crate) fn new(
        _point_count: u32,
        _paths: &Paths,
        rule: Rule,
        point: Point,
        has_facts: bool,
    ) -> Self
        requires rule { HasRule _point_count _paths.now rule }
        requires point { point.field-0 < _point_count }
        ensures { HasStep _point_count _paths.now result }
    {
        Step {
            rule,
            point,
            name: None,
            has_facts,
        }
    }

    pub fn rule(&self) -> &Rule
        ensures { result.now ≡ self.now.rule }
    {
        &self.rule
    }

    /// The statement that it proves or closes. A ghost step has the one that it is needed for.
    pub fn point(&self) -> Point
        ensures { result ≡ self.now.point }
    {
        self.point
    }

    /// It labels the step's goals and facts. No two steps have the same one.
    pub fn name(&self) -> Option<&str> {
        Some(self.name.as_ref()?.as_str())
    }
}
