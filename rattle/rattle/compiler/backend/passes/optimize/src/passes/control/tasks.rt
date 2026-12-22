// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the pass does next, and what waits for that to end.

use super::arms::Arms;
use super::cursor::Cursor;
use super::points::{Around, PointId};
use super::shapes::{Measured, Shape};
use crate::walk::Branch;
use mir::{Body, BodyBuf, Local, Statement, Ty};

/// A statement that holds bodies.
#[derive(Drop)]
pub struct Compound<'b> {
    /// The statement is the first of this body, which is cheaper to move than the statement.
    pub from: Body<'b>,
    pub shapes: Measured<'b>,
    pub around: Around,
}

/// The points of the arms that are to follow a statement.
#[derive(Clone, Copy)]
pub struct Outlined {
    pub first_arm: PointId,
    pub count: u32,
}

/// Each is a call of the method of that name.
#[derive(Drop)]
pub enum Task<'b> {
    Body(Cursor<'b>, Around, PointId),
    GoTo(PointId, u32, PointId),
    Run(PointId, u32, PointId),
    Compound(Compound<'b>, PointId),
    KeepBlock(Cursor<'b>, Around),
    Storage(Local, Ty, Cursor<'b>, Around),
    InBlock(Compound<'b>, PointId),
    Outline(Compound<'b>, Outlined, PointId),
    WithArms(Compound<'b>, Outlined, PointId),
}

/// The tasks that can follow another.
#[derive(Drop)]
pub enum Later<'b> {
    Body(Cursor<'b>, Around, PointId),
    GoTo(PointId, u32, PointId),
    Run(PointId, u32, PointId),
}

/// Each `BodyBuf` is the body around the one that is being written.
#[derive(Drop)]
pub enum Frame<'b> {
    /// Runs next if the output so far can run off its end.
    Then(Later<'b>),
    Block(PointId, BodyBuf),
    Loop(PointId, BodyBuf),
    Storage(Local, Ty, BodyBuf),
    Arm(Box<Split<'b>>, BodyBuf),
}

/// A branch that is partly written.
#[derive(Drop)]
pub struct Split<'b> {
    pub statement: Statement<'b>,
    pub left: Branch<'b>,
    /// The shapes of the arms that are left.
    pub shapes: &'b [Shape],
    pub around: Around,
    /// If it is set, the arms are points from this one on, and the branch only goes to them.
    pub first_arm: Option<PointId>,
    pub fall: PointId,
    pub arms: Arms,
}
