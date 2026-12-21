// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is left to rewrite, and what is kept while a nested body is rewritten.

use super::{Branch, Nesting};
use mir::{Body, BodyBuf, Local, Operand, Statement, Ty};

#[derive(Drop)]
pub enum Task<'b> {
    Body(Body<'b>, Nesting),
    /// A statement that holds bodies.
    Inside(&'b Statement<'b>, Nesting),
}

/// What follows a statement in its body.
#[derive(Drop)]
pub struct Rest<'b> {
    pub body: Body<'b>,
    pub nesting: Nesting,
}

/// Each `BodyBuf` is the body around the one that is being written.
#[derive(Drop)]
pub enum Frame<'b> {
    Block(BodyBuf, Rest<'b>),
    Loop(BodyBuf, Rest<'b>),
    Storage(BodyBuf, Local, Ty, Rest<'b>),
    Arm(BodyBuf, Box<Arms<'b>>),
}

/// A branch that is partly rewritten.
#[derive(Drop)]
pub struct Arms<'b> {
    pub test: Operand,
    pub original: Branch<'b>,
    pub left: Branch<'b>,
    pub written: Vec<BodyBuf>,
    pub nesting: Nesting,
    pub rest: Rest<'b>,
}
