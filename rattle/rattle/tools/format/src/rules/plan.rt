// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is left to lay out. Rules that would call each other in a cycle plan a step instead, so the
//! stack doesn't grow with the tree's depth.

use super::blocks::LetElse;
use super::chains::Chain;
use super::lists::Hanging;
use super::{BlankLine, Sequence};
use crate::document::{Gap, Mark, Piece, TOO_WIDE};
use crate::tree::Node;
use syntax::{Form, TokenKind};

/// A call to make later, with its arguments.
#[derive(Clone, Copy)]
pub(super) enum Step<'a> {
    Push(Piece<'a>),
    PushIfBroken(Mark, Piece<'a>),
    CloseWithin(Mark, usize),
    SetLastGroup(Mark),
    Comments(&'a Node<'a>, BlankLine),

    Node(&'a Node<'a>),
    Part(Form, &'a Node<'a>),
    LaterParts(Form, &'a [Node<'a>]),
    NextPart(Sequence<'a>),
    Value(&'a Node<'a>),
    MovablePair(Piece<'a>, &'a Node<'a>, &'a Node<'a>),

    Body(&'a Node<'a>),
    Statement(&'a Node<'a>, bool),
    ElseIf(&'a Node<'a>),
    Condition(Form, &'a Node<'a>),
    LetValue(LetElse<'a>),
    BreakBeforeElse(Option<Mark>),

    Operands(&'a Node<'a>, Option<TokenKind>),
    AfterReceiver(Chain<'a>, &'a [Node<'a>]),
    AfterLink(Chain<'a>, &'a Node<'a>, Mark),

    GroupedElements(Form, &'a [Node<'a>], &'a Node<'a>),
    CloseList(Mark, usize, usize),
    HangingElements(&'a [Node<'a>]),
    CloseHanging(Hanging<'a>),
}

#[derive(Drop)]
pub(super) struct Plan<'a> {
    /// The older steps, with the next one last, and then those that the current step has added.
    steps: Vec<Step<'a>>,
    older: usize,
    ghost fits: { older ≤ length steps },
}

impl<'a> Plan<'a> {
    pub(super) fn for_file(items: &'a [Node<'a>]) -> Self {
        let mut plan = Plan {
            steps: Vec::new(),
            older: 0,
        };
        plan.entries(items, Piece::Gap(Gap::Line));
        plan
    }

    pub(super) fn add(&mut self, step: Step<'a>) {
        self.steps.push(step);
    }

    /// What the last step planned comes before older steps.
    pub(super) fn next(&mut self) -> Option<Step<'a>> {
        self.steps[self.older..].reverse();
        let step = self.steps.pop();
        self.older = self.steps.len();
        step
    }

    pub(super) fn push(&mut self, piece: Piece<'a>) {
        self.add(Step::Push(piece));
    }

    pub(super) fn space(&mut self) {
        self.push(Piece::Gap(Gap::Space));
    }

    pub(super) fn new_line(&mut self) {
        self.push(Piece::Gap(Gap::Line));
    }

    pub(super) fn close(&mut self, group: Mark) {
        self.add(Step::CloseWithin(group, TOO_WIDE));
    }

    pub(super) fn comments(&mut self, node: &'a Node<'a>, blank_line: BlankLine) {
        self.add(Step::Comments(node, blank_line));
    }

    pub(super) fn node(&mut self, node: &'a Node<'a>) {
        self.add(Step::Node(node));
    }

    pub(super) fn spaced(&mut self, node: &'a Node<'a>) {
        self.space();
        self.node(node);
    }

    pub(super) fn indented(&mut self, gap: Piece<'a>, node: &'a Node<'a>) {
        self.push(Piece::Indent);
        self.push(gap);
        self.node(node);
        self.push(Piece::Dedent);
    }

    pub(super) fn indented_if_broken(&mut self, mark: Mark, node: &'a Node<'a>) {
        self.add(Step::PushIfBroken(mark, Piece::Indent));
        self.node(node);
        self.add(Step::PushIfBroken(mark, Piece::Dedent));
    }

    /// The rule for whatever has none of its own.
    pub(super) fn sequence(&mut self, form: Form, parts: &'a [Node<'a>]) {
        if let [first, ..] = parts {
            self.add(Step::Part(form, first));
            self.add(Step::LaterParts(form, parts));
        }
    }
}
