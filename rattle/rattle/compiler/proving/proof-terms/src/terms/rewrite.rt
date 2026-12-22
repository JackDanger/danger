// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies a term with some of its parts replaced.

use crate::terms::expr::{Expr, Exprs, Field, Node};
use stack::Stack;

/// A node that waits for a new part.
#[derive(Clone, Copy)]
enum Waiting<'a> {
    /// With its last part, which comes next.
    First(Node<'a>, Expr<'a>),
    Last(Node<'a>),
}

/// Its user answers each `next` with `put`, `enter` or `enter_last`.
#[derive(Drop)]
pub(crate) struct Rewrite<'a> {
    exprs: &'a Exprs,
    /// The part to answer for, and at the end the result.
    current: Expr<'a>,
    is_done: bool,
    waiting: Stack<Waiting<'a>>,
}

impl<'a> Rewrite<'a> {
    pub(crate) fn of(exprs: &'a Exprs, whole: Expr<'a>) -> Self {
        Rewrite {
            exprs,
            current: whole,
            is_done: false,
            waiting: Stack::new(),
        }
    }

    pub(crate) fn next(&self) -> Option<Expr<'a>> {
        if self.is_done {
            None
        } else {
            Some(self.current)
        }
    }

    pub(crate) fn result(self) -> Expr<'a> {
        self.current
    }

    /// Replaces the current part.
    pub(crate) fn put(&mut self, new: Expr<'a>) {
        self.current = new;
        while let Some(waiting) = self.waiting.pop() {
            match waiting {
                Waiting::First(node, last) => {
                    self.waiting
                        .push(Waiting::Last(node.with_first(self.current)));
                    self.current = last;
                    return;
                }
                Waiting::Last(node) => self.current = self.exprs.add(node.with_last(self.current)),
            }
        }
        self.is_done = true;
    }

    /// Goes through the current part's own parts.
    pub(crate) fn enter(&mut self) {
        let node = self.exprs.node(self.current);
        if let (Some(first), Some(last)) = node.parts() {
            self.waiting.push(Waiting::First(node, last));
            self.current = first;
        } else {
            self.enter_last();
        }
    }

    /// The same, but only the last of them.
    pub(crate) fn enter_last(&mut self) {
        let node = self.exprs.node(self.current);
        if let (_, Some(last)) = node.parts() {
            self.waiting.push(Waiting::Last(node));
            self.current = last;
        } else {
            self.put(self.current);
        }
    }
}

impl<'a> Node<'a> {
    /// Its first and last parts. An only part is the last.
    pub(crate) fn parts(self) -> (Option<Expr<'a>>, Option<Expr<'a>>) {
        match self {
            Node::Apply(first, last)
            | Node::Pair(first, last)
            | Node::Pi(_, first, last)
            | Node::InstancePi(_, first, last)
            | Node::Let(_, first, last)
            | Node::LetInstance(first, last)
            | Node::Given(_, first, last) => (Some(first), Some(last)),
            Node::Record(_, Some(field)) => (Some(field.value), Some(field.rest)),
            Node::Lambda(_, only)
            | Node::Project(only, _)
            | Node::Opened(only)
            | Node::Cases(_, only)
            | Node::LemmaProof(_, only) => (None, Some(only)),
            _ => (None, None),
        }
    }

    fn with_first(self, new: Expr<'a>) -> Node<'a> {
        match self {
            Node::Apply(_, last) => Node::Apply(new, last),
            Node::Pair(_, last) => Node::Pair(new, last),
            Node::Pi(binder, _, last) => Node::Pi(binder, new, last),
            Node::InstancePi(binder, _, last) => Node::InstancePi(binder, new, last),
            Node::Let(binder, _, last) => Node::Let(binder, new, last),
            Node::LetInstance(_, last) => Node::LetInstance(new, last),
            Node::Given(binder, _, last) => Node::Given(binder, new, last),
            Node::Record(braces, Some(field)) => Node::Record(
                braces,
                Some(Field {
                    value: new,
                    ..field
                }),
            ),
            other => other,
        }
    }

    fn with_last(self, new: Expr<'a>) -> Node<'a> {
        match self {
            Node::Apply(first, _) => Node::Apply(first, new),
            Node::Pair(first, _) => Node::Pair(first, new),
            Node::Pi(binder, first, _) => Node::Pi(binder, first, new),
            Node::InstancePi(binder, first, _) => Node::InstancePi(binder, first, new),
            Node::Let(binder, first, _) => Node::Let(binder, first, new),
            Node::LetInstance(first, _) => Node::LetInstance(first, new),
            Node::Given(binder, first, _) => Node::Given(binder, first, new),
            Node::Record(braces, Some(field)) => Node::Record(
                braces,
                Some(Field { rest: new, ..field }),
            ),
            Node::Lambda(binder, _) => Node::Lambda(binder, new),
            Node::Project(_, name) => Node::Project(new, name),
            Node::Opened(_) => Node::Opened(new),
            Node::Cases(module, _) => Node::Cases(module, new),
            Node::LemmaProof(first_new, _) => Node::LemmaProof(first_new, new),
            other => other,
        }
    }
}
