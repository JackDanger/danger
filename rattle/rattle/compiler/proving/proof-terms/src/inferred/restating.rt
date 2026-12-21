// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Restates what a closure's goals say, in terms of what its contract takes.

use crate::certificate::known::{Entry, Parts};
use crate::terms::expr::{Binder, Braces, Expr, Exprs, Node};
use crate::terms::rewrite::Rewrite;
use base::ItemId;

#[derive(Clone, Drop)]
pub(super) struct Restating<'a> {
    pub(super) exprs: &'a Exprs,
    /// Each argument and generic argument, with what the contract has for it.
    pub(super) renamed: Vec<(Expr<'a>, Expr<'a>)>,
    /// The variables that a goal has and a contract lacks.
    pub(super) unbound: Vec<Binder<'a>>,
    /// The libraries that come after the closures' statements.
    pub(super) later: Vec<ItemId>,
}

/// A record of what is known: its fields' types in a contract, and their values in a proof.
#[derive(Drop)]
pub(super) struct Restated<'a> {
    pub(super) types: Vec<(Binder<'a>, Expr<'a>)>,
    pub(super) values: Vec<(Binder<'a>, Expr<'a>)>,
    /// The parts that can't be restated, and the entries that have one.
    pub(super) left_out: Vec<Binder<'a>>,
    /// How goals cite those parts.
    pub(super) lost: Vec<Expr<'a>>,
}

impl<'a> Restated<'a> {
    pub(super) fn new() -> Self {
        Restated {
            types: Vec::new(),
            values: Vec::new(),
            left_out: Vec::new(),
            lost: Vec::new(),
        }
    }

    pub(super) fn push(&mut self, field: Binder<'a>, ty: Expr<'a>, value: Expr<'a>) {
        self.types.push((field, ty));
        self.values.push((field, value));
    }

    pub(super) fn ty(&self, x: &'a Exprs) -> Expr<'a> {
        x.record(Braces::Telescope, &self.types)
    }

    pub(super) fn value(&self, x: &'a Exprs) -> Expr<'a> {
        x.record(Braces::Value, &self.values)
    }
}

impl<'a> Restating<'a> {
    /// There is none if it mentions something that a contract can't.
    pub(super) fn term(&self, whole: Expr<'a>, left_out: &[Binder<'a>]) -> Option<Expr<'a>> {
        let mut rewrite = Rewrite::of(self.exprs, whole);
        while let Some(part) = rewrite.next() {
            match self.renamed.iter().find(|it| it.0 == part) {
                Some(pair) => rewrite.put(pair.1),
                None if self.can_have(part, left_out) => rewrite.enter(),
                None => return None,
            }
        }
        Some(rewrite.result())
    }

    fn can_have(&self, part: Expr<'a>, left_out: &[Binder<'a>]) -> bool {
        match self.exprs.node(part) {
            Node::Global(module, _) | Node::GlobalAt(module, _, _) => {
                !self.later.contains(&self.exprs.module(module).id())
            }
            Node::Bound(binder) => !self.unbound.contains(&binder),
            Node::Known(entry, field) => !left_out.contains(&field.unwrap_or(entry.binder)),
            Node::Snippet(..) | Node::Hole(_) => false,
            _ => true,
        }
    }

    /// Adds a field with those of the entry's parts that can be restated.
    pub(super) fn add_entry(&self, parts: &Parts<'a>, entry: Entry<'a>, record: &mut Restated<'a>) {
        let (x, mut kept) = (self.exprs, Restated::new());
        for part in parts.of(entry) {
            match self.term(part.ty, &record.left_out) {
                Some(ty) if part.binder.name == x.word("") => {
                    return record.push(entry.binder, ty, part.term);
                }
                Some(ty) => kept.push(part.binder, ty, part.term),
                None => {
                    record.lost.push(part.term);
                    record
                        .left_out
                        .extend_from_slice(&[part.binder, entry.binder]);
                }
            }
        }
        if !kept.types.is_empty() {
            record.push(entry.binder, kept.ty(x), kept.value(x));
        }
    }
}
