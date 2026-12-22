// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The statics that one points to. Exponentially many paths may lead to a target, so each is read once. If it
//! is reached again and has targets of its own, its reader and its law get a `let`.

use super::Reading;
use crate::builder::Builder;
use crate::terms::expr::{Binder, Expr, Exprs, Node};
use base::ItemId;
use goals::Declared;
use mir::Constant;
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
pub(super) struct Target<'a> {
    pub(super) declared: &'a Declared,
    /// The name of the type that it is read as, which for a slice is the element's.
    pub(super) ty: Expr<'a>,
}

#[derive(Clone, Copy)]
enum Earlier<'a> {
    WrittenOut(Reading<'a>),
    Named(Reading<'a>),
}

#[derive(Drop)]
pub(super) struct Targets<'a> {
    read: BTreeMap<(ItemId, u32), Earlier<'a>>,
    /// The `let`s, each of which may cite those before it.
    readers: Vec<(Binder<'a>, Expr<'a>)>,
    laws: Vec<(Binder<'a>, Expr<'a>)>,
}

impl Target<'_> {
    fn key(self) -> (ItemId, u32) {
        (self.declared.id(), self.ty.number())
    }
}

impl<'a> Targets<'a> {
    pub(super) fn new() -> Self {
        Targets {
            read: BTreeMap::new(),
            readers: Vec::new(),
            laws: Vec::new(),
        }
    }

    pub(super) fn add(&mut self, target: Target<'a>, reading: Reading<'a>) {
        self.read.insert(target.key(), Earlier::WrittenOut(reading));
    }

    pub(super) fn with_lets(&self, x: &'a Exprs, mut whole: Reading<'a>) -> Reading<'a> {
        for &(name, law) in self.laws.iter().rev() {
            whole.law = x.add(Node::Let(name, law, whole.law));
        }
        for &(name, reader) in self.readers.iter().rev() {
            whole.reader = x.add(Node::Let(name, reader, whole.reader));
            whole.law = x.add(Node::Let(name, reader, whole.law));
        }
        whole
    }
}

impl<'a> Builder<'a> {
    /// `values` are those that the target holds.
    pub(super) fn earlier_reading(
        &self,
        targets: &mut Targets<'a>,
        target: Target<'a>,
        values: &[Constant<'a>],
    ) -> Option<Reading<'a>> {
        let written = match *targets.read.get(&target.key())? {
            Earlier::WrittenOut(it) if have_targets(values) => it,
            Earlier::WrittenOut(it) | Earlier::Named(it) => return Some(it),
        };

        let x = self.exprs;
        let (reader, law) = (x.fresh("reader"), x.fresh("reads"));
        let named = Reading {
            reader: x.bound(reader),
            law: x.bound(law),
        };
        let mir = self.import(&target.declared.mir(), &[]);
        let claim = x.call("ReadsIn", &[mir, target.ty, named.reader]);

        targets.readers.push((reader, written.reader));
        targets
            .laws
            .push((law, x.call("as_typed", &[claim, written.law])));
        targets.read.insert(target.key(), Earlier::Named(named));
        Some(named)
    }
}

fn have_targets(values: &[Constant<'_>]) -> bool {
    for value in values {
        for part in value.parts() {
            if let Constant::Static(..) = part {
                return true;
            }
        }
    }
    false
}
