// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Walks over the globals that a definition cites.

use super::{Hiding, is_same};
use antt::{Definition, SubtermsMut, Term};
use base::{ItemPath, Name};
use std::collections::BTreeSet;

pub trait Visitor {
    fn visit(&mut self, global: &mut Term);
}

/// Supplies each global, and shows the citer what came of it.
#[derive(Drop)]
pub struct Supplier<'a>(pub Citer<'a>);

impl Visitor for Supplier<'_> {
    #[never_panics]
    fn visit(&mut self, global: &mut Term) {
        if self.0.hiding.supply(global) {
            visit_term(global, &mut self.0);
        } else {
            self.0.visit(global);
        }
    }
}

/// Collects the names that are cited in one library.
#[derive(Drop)]
pub struct NamesIn<'a> {
    library: &'a ItemPath,
    pub names: BTreeSet<Name>,
}

impl<'a> NamesIn<'a> {
    #[never_panics]
    pub fn new(library: &'a ItemPath) -> Self {
        NamesIn {
            library,
            names: BTreeSet::new(),
        }
    }
}

impl Visitor for NamesIn<'_> {
    #[never_panics]
    fn visit(&mut self, global: &mut Term) {
        if let Term::Global(library, name) | Term::GlobalAt(library, name, _) = &*global
            && is_same(library, self.library)
            && !self.names.contains(name)
        {
            self.names.insert(name.clone());
        }
    }
}

#[derive(Drop)]
pub struct Citer<'a> {
    hiding: &'a Hiding,
    pub beside: NamesIn<'a>,
    pub parts: BTreeSet<usize>,
    pub has_lemma: bool,
}

impl<'a> Citer<'a> {
    #[never_panics]
    pub fn new(hiding: &'a Hiding, library: &'a ItemPath) -> Self {
        Citer {
            hiding,
            beside: NamesIn::new(library),
            parts: BTreeSet::new(),
            has_lemma: false,
        }
    }
}

impl Visitor for Citer<'_> {
    #[never_panics]
    fn visit(&mut self, global: &mut Term) {
        if let Term::Global(library, name) | Term::GlobalAt(library, name, _) = &*global
            && !is_same(library, self.beside.library)
            && let Some(parts) = self.hiding.taken_by_global(library, name)
        {
            self.parts.extend(parts.iter().copied());
        }
        if let Term::Global(library, name) | Term::GlobalAt(library, name, _) = &*global
            && let Some(own) = &self.hiding.own
        {
            self.has_lemma |= own.is_lemma(library, name.as_str());
        }
        self.beside.visit(global);
    }
}

#[never_panics]
pub fn for_each_global<V: Visitor>(definition: &mut Definition, visitor: &mut V) {
    visit_term(&mut definition.ty, visitor);
    visit_term(&mut definition.body, visitor);
}

#[never_panics]
fn visit_term<V: Visitor>(term: &mut Term, visitor: &mut V) {
    let mut subterms = SubtermsMut::of(term);
    while let Some(subterm) = subterms.next() {
        match subterm {
            Term::Global(..) | Term::GlobalAt(..) => visitor.visit(subterm),
            _ => subterms.enter(subterm),
        }
    }
}
