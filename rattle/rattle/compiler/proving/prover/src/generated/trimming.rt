// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Leaves out of a trial what only the theorems of skipped functions would cite.
//!
//! The author's files may name such a function's goals, so it keeps those, whatever else the files name,
//! and all that these cite. What is left out wrongly is a name that antt doesn't find.

use super::libraries::Libraries;
use super::{Wanted, add_proof};
use crate::theorem::words::Words;
use antt::{Definition, Module, Subterms, Term};
use base::{ItemPath, Name};
use goals::{Library, Plan};
use proof_terms::{Proof, Shared};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Drop)]
pub struct Trimming<'a> {
    words: &'a Words,
    needs: ItemPath,
    /// The definitions that functions share, and that were kept already.
    shared: BTreeSet<Name>,
}

impl<'a> Trimming<'a> {
    #[never_panics]
    pub fn new(krate: &str, words: &'a Words) -> Self {
        Trimming {
            words,
            needs: Library::Needs.path(krate),
            shared: BTreeSet::new(),
        }
    }

    /// Adds a function's goals, which are `made`, and as much of its proof as is wanted.
    #[never_panics]
    pub fn add(
        &mut self,
        plan: &Plan<'_>,
        goal: &Wanted<'_>,
        mut made: Vec<Definition>,
        proof: Proof,
        is_proved: bool,
        out: &mut Libraries,
        theorems: &mut BTreeMap<String, Term>,
    ) {
        let mut shared = BTreeSet::new();
        for it in &proof.shared {
            shared.insert(Name::new(&it.name));
        }
        let (goals, mut rest, mut none) = (made.len(), Module::new(), Shared::new());
        add_proof(
            plan,
            goal,
            proof,
            &mut out.given,
            &mut rest,
            &mut none,
            theorems,
        );
        made.append(&mut rest.take_definitions());

        // A selected function may need what the type of an `async fn`'s future hides.
        let is_whole = is_proved || goal.callee.function.get().is_async();
        let kept = self.reached(&made, if is_whole { made.len() } else { goals });
        for (position, it) in made.into_iter().enumerate() {
            if kept.contains(&position)
                && (!shared.contains(&it.name) || self.shared.insert(it.name.clone()))
            {
                out.needs.add(it);
            }
        }
    }

    /// The positions of the first `needed`, of those that are named, and of all that these cite.
    #[never_panics]
    fn reached(&self, made: &[Definition], needed: usize) -> BTreeSet<usize> {
        let (mut positions, mut pending) = (BTreeMap::new(), Vec::new());
        for (position, it) in made.iter().enumerate() {
            positions.insert(&it.name, position);
            if position < needed || self.words.have(it.name.as_str()) {
                pending.push(position);
            }
        }

        let mut reached = BTreeSet::new();
        if needed >= made.len() {
            for position in pending {
                reached.insert(position);
            }
            return reached;
        }

        while let Some(position) = pending.pop() {
            if reached.insert(position)
                && let Some(it) = made.get(position)
            {
                self.add_cited(&it.ty, &positions, &mut pending);
                self.add_cited(&it.body, &positions, &mut pending);
            }
        }
        reached
    }

    #[never_panics]
    fn add_cited(&self, term: &Term, positions: &BTreeMap<&Name, usize>, cited: &mut Vec<usize>) {
        for subterm in Subterms::of(term) {
            if let Term::Global(library, name) | Term::GlobalAt(library, name, _) = subterm
                && *library == self.needs
                && let Some(position) = positions.get(&name)
            {
                cited.push(*position);
            }
        }
    }
}
