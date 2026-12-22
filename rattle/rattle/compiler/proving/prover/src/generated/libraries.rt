// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two libraries that the generator writes. As terms, a large crate's `needs` would take gigabytes,
//! so it goes to antt a few items at a time.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::hiding::Hiding;
use crate::prover::FOR_TESTS;
use antt::{Definition, File, LargeModule, Mentions, Module, Project};
use base::{ItemPath, Name};
use goals::Library;
use pool::Pool;
use std::collections::BTreeSet;

pub struct Libraries {
    /// The definitions since the last flush.
    pub given: Module,
    pub needs: Module,
    all_given: Module,
    /// What was flushed of `needs` since the last send.
    unsent: Vec<Definition>,
    all_needs: LargeModule,
    /// For each of the author's libraries, what is only for tests, and so gets a library of its own.
    moves: Vec<(ItemPath, BTreeSet<Name>)>,
    /// It gains what `needs` mentions.
    mentions: Option<Mentions>,
}

impl Drop for Libraries {
    #[partial]
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

impl Libraries {
    pub fn new(
        krate: &str,
        invariants: &[File],
        mentions: Option<Mentions>,
        project: &mut Project,
    ) -> Self
        panics_only_if { AnttMayPanic }
    {
        let start = statements::module_for_any_target();
        let mut moves = project.moves_by_split(FOR_TESTS);
        moves.push((
            Library::Invariants.path(krate),
            antt::moved_by_split(invariants, FOR_TESTS),
        ));
        Libraries {
            given: Module::new(),
            needs: Module::new(),
            all_given: statements::module_for_clauses(krate),
            unsent: Vec::new(),
            all_needs: project.begin_large(&start),
            moves,
            mentions,
        }
    }

    /// Apart from each other, the new definitions may cite only what `hiding` has already rewritten.
    #[never_panics]
    pub fn flush(&mut self, krate: &str, hiding: &mut Hiding, pool: &Pool) {
        hiding.rewrite_on(&Library::Given.path(krate), &mut self.given, pool);
        for definition in self.given.take_definitions() {
            self.all_given.add(definition);
        }
        hiding.rewrite_on(&Library::Needs.path(krate), &mut self.needs, pool);

        let mut definitions = self.needs.take_definitions();
        for (from, moved) in &self.moves {
            if moved.is_empty() {
                continue;
            }
            for definition in &mut definitions {
                definition.follow_moves(from, &from.child(FOR_TESTS), moved);
            }
        }
        self.unsent.append(&mut definitions);
    }

    pub fn send(&mut self, project: &mut Project, pool: &Pool)
        panics_only_if { AnttMayPanic }
    {
        let unsent = std::mem::replace(&mut self.unsent, Vec::new());
        if let Some(mentions) = &mut self.mentions {
            mentions.add_definitions(&unsent, pool);
        }
        project.extend_large(&mut self.all_needs, unsent, pool);
    }

    /// Gives all that was flushed of `given` and of `needs`.
    pub fn finish(
        mut self,
        project: &mut Project,
        pool: &Pool,
    ) -> (Module, LargeModule, Option<Mentions>)
        panics_only_if { AnttMayPanic }
    {
        self.send(project, pool);
        let Libraries {
            all_given,
            all_needs,
            mentions,
            given: _,
            needs: _,
            unsent: _,
            moves: _,
        } = self;
        (all_given, all_needs, mentions)
    }
}
