// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the unknown parts that each definition of a module takes.

use super::visitors::{Citer, Supplier, for_each_global};
use super::{Hiding, Key, Numbers, Taking, hash, key};
use crate::contracts::reader_laws::reader_of;
use antt::{Definition, Module, Term};
use base::{IdVec, ItemId, ItemPath, Name};
use codegen::Named;
use limits::DEFINITIONS_PER_TASK;
use parallel::{Job, into_pieces, run_all};
use pool::Pool;
use std::collections::BTreeSet;

/// What decides which parts a definition takes.
#[derive(Drop)]
struct Citations {
    hash: ItemId,
    own: Key,
    /// The definitions of its own library that it cites, each after its hash.
    beside: Vec<(ItemId, Key)>,
    /// The parts that the others take.
    parts: BTreeSet<usize>,
    /// Whether it cites an author's proof.
    has_lemma: bool,
}

/// Some of a module's definitions. They have their real parts once they have their citations.
#[derive(Drop)]
struct Piece<'a> {
    hiding: &'a Hiding,
    library: &'a ItemPath,
    definitions: Vec<Definition>,
}

impl Job for Piece<'_> {
    type Output = (Vec<Definition>, Vec<Citations>);

    #[never_panics]
    fn run(self) -> (Vec<Definition>, Vec<Citations>) {
        let Piece {
            hiding,
            library,
            mut definitions,
        } = self;
        let citations = hiding.supply_all(library, &mut definitions);
        (definitions, citations)
    }
}

impl Hiding {
    /// The same as `add`, but it leaves the module for the caller to add.
    #[never_panics]
    pub fn rewrite(&mut self, library: &ItemPath, generated: &mut Module) -> Vec<Taking> {
        if self.changes_nothing() {
            return Vec::new();
        }
        let mut definitions = generated.take_definitions();
        let citations = self.supply_all(library, &mut definitions);
        self.bind_parts(library, definitions, &citations, generated)
    }

    /// The same, with the pool's help.
    #[never_panics]
    pub fn rewrite_on(
        &mut self,
        library: &ItemPath,
        generated: &mut Module,
        pool: &Pool,
    ) -> Vec<Taking> {
        if self.changes_nothing() {
            return Vec::new();
        }
        let pieces = self.pieces(library, generated.take_definitions());
        let (definitions, citations) = parallel::unzip(run_all(pool, pieces));
        let (definitions, citations) = (parallel::concat(definitions), parallel::concat(citations));
        self.bind_parts(library, definitions, &citations, generated)
    }

    #[never_panics]
    fn changes_nothing(&self) -> bool {
        self.parts.is_empty() && self.restated.is_empty()
    }

    #[never_panics]
    fn pieces<'a>(&'a self, library: &'a ItemPath, all: Vec<Definition>) -> Vec<Piece<'a>> {
        let mut pieces = Vec::new();
        for definitions in into_pieces(all, DEFINITIONS_PER_TASK) {
            pieces.push(Piece {
                hiding: self,
                library,
                definitions,
            });
        }
        pieces
    }

    /// It changes nothing in `self`, so the order of the definitions doesn't matter.
    #[never_panics]
    fn supply_all(&self, library: &ItemPath, definitions: &mut [Definition]) -> Vec<Citations> {
        let mut all = Vec::new();
        for definition in definitions {
            let mut supplier = Supplier(Citer::new(self, library));
            for_each_global(definition, &mut supplier);

            let Supplier(
                Citer {
                    beside,
                    parts,
                    has_lemma,
                    ..
                },
            ) = supplier;
            let mut cited = Vec::new();
            for name in &beside.names {
                cited.push((hash(library, name), key(library, name.as_str())));
            }
            all.push(Citations {
                hash: hash(library, &definition.name),
                own: key(library, definition.name.as_str()),
                beside: cited,
                parts,
                has_lemma,
            });
        }
        all
    }

    /// Puts the definitions back, and returns those that take any part.
    #[never_panics]
    fn bind_parts(
        &mut self,
        library: &ItemPath,
        definitions: Vec<Definition>,
        citations: &[Citations],
        generated: &mut Module,
    ) -> Vec<Taking> {
        self.find_taken(citations);

        let mut taking = Vec::new();
        for mut definition in definitions {
            if let Some(parts) = self.taken_by_global(library, &definition.name) {
                let mut keys = Vec::new();
                for number in parts.iter().rev() {
                    if let Some(part) = self.parts.get(*number) {
                        let ty = std::mem::replace(&mut definition.ty, Term::Number(0));
                        definition.ty = Term::InstancePi(
                            Name::new(""),
                            Box::new(part.cite("Hidden")),
                            Box::new(ty),
                        );
                        keys.push(part.key.clone());
                    }
                }
                keys.reverse();
                taking.push(Named::new(
                    hash(library, &definition.name),
                    key(library, definition.name.as_str()),
                    IdVec::from_vec(keys),
                ));
            }
            generated.add(definition);
        }
        taking
    }

    /// Each reader of another crate than this that has a law, with the parts which that takes.
    #[never_panics]
    pub(super) fn reader_laws(&self, krate: &str) -> Vec<(usize, Numbers)> {
        let mut found = Vec::new();
        for part in &self.parts {
            if let Some(reader) = reader_of(part.name.as_str())
                && part.krate.as_str() != krate
                && let Some(taken) = self.taken.get(&part.key)
            {
                let library = statements::Library::Contracts.path(part.krate.as_str());
                if let Some(number) = self.numbers.get(&key(&library, reader)) {
                    found.push((*number, taken.clone()));
                }
            }
        }
        found
    }

    #[never_panics]
    fn find_taken(&mut self, citations: &[Citations]) {
        let mut has_grown = true;
        while has_grown {
            has_grown = false;
            for it in citations {
                let parts = self.unknown_parts_of(it);
                if parts.len() > self.taken_by_key(it.hash, &it.own).len() {
                    self.hashes.insert(it.hash, 0);
                    self.taken.insert(it.own.clone(), parts);
                    has_grown = true;
                }
            }
        }
    }

    #[never_panics]
    fn taken_by_key(&self, hash: ItemId, key: &Key) -> &[usize] {
        if self.hashes.get(hash).is_some()
            && let Some(parts) = self.taken.get(key)
        {
            return parts.as_slice();
        }
        &[]
    }

    /// As far as `taken` has them so far. An author's proof is offered the law of each reader that its citer
    /// takes.
    #[never_panics]
    fn unknown_parts_of(&self, citations: &Citations) -> Numbers {
        let mut reached = citations.parts.clone();
        if self.hashes.get(citations.hash).is_some()
            && let Some(number) = self.numbers.get(&citations.own)
        {
            reached.insert(*number);
        }
        for (hash, key) in &citations.beside {
            reached.extend(self.taken_by_key(*hash, key).iter().copied());
        }
        if citations.has_lemma
            && let Some(own) = &self.own
        {
            for (reader, taken) in &own.reader_laws {
                if reached.contains(reader) {
                    reached.extend(taken.iter().copied());
                }
            }
        }

        let mut parts = Vec::new();
        for number in reached {
            if number < self.parts.len()
                && !matches!(&self.own, Some(own) if own.real.contains_key(&number))
            {
                parts.push(number);
            }
        }
        parts
    }
}
