// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses a `prove!` that nothing would check. This is trusted.
//!
//! Only the generator reads one, so no goal has it. A function with one therefore has to have a generated proof
//! of each contract, and that proof has to state it. What the generator makes of it isn't checked.

use crate::generated::SolvedItem;
use crate::headers::Headers;
use crate::select::{Provable, Selected};
use crate::{Crate, Error};
use antt::{Location, Module, Subterms, Term};
use base::{ItemId, Span};
use body::{Note, Point, Ranged, Statement};
use goals::Offer;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Drop)]
pub struct Claims {
    /// The functions for which no proof by hand may replace the generated one.
    pub functions: BTreeSet<ItemId>,
    unchecked: Vec<Location>,
}

/// The names of what the generator wrote.
#[derive(Clone, Copy)]
struct Written<'a> {
    proofs: &'a BTreeMap<String, Term>,
    definitions: &'a BTreeSet<String>,
}

impl Claims {
    /// `proofs` and `given` are the generator's.
    #[never_panics]
    pub fn new(
        source: &Crate<'_>,
        solved: &[SolvedItem<'_>],
        selected: &Selected<'_, '_>,
        headers: &Headers,
        proofs: &BTreeMap<String, Term>,
        given: &mut Module,
    ) -> Self {
        let mut by_id = BTreeMap::new();
        for it in &selected.functions {
            by_id.insert(it.function.id(), *it);
        }

        let definitions = &quoting_source(given);
        let written = Written {
            proofs,
            definitions,
        };
        let mut claims = Claims {
            functions: BTreeSet::new(),
            unchecked: Vec::new(),
        };
        for it in solved {
            if !it.item.clauses().is_empty() {
                claims.add_item(source, headers, it, &by_id, written);
            }
        }
        claims
    }

    #[never_panics]
    pub fn check(&self) -> Result<(), Vec<Error>> {
        if self.unchecked.is_empty() {
            Ok(())
        } else {
            Err(self.explain(Vec::new()))
        }
    }

    /// Adds its own errors, and drops the advice to prove a `prove!` by hand.
    #[never_panics]
    pub fn explain(&self, mut errors: Vec<Error>) -> Vec<Error> {
        for location in &self.unchecked {
            let reason = unsupported_at(&errors, *location);
            errors.retain(|error| !matches!(error, Error::Unsupported(at, ..) if *at == *location));
            errors.push(Error::UncheckedClaim(*location, reason));
        }
        errors
    }

    #[never_panics]
    fn add_item(
        &mut self,
        source: &Crate<'_>,
        headers: &Headers,
        solved: &SolvedItem<'_>,
        selected: &BTreeMap<ItemId, Provable<'_, '_>>,
        written: Written<'_>,
    ) {
        let (mut seen, mut file) = (BTreeSet::new(), None);
        for ((id, _), body) in solved.item.bodies().iter().zip(solved.ranged.iter()) {
            let found = claims_in(*body);
            for (number, _) in &found {
                if let Some(clause) = solved.item.clauses().get(*number as usize) {
                    seen.insert(clause.start());
                }
            }
            let in_mir = headers.definitions.items().in_mir(*id);
            let Some(function) = selected.get(&in_mir) else {
                continue;
            };

            let own_file = file_of(source, headers, *id);
            file = Some(own_file);
            if found.is_empty() {
                continue;
            }

            let is_generated = self.add_function(headers, in_mir, selected, written);
            for &(number, span) in &found {
                if !is_generated || !written.states(*function, number) {
                    self.refuse(Location::new(own_file, span));
                }
            }
        }

        if let Some(file) = file {
            self.refuse_unseen(file, solved.item.clauses(), &seen);
        }
    }

    /// An `async fn`'s body runs in its future's methods. Returns whether all have generated proofs.
    #[never_panics]
    fn add_function(
        &mut self,
        headers: &Headers,
        function: ItemId,
        selected: &BTreeMap<ItemId, Provable<'_, '_>>,
        written: Written<'_>,
    ) -> bool {
        let mut ids = proof_terms::future_methods(headers.definitions.items(), function);
        ids.push(function);

        let mut is_generated = true;
        for id in &ids {
            self.functions.insert(*id);
            if let Some(it) = selected.get(id)
                && !written.proves(*it)
            {
                is_generated = false;
            }
        }
        is_generated
    }

    /// No body has code that can't run. This goes by where each starts, since one may have several numbers.
    #[never_panics]
    fn refuse_unseen(&mut self, file: u32, all: &[Span], seen: &BTreeSet<u32>) {
        for span in all {
            if !seen.contains(&span.start()) {
                self.refuse(Location::new(file, *span));
            }
        }
    }

    #[never_panics]
    fn refuse(&mut self, location: Location) {
        if !self.unchecked.contains(&location) {
            self.unchecked.push(location);
        }
    }
}

impl Written<'_> {
    #[never_panics]
    fn proves(self, it: Provable<'_, '_>) -> bool {
        for offer in it.callee.offers() {
            if !self.proofs.contains_key(&it.function.goal_name(offer)) {
                return false;
            }
        }
        true
    }

    /// The generator doesn't go into a block or a statement that is proved by hand.
    #[never_panics]
    fn states(self, it: Provable<'_, '_>, number: u32) -> bool {
        self.has_claim(it.function.name(), number)
            && (!it.callee.has_second_contract()
                || self.has_claim(&it.function.goal_name(Offer::Io), number))
    }

    #[never_panics]
    fn has_claim(self, proof: &str, number: u32) -> bool {
        self.definitions
            .contains(&format!("{proof}-claim-{number}"))
    }
}

/// A name alone won't do, since the second loop that is labeled `'claim` also gives an `f-claim-2`.
#[never_panics]
fn quoting_source(module: &mut Module) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for definition in module.take_definitions() {
        if has_snippet(&definition.body) {
            names.insert(String::from(definition.name.as_str()));
        }
        module.add(definition);
    }
    names
}

#[never_panics]
fn has_snippet(term: &Term) -> bool {
    let mut subterms = Subterms::of(term);
    while let Some(subterm) = subterms.next() {
        if let Term::Snippet(_) = subterm {
            return true;
        }
    }
    false
}

/// The number of each `prove!` among its item's, and its statement.
#[never_panics]
fn claims_in(body: Ranged<'_>) -> Vec<(u32, Span)> {
    let mut found = Vec::new();
    for index in 0..body.on_cancel().end().index() {
        let point = Point::from_index(index);
        if let Statement::Note(Note::Prove(number)) = body.statement(point) {
            found.push((*number, body.site(point).span()));
        }
    }
    found
}

#[never_panics]
fn file_of(source: &Crate<'_>, headers: &Headers, function: ItemId) -> u32 {
    match headers.locations.get(&function) {
        Some(header) => source.file_of_body(function, *header),
        None => 0,
    }
}

#[never_panics]
fn unsupported_at(errors: &[Error], location: Location) -> Option<&'static str> {
    for error in errors {
        if let Error::Unsupported(at, _, what) = error
            && *at == location
        {
            return Some(*what);
        }
    }
    None
}
