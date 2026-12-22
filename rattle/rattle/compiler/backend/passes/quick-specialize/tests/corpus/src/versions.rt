// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Specializes each function of a program, and adds up what comes out.

use crate::counts::Counts;
use base::ItemId;
use limits::CompilationConfig;
use mir::PackedFunction;
use specializer::{Declared, Defined, Hint, Library, Policy, Session, Shelf};
use specializer_programs::Program;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug)]
pub struct Totals {
    /// The functions that were given, and what they had.
    pub given: u64,
    pub before: Counts,
    pub changed: u64,
    pub instances: u64,
    pub counts: Counts,
    /// Instances that still call shared code.
    pub partial: u64,
    /// Instances that only one function may call.
    pub private: u64,
    /// Generic functions that have an instance, and are also called as shared code.
    pub copied_and_shared: u64,
    /// Calls from an instance of a shared function that calls a changed one.
    pub through_shared: u64,
}

impl Totals {
    pub const NONE: Totals = Totals {
        given: 0,
        before: Counts::NONE,
        changed: 0,
        instances: 0,
        counts: Counts::NONE,
        partial: 0,
        private: 0,
        copied_and_shared: 0,
        through_shared: 0,
    };
}

#[derive(Drop)]
struct Seen {
    changed: HashSet<ItemId>,
    instances: HashSet<ItemId>,
    copied: HashSet<ItemId>,
    called: Vec<ItemId>,
    called_by_instances: Vec<ItemId>,
}

/// The functions whose names begin as `skipped` says are only specialized as instances.
pub fn add(program: &Program, policy: Policy, skipped: &[&str], totals: &mut Totals) {
    let shelf = shelf_of(program);
    let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let mut session = Session::new(ItemId::root("floor"), &library, policy);
    let mut seen = Seen {
        changed: HashSet::new(),
        instances: HashSet::new(),
        copied: HashSet::new(),
        called: Vec::new(),
        called_by_instances: Vec::new(),
    };
    for &id in library.own_ids() {
        if is_among(&library, id, skipped) {
            continue;
        }
        if let Some(body) = library.function(id).and_then(|it| it.body) {
            totals.given += 1;
            totals.before.add(body.get().body.clone(), &mut Vec::new());
        }
        if let Ok(mut written) = session.function(id) {
            seen.changed.insert(id);
            totals.changed += 1;
            count(&written.pack(), totals, &mut seen.called);
        }
        while let Some(instance) = session.next_instance() {
            if !seen.instances.insert(instance.id) {
                continue;
            }
            let Ok(mut written) = session.write() else {
                continue;
            };
            seen.copied.insert(instance.generic);
            let shared = totals.counts.shared_calls;
            count(&written.pack(), totals, &mut seen.called_by_instances);
            totals.instances += 1;
            totals.private += instance.buyer.is_some() as u64;
            totals.partial += (totals.counts.shared_calls > shared) as u64;
        }
    }

    let mut both = HashSet::new();
    for id in seen.called.iter().chain(&seen.called_by_instances) {
        if seen.copied.contains(id) {
            both.insert(*id);
        }
    }
    totals.copied_and_shared += both.len() as u64;
    for &id in &seen.called_by_instances {
        totals.through_shared += leads_to_changed(&library, id, &seen.changed) as u64;
    }
}

fn is_among(library: &Library<'_, '_>, id: ItemId, starts: &[&str]) -> bool {
    library.function(id).is_some_and(|it| {
        let name = it.name.as_str();
        starts.iter().any(|start| name.starts_with(*start))
    })
}

fn count(function: &PackedFunction, totals: &mut Totals, callees: &mut Vec<ItemId>) {
    totals.counts.add(function.get().body.clone(), callees);
}

fn leads_to_changed(library: &Library<'_, '_>, id: ItemId, changed: &HashSet<ItemId>) -> bool {
    let Some(function) = library.function(id) else {
        return false;
    };
    let (mut counts, mut callees) = (Counts::NONE, Vec::new());
    if let Some(body) = function.body {
        counts.add(body.get().body.clone(), &mut callees);
    }
    function.is_generic && callees.iter().any(|it| changed.contains(it))
}

pub fn shelf_of(program: &Program) -> Shelf<'_> {
    let (mut shelf, mut hints) = (Shelf::new(), HashMap::new());
    for (id, hint) in &program.hints {
        hints.insert(*id, *hint);
    }
    for unit in &program.units {
        for it in unit.declarations() {
            let declared = Declared {
                name: it.name(),
                declaration: it.item(),
            };
            shelf.declare(it.id(), declared);
        }
        for it in unit.functions() {
            let defined = Defined {
                name: it.name(),
                header: None,
                body: Some(it.item()),
                hint: hints.get(&it.id()).copied().unwrap_or(Hint::Unmarked),
                is_generic: it.item().get().generics.parameter_count > 0,
            };
            shelf.define(it.id(), defined);
        }
    }
    shelf
}
