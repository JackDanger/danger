// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Has the generator read closures' contracts off their bodies, before it proves anything.
//!
//! So a contract doesn't depend on whether its closure is proved by hand.

use super::heaviest::{heaviest_first, in_order};
use super::{AllWanted, Gate, SolvedItem, generators_part, round_size, written};
use crate::closures::inferring::BodyLevels;
use crate::generated::attempts::{Attempted, Closures, Gates, Generator};
use crate::generated::by_hand::Attempt;
use crate::headers::Headers;
use crate::select::Selected;
use crate::{Crate, Error};
use antt::{Location, Module, Term};
use base::ItemId;
use borrowck::Solution;
use elaborate::TypedBody;
use goals::Plan;
use known::Listing;
use pool::Pool;
use proof_terms::{Contract, Contracts, Proof, Unread};
use statements::Inferred;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use types::{FunctionRef, Head, OwnerRef};

/// One that calls a closure whose contract is inferred.
#[derive(Clone, Copy)]
struct Method<'a> {
    header: FunctionRef<'a>,
    closure: Head,
    inferred: Inferred,
    location: Location,
    body: &'a TypedBody,
    solution: &'a Solution,
}

/// An item that has such methods.
#[derive(Clone, Copy)]
struct Owner<'a> {
    position: usize,
    /// Among all the items.
    index: usize,
    solved: &'a SolvedItem<'a>,
    levels: &'a BodyLevels,
    /// Whether a proof is near it.
    is_wanted: bool,
}

/// The position of the first owner that has each method.
type Positions = BTreeMap<ItemId, usize>;

/// A contract, with the definitions that state it.
type Found = (Contract, Vec<(String, Term)>);

#[derive(Clone, Copy)]
struct Reader<'a, 's> {
    source: &'a Crate<'s>,
    plan: &'a Plan<'a>,
    headers: &'a Headers,
    declared: &'a [String],
    mentioned: &'a [String],
    wanted: &'a AllWanted<'a>,
}

/// An item to read, to attempt, or both.
#[derive(Clone, Copy)]
struct Task<'a> {
    solved: &'a SolvedItem<'a>,
    levels: &'a BodyLevels,
    owner: Option<Owner<'a>>,
    is_attempted: bool,
}

/// What came of each, unless it depends on another item's closures.
type Done<'a> = (Option<Vec<Found>>, Option<Attempted<'a>>);

/// By the method.
type Proofs = BTreeMap<ItemId, (Proof, bool)>;

/// Adds their definitions to `closures`. One is `⊤` if its body is unsupported, or no proof is near it.
///
/// It also attempts the first round of proofs, so that a closure's is made once and no thread waits.
///
/// `declared` is what `Invariants.antt` exports, and `mentioned` is what is `pub` in or below it.
#[never_panics]
pub fn read_all<'a>(
    source: &'a Crate<'_>,
    solved: &'a [SolvedItem<'a>],
    leveled: &'a [BodyLevels],
    plan: &'a Plan<'a>,
    in_scope: &Selected<'_, '_>,
    wanted: &'a AllWanted<'a>,
    headers: &'a Headers,
    declared: &'a [String],
    mentioned: &'a [String],
    closures: &mut Module,
    pool: &Pool,
) -> Result<Read<'a>, Vec<Error>> {
    let owners = owners_among(plan, headers, solved, leveled, &ids_of(in_scope));
    let (positions, are_distinct) = positions_of(plan, headers, &owners);
    let early = if are_distinct { round_size(pool) } else { 0 };
    let reader = Reader {
        source: &*source,
        plan: &*plan,
        headers: &*headers,
        declared: &*declared,
        mentioned: &*mentioned,
        wanted: &*wanted,
    };
    let tasks = tasks_for(solved, leveled, &owners, early);
    reader.read_each(&tasks, &positions, closures, pool)
}

/// The contracts, and what is attempted of the first items.
pub type Read<'a> = (Contracts, Vec<Option<Attempted<'a>>>);

/// The first `early` items are attempted.
#[never_panics]
fn tasks_for<'a>(
    solved: &'a [SolvedItem<'a>],
    leveled: &'a [BodyLevels],
    owners: &[Owner<'a>],
    early: usize,
) -> Vec<Task<'a>> {
    let (mut tasks, mut next) = (Vec::new(), 0usize);
    for (index, (one, levels)) in solved.iter().zip(leveled.iter()).enumerate() {
        let owner = owners.get(next).copied().filter(|it| it.index == index);
        if owner.is_some() {
            next = next.saturating_add(1);
        }
        if owner.is_some() || index < early {
            tasks.push(Task {
                solved: one,
                levels,
                owner,
                is_attempted: index < early,
            });
        }
    }
    tasks
}

impl<'a> Reader<'a, '_> {
    /// A closure sees the contracts that come before its own. The pool reads each item as if it were the
    /// first, and one that turns out to use an earlier item's closure is read again in its turn.
    #[never_panics]
    fn read_each(
        &self,
        tasks: &[Task<'a>],
        positions: &Positions,
        closures: &mut Module,
        pool: &Pool,
    ) -> Result<Read<'a>, Vec<Error>> {
        let alone = self.read_each_alone(tasks, positions, pool);
        let (mut contracts, mut gate) = (Contracts::new(), Gate::new(self.plan.closed()));
        let mut early = Vec::new();
        for (task, done) in tasks.iter().zip(alone) {
            let (found, attempted) = done.unwrap_or((None, None));
            if task.is_attempted {
                early.push(attempted);
            }
            let Some(owner) = task.owner else {
                continue;
            };
            let found = match found {
                Some(it) => {
                    self.add(owner, &it, &mut contracts);
                    it
                }
                None => self.read_item(&mut gate, owner, &mut contracts, None, &mut Proofs::new()),
            };
            self.define_all(owner, found, closures)?;
        }
        Ok((contracts, early))
    }

    #[never_panics]
    fn read_each_alone(
        &self,
        tasks: &[Task<'a>],
        positions: &Positions,
        pool: &Pool,
    ) -> Vec<Option<Done<'a>>> {
        let (gates, mut solved) = (Gates::new(self.plan.closed()), Vec::new());
        for it in tasks {
            solved.push(it.solved);
        }
        let shares = heaviest_first(&solved, pool);
        let done = pool.map(&shares, |it| self.do_some(tasks, it, positions, &gates));
        in_order(done, tasks.len())
    }

    #[never_panics]
    fn do_some(
        &self,
        tasks: &[Task<'a>],
        which: &[usize],
        positions: &Positions,
        gates: &Gates<'a>,
    ) -> Vec<(usize, Done<'a>)> {
        let (mut gate, mut all) = (gates.take(), Vec::new());
        for index in which {
            if let Some(task) = tasks.get(*index) {
                all.push((*index, self.do_alone(&mut gate, *task, positions)));
            }
        }
        gates.give_back(gate);
        all
    }

    #[never_panics]
    fn do_alone(&self, gate: &mut Gate<'a>, task: Task<'a>, owners: &Positions) -> Done<'a> {
        let (mut contracts, mut proofs, is_asked) = (
            Contracts::new(),
            Proofs::new(),
            Cell::new(false),
        );
        let own = task.owner.map(|it| it.position);
        let unread = |end: usize| Unread {
            owners,
            end,
            own,
            is_asked: &is_asked,
        };
        let mut found = Vec::new();
        if let Some(owner) = task.owner {
            let before = Some(unread(owner.position));
            found = self.read_item(gate, owner, &mut contracts, before, &mut proofs);
        }
        if is_asked.get() {
            return (None, None);
        }
        if !task.is_attempted {
            return (Some(found), None);
        }

        let generator = Generator {
            source: self.source,
            plan: self.plan,
            wanted: self.wanted,
            declared: self.declared,
            mentioned: self.mentioned,
        };
        let closures = Closures {
            contracts: &contracts,
            unread: Some(unread(usize::MAX)),
            proofs,
        };
        let attempted = generator.attempt_item(gate, task.solved, task.levels, closures);
        (Some(found), (!is_asked.get()).then_some(attempted))
    }

    /// Adds each contract to `contracts` before it reads the next. That lacks the `unread` ones.
    #[never_panics]
    fn read_item(
        &self,
        gate: &mut Gate<'a>,
        owner: Owner<'a>,
        contracts: &mut Contracts,
        unread: Option<Unread<'_>>,
        proofs: &mut Proofs,
    ) -> Vec<Found> {
        let mut all = Vec::new();
        for method in methods_of(self.plan, self.headers, owner.solved) {
            let mut found = None;
            if owner.is_wanted {
                if let Some(mut proof) = read(*self, owner, method, &*contracts, unread, gate) {
                    found = proof.0.inferred.take();
                    proofs.insert(method.header.id(), proof);
                }
            }
            let (known, terms) = found.unwrap_or((Contract::new(), Vec::new()));
            contracts.insert(method.header.id(), known.clone());
            all.push((known, terms));
        }
        all
    }

    #[never_panics]
    fn add(&self, owner: Owner<'a>, found: &[Found], contracts: &mut Contracts) {
        let methods = methods_of(self.plan, self.headers, owner.solved);
        for (method, it) in methods.iter().zip(found.iter()) {
            contracts.insert(method.header.id(), it.0.clone());
        }
    }

    #[never_panics]
    fn define_all(
        &self,
        owner: Owner<'a>,
        found: Vec<Found>,
        closures: &mut Module,
    ) -> Result<(), Vec<Error>> {
        let methods = methods_of(self.plan, self.headers, owner.solved);
        for (method, it) in methods.into_iter().zip(found) {
            let (_, terms) = it;
            method.define(terms, closures)?;
        }
        Ok(())
    }
}

#[never_panics]
fn read<'a, 't: 'a>(
    reader: Reader<'a, '_>,
    owner: Owner<'a>,
    method: Method<'a>,
    contracts: &'a Contracts,
    unread: Option<Unread<'a>>,
    gate: &mut Gate<'t>,
) -> Option<(Proof, bool)> {
    let (id, item, body, solution) = (
        method.header.id(),
        owner.solved.item,
        method.body,
        method.solution,
    );
    let (source, plan, levels, mentioned) = (
        reader.source,
        reader.plan,
        owner.levels,
        reader.mentioned,
    );
    let function = plan.function(id)?;
    let has_given = mentioned.contains(&String::from(function.name()));
    let (function, start) = (function.clone(), Some(method.location));
    let location = start.as_ref();

    let callee = method.header;
    let (mut marks, mut listing) = (gate.marks(), Listing::new());
    let attempt = Attempt {
        plan,
        item,
        function: &function,
        goal: function.name(),
        body,
        admitted: gate.admit(&mut marks, &mut listing, callee, body),
        solution,
        own: &levels.own.items,
        levels: levels.of(id),
        written: written(
            item, source, id, location, has_given, mentioned, contracts, unread,
        ),
        declared: reader.declared,
    };
    attempt.prove().ok()
}

#[never_panics]
fn owners_among<'a>(
    plan: &'a Plan<'a>,
    headers: &Headers,
    solved: &'a [SolvedItem<'a>],
    leveled: &'a [BodyLevels],
    wanted: &BTreeSet<ItemId>,
) -> Vec<Owner<'a>> {
    let mut owners = Vec::new();
    for (index, (one, levels)) in solved.iter().zip(leveled.iter()).enumerate() {
        if !methods_of(plan, headers, one).is_empty() {
            owners.push(Owner {
                position: owners.len(),
                index,
                solved: one,
                levels,
                is_wanted: has_any(one, wanted),
            });
        }
    }
    owners
}

/// With whether each method has just one owner.
#[never_panics]
fn positions_of<'a>(
    plan: &'a Plan<'a>,
    headers: &Headers,
    owners: &[Owner<'a>],
) -> (Positions, bool) {
    let (mut positions, mut are_distinct) = (BTreeMap::new(), true);
    for owner in owners.iter().rev() {
        for method in methods_of(plan, headers, owner.solved) {
            are_distinct &= positions
                .insert(method.header.id(), owner.position)
                .is_none();
        }
    }
    (positions, are_distinct)
}

/// Each closure's are together, and the one with its body comes first.
#[never_panics]
fn methods_of<'a>(
    plan: &'a Plan<'a>,
    headers: &Headers,
    solved: &'a SolvedItem<'a>,
) -> Vec<Method<'a>> {
    let mut all = Vec::new();
    for ((id, body), solution) in &solved.bodies {
        if let Some(method) = method_of(plan, headers, *id, body, solution) {
            all.push(method);
        }
    }

    let (mut closures, mut grouped) = (Vec::new(), Vec::new());
    for first in &all {
        if !closures.contains(&first.closure) {
            closures.push(first.closure);
            grouped.extend(all.iter().filter(|it| it.closure == first.closure).copied());
        }
    }
    grouped
}

#[never_panics]
fn method_of<'a>(
    plan: &'a Plan<'a>,
    headers: &Headers,
    id: ItemId,
    body: &'a TypedBody,
    solution: &'a Solution,
) -> Option<Method<'a>> {
    let header = plan.callee(id)?.function;
    let inferred = statements::inferred_of(plan.summaries(), header.item())?;
    let OwnerRef::Impl(owner) = header.owner() else {
        return None;
    };
    Some(Method {
        header,
        closure: owner.self_ty().head(),
        inferred,
        location: *headers.locations.get(&id)?,
        body,
        solution,
    })
}

impl Method<'_> {
    #[never_panics]
    fn define(
        self,
        mut terms: Vec<(String, Term)>,
        closures: &mut Module,
    ) -> Result<(), Vec<Error>> {
        let (mut lacks_pre, mut lacks_post) = (self.inferred == Inferred::PreAndPost, true);
        while let Some((part, body)) = terms.pop() {
            lacks_pre &= part.as_str() != "pre";
            lacks_post &= part.as_str() != "post";
            self.define_part(&part, Some(body), closures)?;
        }

        if lacks_pre {
            self.define_part("pre", None, closures)?;
        }
        if lacks_post {
            self.define_part("post", None, closures)?;
        }
        Ok(())
    }

    #[never_panics]
    fn define_part(
        self,
        part: &str,
        body: Option<Term>,
        closures: &mut Module,
    ) -> Result<(), Vec<Error>> {
        match statements::define_inferred(self.header, part, body, generators_part(self.location)) {
            Ok(definition) => Ok(closures.add(definition)),
            Err(error) => Err(vec![Error::Statement(self.location, error)]),
        }
    }
}

#[never_panics]
fn ids_of(selected: &Selected<'_, '_>) -> BTreeSet<ItemId> {
    let mut ids = BTreeSet::new();
    for it in &selected.functions {
        ids.insert(it.function.id());
    }
    ids
}

#[never_panics]
fn has_any(solved: &SolvedItem<'_>, ids: &BTreeSet<ItemId>) -> bool {
    solved.item.bodies().iter().any(|it| ids.contains(&it.0))
}
