// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each thread lowers the answers for its own types until they settle, given the others' from the last
//! round. An answer only ever gets worse, so the result is the same however the types are shared out.

ghost { from Rattle.resolve.specs.Arities use IsFlawless };
ghost { from Rattle.resolve.specs.Inferred use AreAlike, Describes, IsAbout };
ghost { from Rattle.resolve.specs.Presence use HaveItems };
ghost { from Rattle.resolve.specs.Rounds use IsFor, IsOf };
ghost { from Rattle.resolve.specs.Terms use HasData };
ghost { from Rattle.types.specs.Closure.Closed use HasTraits };
ghost { from Rattle.types.specs.Layout.Lookup use item_at };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use super::arity::{bounds_in, check_arities, data_item, definition_in};
use super::known::{FactTable, subject_of};
use super::size::may_be_endless;
use super::{
    Facts, Known, contents, drop_use, ghosts, in_dependency_order, marker, outlives, slot_count,
    variance,
};
use crate::collect::Declared;
use crate::{Definitions, Diagnostic, Error};
use base::ItemId;
use limits::{MAX_PARALLEL_ROUNDS, TYPES_PER_TASK};
use parallel::{Cut, cuts};
use pool::Pool;
use std::collections::HashMap;
use types::{Contents, Head, Item, Items, Table, Ty};

#[derive(Drop)]
pub(crate) struct Inferred {
    pub(crate) facts: Vec<Facts>,
    pub(crate) may_be_endless: bool,
    pub(crate) errors: Vec<Diagnostic>,
}

/// `withheld` has the type and the trait of each `impl !Trait`. The facts are in the order of `types`.
pub(crate) fn infer(
    pool: &Pool,
    definitions: &Definitions,
    withheld: &marker::Withheld,
    types: &[&Declared<'_>],
) -> Inferred
    requires given { HaveItems definitions.now.items types.now }
    requires traits { HasTraits definitions.now.items }
    ensures { All (Describes definitions.now.items (length types.now)) result.facts }
{
    let size = types
        .len()
        .div_ceil(pool.threads().max(1))
        .max(TYPES_PER_TASK);
    let mut inferred = Inferred::new();
    let mut table = start_all(pool, definitions, withheld, types, size, &mut inferred);
    if !inferred.errors.is_empty() {
        return inferred;
    }
    if run_rounds(pool, definitions, &mut table, size) {
        return inferred.with_facts(table);
    }

    // One share settles in one round.
    let mut whole = start_all(
        pool,
        definitions,
        withheld,
        types,
        types.len(),
        &mut inferred,
    );
    run_round(pool, definitions, &mut whole, types.len());
    inferred.with_facts(whole)
}

impl Inferred {
    fn new() -> Self
        ensures { length result.facts ≡ 0 }
    {
        Inferred {
            facts: Vec::new(),
            may_be_endless: false,
            errors: Vec::new(),
        }
    }

    fn with_facts(mut self, table: FactTable<'_>) -> Self
        ensures { All (Describes table.items.now table.total) result.facts }
    {
        self.facts = in_written_order(table);
        self
    }
}

fn in_written_order(table: FactTable<'_>) -> Vec<Facts>
    ensures { All (Describes table.items.now table.total) result }
{
    let mut facts = table.into_all();
    facts.sort_by_key(|it| it.index);
    facts
}

fn start_all<'a>(
    pool: &Pool,
    definitions: &'a Definitions,
    withheld: &marker::Withheld,
    types: &[&Declared<'_>],
    size: usize,
    inferred: &mut Inferred,
) -> FactTable<'a>
    requires { HaveItems definitions.now.items types.now }
    ensures table { IsFor definitions.now.items (length types.now) result }
    ensures facts { inferred.new.facts ≡ inferred.old.facts }
{
    let shares = pool.map(
        &cuts(types.len(), size),
        |cut|
            requires {
                (cut.now.end ≤ length types.now) × HaveItems definitions.now.items types.now
            }
            ensures {
                All
                  (Describes definitions.now.items (length types.now))
                  result.facts
            }
        { start(definitions, withheld, types, *cut) },
    );
    join(definitions, types.len(), shares, inferred)
}

fn join<'a>(
    definitions: &'a Definitions,
    total: usize,
    shares: Vec<Inferred>,
    inferred: &mut Inferred,
) -> FactTable<'a>
    requires { All (λ it. All (Describes definitions.now.items total) it.facts) shares }
    ensures table { IsFor definitions.now.items total result }
    ensures facts { inferred.new.facts ≡ inferred.old.facts }
{
    let mut table = FactTable::new(definitions.items(), total);
    for share in shares {
        let Inferred {
            facts,
            may_be_endless,
            mut errors,
        } = share;
        table.insert_all(facts);
        inferred.may_be_endless |= may_be_endless;
        inferred.errors.append(&mut errors);
    }
    table
}

/// Each type comes after those that it mentions, where it can.
fn start(
    definitions: &Definitions,
    withheld: &marker::Withheld,
    types: &[&Declared<'_>],
    cut: Cut,
) -> Inferred
    requires cut { cut.end ≤ length types.now }
    requires types { HaveItems definitions.now.items types.now }
    ensures { All (Describes definitions.now.items (length types.now)) result.facts }
{
    let order = in_dependency_order(definitions.items(), types, cut.start(), cut.end());
    let (mut table, mut errors) = (FactTable::new(definitions.items(), types.len()), Vec::new());
    for &index in &order {
        if let Err(error) = start_one(definitions, withheld, types, index, &mut table) {
            let entry = types[index];
            errors.push(Diagnostic::new(entry.file, entry.item.span(), error));
        }
    }
    Inferred {
        facts: table.into_all(),
        may_be_endless: may_be_endless(definitions.items(), &super::ids_at(types, &order)),
        errors,
    }
}

fn start_one(
    definitions: &Definitions,
    withheld: &marker::Withheld,
    types: &[&Declared<'_>],
    index: usize,
    table: &mut FactTable<'_>,
) -> Result<(), Error>
    requires index { index < length types.now }
    requires table { IsFor definitions.now.items (length types.now) table.old }
    ensures { IsFor table.old.items.now table.old.total table.new }
{
    let entry = types[index];
    let item = flawless_type(definitions, entry.path.id())?;
    table.insert(best_facts(definitions, withheld, item, index));
    Ok(())
}

/// Closing the items asks the first two as well, but comes later.
fn flawless_type(definitions: &Definitions, id: base::ItemId) -> Result<&Item, Error>
    ensures {
        IfOk result (λ it.
          HasData definitions.now.items it.now.path.id
          × (item_at definitions.now.items it.now.path.id ≡ Some it.now)
          × IsFlawless definitions.now.items it.now)
    }
{
    let items = definitions.items();
    if !items.has(id, types::Sort::Data) {
        return Err(Error::DanglingMention);
    }
    let item = data_item(items, id);
    if !items.knows_types(item) {
        return Err(Error::DanglingMention);
    }
    check_arities(definitions, item)?;
    Ok(item)
}

fn best_facts(
    definitions: &Definitions,
    withheld: &marker::Withheld,
    item: &Item,
    index: usize,
) -> Facts
    requires { IsFlawless definitions.now.items item.now }
    ensures is { (result.id ≡ item.now.path.id) × (result.index ≡ index) }
    ensures about { IsAbout item.now result }
{
    Facts {
        id: item.id(),
        index,
        lifetimes: item.generics().lifetimes().len(),
        parameters: item.generics().parameters().len(),
        types: item.table().len(),
        variances: vec![None; slot_count(item)],
        outlives: bounds_in(item).to_vec(),
        drop_uses: definition_in(item).drop_uses().to_vec(),
        markers: marker::best_rules(definitions, withheld, item),
        contents: Contents::empty(),
        ghost_parameters: definition_in(item).ghost_parameters().to_vec(),
    }
}

/// Says whether the answers have settled.
fn run_rounds(
    pool: &Pool,
    definitions: &Definitions,
    table: &mut FactTable<'_>,
    size: usize,
) -> bool
    requires given { table.old.items.now ≡ definitions.now.items }
    requires traits { HasTraits definitions.now.items }
    ensures { IsFor table.old.items.now table.old.total table.new }
{
    for _ in 0..MAX_PARALLEL_ROUNDS {
        if run_round(pool, definitions, table, size) {
            return true;
        }
    }
    false
}

fn run_round(pool: &Pool, definitions: &Definitions, table: &mut FactTable<'_>, size: usize) -> bool
    requires given { table.old.items.now ≡ definitions.now.items }
    requires traits { HasTraits definitions.now.items }
    ensures { IsFor table.old.items.now table.old.total table.new }
{
    let lowered = settle_all(pool, definitions, table, size);
    let (is_alone, mut has_changed) = (lowered.len() == 1, false);
    for share in lowered {
        has_changed |= !share.is_empty();
        table.insert_all(share);
    }
    is_alone || !has_changed
}

fn settle_all(
    pool: &Pool,
    definitions: &Definitions,
    earlier: &FactTable<'_>,
    size: usize,
) -> Vec<Vec<Facts>>
    requires given { earlier.now.items.now ≡ definitions.now.items }
    requires traits { HasTraits definitions.now.items }
    ensures {
        All (λ it. All (Describes earlier.now.items.now earlier.now.total) it) result
    }
{
    pool.map(
        &cuts(earlier.all().len(), size),
        |cut|
            requires {
                (cut.now.end ≤ length earlier.now.all)
                × HasTraits definitions.now.items
                × (earlier.now.items.now ≡ definitions.now.items)
            }
            ensures {
                All (Describes earlier.now.items.now earlier.now.total) result
            }
        { settle(definitions, earlier, *cut) },
    )
}

/// Gives those that changed.
fn settle(definitions: &Definitions, earlier: &FactTable<'_>, cut: Cut) -> Vec<Facts>
    requires earlier { earlier.now.items.now ≡ definitions.now.items }
    requires cut { cut.end ≤ length earlier.now.all }
    requires traits { HasTraits definitions.now.items }
    ensures { All (Describes earlier.now.items.now earlier.now.total) result }
{
    let mut lowered = FactTable::new(definitions.items(), earlier.total);
    let mut turns = Turns::new(cut);
    while lower_all(definitions, earlier, cut, &mut turns, &mut lowered) {}
    lowered.into_all()
}

/// A type's answers follow from those of the types that it or its witnesses' impls name, so it skips its
/// turn unless one of them has changed since its last.
#[derive(Drop)]
struct Turns {
    taken: usize,
    in_a_pass: usize,
    /// The turn in which each type last changed.
    changes: HashMap<ItemId, usize>,
}

impl Turns {
    fn new(cut: Cut) -> Self {
        Turns {
            taken: 0,
            in_a_pass: cut.end().saturating_sub(cut.start()),
            changes: HashMap::new(),
        }
    }

    /// Starts the type's turn, and says whether it may change.
    fn start(&mut self, items: &Items, table: &Table) -> bool {
        self.taken = self.taken.saturating_add(1);
        if self.taken <= self.in_a_pass {
            return true;
        }
        let last = self.taken - self.in_a_pass;
        for index in 0..table.len() {
            if let Head::Impl(id) = table.head_at(Ty::from_index(index))
                && let Some(witness) = items.find(id)
                && self.names_changed(witness.table(), last)
            {
                return true;
            }
        }
        self.names_changed(table, last)
    }

    fn names_changed(&self, table: &Table, last: usize) -> bool {
        for index in 0..table.len() {
            if let Head::Named(id) = table.head_at(Ty::from_index(index))
                && matches!(self.changes.get(&id), Some(&turn) if turn >= last)
            {
                return true;
            }
        }
        false
    }

    fn note_change(&mut self, id: ItemId) {
        self.changes.insert(id, self.taken);
    }
}

fn lower_all(
    definitions: &Definitions,
    earlier: &FactTable<'_>,
    cut: Cut,
    turns: &mut Turns,
    lowered: &mut FactTable<'_>,
) -> bool
    requires earlier { earlier.now.items.now ≡ definitions.now.items }
    requires cut { cut.end ≤ length earlier.now.all }
    requires lowered { IsFor definitions.now.items earlier.now.total lowered.old }
    requires traits { HasTraits definitions.now.items }
    ensures { IsFor lowered.old.items.now lowered.old.total lowered.new }
{
    let mut has_changed = false;
    for position in cut.start()..cut.end() {
        let first = &earlier.all()[position];
        let item = subject_of(definitions.items(), earlier.total, first);
        if turns.start(definitions.items(), item.table())
            && lower_one(definitions, earlier, first, lowered)
        {
            turns.note_change(first.id);
            has_changed = true;
        }
    }
    has_changed
}

fn lower_one(
    definitions: &Definitions,
    earlier: &FactTable<'_>,
    first: &Facts,
    lowered: &mut FactTable<'_>,
) -> bool
    requires earlier { earlier.now.items.now ≡ definitions.now.items }
    requires first { Describes definitions.now.items earlier.now.total first.now }
    requires lowered { IsFor definitions.now.items earlier.now.total lowered.old }
    requires traits { HasTraits definitions.now.items }
    ensures { IsFor lowered.old.items.now lowered.old.total lowered.new }
{
    let Some(facts) = changed(definitions, earlier, first, lowered) else {
        return false;
    };
    lowered.insert(facts);
    true
}

fn changed<'a>(
    definitions: &Definitions,
    earlier: &'a FactTable<'a>,
    first: &Facts,
    lowered: &'a FactTable<'a>,
) -> Option<Facts>
    requires earlier { earlier.now.items.now ≡ definitions.now.items }
    requires first { Describes definitions.now.items earlier.now.total first.now }
    requires lowered { IsFor definitions.now.items earlier.now.total lowered.now }
    requires traits { HasTraits definitions.now.items }
    ensures { IfSome result (Describes definitions.now.items earlier.now.total) }
{
    let known = Known { earlier, lowered };
    match lowered.get(first.id) {
        Some(latest) => lower(definitions, &known, latest),
        None => lower(definitions, &known, first),
    }
}

fn lower(definitions: &Definitions, known: &Known<'_>, before: &Facts) -> Option<Facts>
    requires known { IsOf definitions.now.items known.now }
    requires before { Describes definitions.now.items known.now.earlier.now.total before.now }
    requires traits { HasTraits definitions.now.items }
    ensures { IfSome result (Describes definitions.now.items known.now.earlier.now.total) }
{
    let item = subject_of(definitions.items(), known.earlier.total, before);
    let facts = next_facts(definitions, known, item, before);
    if facts == *before {
        return None;
    }
    Some(facts)
}

fn next_facts(definitions: &Definitions, known: &Known<'_>, item: &Item, before: &Facts) -> Facts
    requires known { IsOf definitions.now.items known.now }
    requires item { IsFlawless definitions.now.items item.now }
    requires about { IsAbout item.now before.now }
    requires traits { HasTraits definitions.now.items }
    ensures { AreAlike before.now result }
{
    let items = definitions.items();
    Facts {
        id: before.id,
        index: before.index,
        lifetimes: before.lifetimes,
        parameters: before.parameters,
        types: before.types,
        variances: variance::variances_of(items, known, item),
        outlives: outlives::outlives_of(items, known, item, &before.outlives),
        drop_uses: drop_use::uses_of(items, known, item, &before.drop_uses),
        markers: marker::rules_of(definitions, known, item, &before.markers),
        contents: contents::contents_of(items, known, item),
        ghost_parameters: ghosts::parameters_of(items, known, item),
    }
}
