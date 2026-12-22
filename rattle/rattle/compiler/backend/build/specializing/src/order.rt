// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An order that doesn't depend on the threads.

ghost { from Rattle.specializing.specs.Internal.Kinds use AreAmong, HasKey, unranked };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleTables.Table use IsIn };
ghost { from std.List use Permᴰ as IsPermutation };

use crate::share::Entry;
use crate::worker::Made;
use base::ItemId;
use codegen::Named;
use mir::PackedDeclaration;
use object::Symbol;
use std::collections::HashMap;

/// Puts each function just after its first caller, whichever thread made it.
pub(crate) fn arrange(roots: &[ItemId], made: &mut Vec<Made>)
    ensures { IsPermutation made.old made.new }
{
    let ranks = ranks(roots, made.as_slice());
    let mut ranked = with_ranks(std::mem::take(made), &ranks);
    ranked.sort_by_key(|it| it.0);
    *made = without_ranks(ranked);
}

fn with_ranks(made: Vec<Made>, ranks: &HashMap<u64, usize>) -> Vec<(usize, Made)>
    requires { (it : _) → IsIn it made → HasKey ranks.now it.shown.id }
    ensures { unranked result ≡ made }
{
    let mut ranked = Vec::with_capacity(made.len());
    for it in made {
        ranked.push((rank_of(ranks, &it), it));
    }
    ranked
}

fn without_ranks(ranked: Vec<(usize, Made)>) -> Vec<Made>
    ensures { result ≡ unranked ranked }
{
    let mut made = Vec::with_capacity(ranked.len());
    for it in ranked {
        made.push(it.1);
    }
    made
}

fn rank_of(ranks: &HashMap<u64, usize>, made: &Made) -> usize
    requires { HasKey ranks.now made.now.shown.id }
{
    *ranks.get(&made.shown.id().to_bits()).unwrap()
}

fn ranks(roots: &[ItemId], made: &[Made]) -> HashMap<u64, usize>
    ensures { (it : _) → IsIn it made.now → HasKey result it.shown.id }
{
    let (mut left, mut pending) = (HashMap::with_capacity(made.len()), Vec::new());
    'index: for it in made {
        left.insert(it.shown.id().to_bits(), it);
        pending.push(it.shown.id());
    }

    // Those that only unchanged functions call come last.
    sort(&mut pending);
    pending.extend_from_slice(roots);

    let mut ranks = HashMap::with_capacity(made.len());
    'search: while let Some(id) = pending.pop() {
        if let Some(it) = left.remove(&id.to_bits()) {
            ranks.insert(id.to_bits(), ranks.len());
            add_callees(it, &mut pending);
        }
    }
    ranks
}

fn add_callees(made: &Made, out: &mut Vec<ItemId>)
    ensures { AreAmong out.old out.new }
{
    let Some(code) = &made.code else {
        return pruning::add_function(made.shown.item().get(), out);
    };
    for relocation in code.relocations().iter().rev() {
        if let Symbol::Function(id) = relocation.target() {
            out.push(id);
        }
    }
}

pub(crate) trait Listed: Drop {
    fn key(&self) -> u64;

    fn is_same(&self, other: &Self) -> bool
        ensures { IsTrue result → self.now ≡ other.now };
}

impl Listed for Entry {
    #[total]
    fn key(&self) -> u64 {
        self.0.to_bits()
    }

    #[total]
    fn is_same(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits() && self.1.is_same(&other.1)
    }
}

impl Listed for Named<PackedDeclaration> {
    #[total]
    fn key(&self) -> u64 {
        self.id().to_bits()
    }

    #[total]
    fn is_same(&self, other: &Self) -> bool {
        self.id().to_bits() == other.id().to_bits()
            && self.name() == other.name()
            && self.item().is_same(other.item())
    }
}

/// Several threads may have listed an entry.
pub(crate) fn distinct<T: Listed>(mut entries: Vec<T>) -> Vec<T>
    ensures { AreAmong entries result }
{
    entries.sort_unstable_by_key(|it| it.key());
    without_repeats(entries)
}

fn without_repeats<T: Listed>(entries: Vec<T>) -> Vec<T>
    ensures { AreAmong entries result }
{
    let mut kept = Vec::with_capacity(entries.len());
    for entry in entries {
        add_unless_last(entry, &mut kept);
    }
    kept
}

fn add_unless_last<T: Listed>(entry: T, out: &mut Vec<T>)
    ensures keeps { AreAmong out.old out.new }
    ensures adds { IsIn entry out.new }
{
    if !is_last(&entry, out.as_slice()) {
        out.push(entry);
    }
}

fn is_last<T: Listed>(entry: &T, all: &[T]) -> bool
    ensures { IsTrue result → IsIn entry.now all.now }
{
    if all.len() == 0 {
        return false;
    }
    all[all.len() - 1].is_same(entry)
}

pub(crate) fn sort(ids: &mut Vec<ItemId>)
    ensures { IsPermutation ids.old ids.new }
{
    ids.sort_unstable_by_key(|id| id.to_bits());
}

pub(crate) fn sorted(mut ids: Vec<ItemId>) -> Vec<ItemId> {
    sort(&mut ids);
    ids
}
