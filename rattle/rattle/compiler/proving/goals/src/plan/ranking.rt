// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each function uses, and its rank in a cycle.

use crate::plan::{Added, Caller, Declared, Kind, Plan, Planned};
use crate::{Reach, Use, cycles, mentions};
use antt::Term;
use base::{ItemId, Name};
use std::collections::{BTreeMap, BTreeSet};
use types::{ItemKind, LangItem, Table};

impl<'a> Plan<'a> {
    pub fn finish(&mut self) {
        let planned: Vec<Planned> = self.added.iter().map(|it| self.with_uses(it)).collect();
        self.own_opaque = self.find_own_opaque(&planned);

        // An `async fn`'s four functions are proved with one table, so they agree on a word's size.
        let mut wide = BTreeSet::new();
        for function in &planned {
            if function.of_the_host.has_wide_word
                && let Some(ty) = self.opaque_id_of(function.id)
            {
                wide.insert(ty);
            }
        }

        let mut calls = BTreeMap::new();
        for mut function in planned {
            if matches!(self.opaque_id_of(function.id), Some(ty) if wide.contains(&ty)) {
                function.of_the_host.has_wide_word = true;
            }
            calls.insert(function.id, ranked_callees(function.uses()));
            self.functions.insert(function.id, function);
        }
        self.break_inherited_cycles(&mut calls);
        for cycle in cycles::in_order(&calls) {
            self.rank_cycle(&BTreeSet::from_iter(cycle));
        }
    }

    /// A function that passes on an impl may call its methods, through whatever it passes the impl to.
    fn with_uses(&self, function: &Added) -> Planned {
        // A destructor has to end, even if its accessor needn't.
        let is_accessor = function
            .mentions
            .iter()
            .any(|it| self.is_destroy(*it) || self.is_lend(*it));
        let reach = match self.callee(function.id) {
            Some(own) if own.may_be_total() && !own.offers().is_empty() => Reach::Lower,
            _ if is_accessor => Reach::Lower,
            _ => Reach::Partial,
        };
        let mut named = function.mentions.clone();
        // A thread local starts with a hidden `None`, which its accessor's proof has to own.
        if is_accessor
            && let Some(option) = self.items.lang(LangItem::Option)
        {
            named.push(option);
        }
        let mut reached = self.without_unassumed(function.id, self.reached_from(named));
        for id in &function.tables {
            if !reached.contains(id) {
                reached.push(*id);
            }
        }
        let may_start_in_debt =
            matches!(self.callee(function.id), Some(own) if own.summary.binds_account());
        let has_lock = may_start_in_debt
            || self.takes_and_drops(&reached)
            || reached.iter().any(|id| self.is_a_release(*id))
            || reached.iter().any(|id| self.is_changing_closure(*id));
        let thread_locals = self.own_thread_locals(&reached);
        let mut of_the_host = function.of_the_host.clone();
        of_the_host.has_wide_word |= reached
            .iter()
            .any(|id| self.with_negative_words.contains(id));

        let mut planned = Planned {
            id: function.id,
            krate: Name::new(self.krate),
            name: function.name.clone(),
            is_second: false,
            asked: self.find_asked(function.id, &function.with_levels, &reached),
            reached,
            idle_impls: function.idle_impls.clone(),
            caller: Caller {
                reach,
                has_lock,
                cycle: None,
                below_inherited: None,
            },
            uses: Vec::new(),
            thread_locals,
            rank: 0,
            of_the_host,
        };
        planned.uses = without_terms(&self.uses_with_terms(&planned));
        planned
    }

    fn own_thread_locals(&self, reached: &[ItemId]) -> Vec<Declared> {
        let mut all = Vec::new();
        for id in reached {
            if let Some(entry) = self.declared.get(id)
                && entry.kind == Kind::ThreadLocal
                && self.is_own(*id)
            {
                all.push(entry.declared.clone());
            }
        }
        all
    }

    pub(crate) fn reached_from(&self, mut pending: Vec<ItemId>) -> Vec<ItemId> {
        let (mut reached, mut seen, mut owned) = (Vec::new(), BTreeSet::new(), Vec::new());
        pending.reverse();

        while !pending.is_empty() || !owned.is_empty() {
            let Some(id) = pending.pop() else {
                pending.append(&mut owned);
                continue;
            };
            if seen.insert(id) {
                reached.push(id);
                if let Some(entry) = self.declared.get(&id) {
                    pending.extend_from_slice(&entry.mentions);
                }
                let Some(item) = self.items.find(id) else {
                    continue;
                };
                if is_its_fields(item)
                    || self.markers.contains_key(&id)
                    || self.closure(id).is_some()
                {
                    add_field_types(item.table(), &mut pending);
                    if let Some(closed) = self.closed.find(id) {
                        let (mut types, mut impls) = mentions::inner_to(closed);
                        pending.append(&mut types);
                        // A copy goes through fields that only the impls' MIR gives.
                        if self.markers.contains_key(&id) {
                            pending.append(&mut impls);
                        }
                    }
                } else if let ItemKind::Type(definition) = item.kind()
                    && definition.proof_view() == types::ProofView::Custom
                {
                    add_field_types(item.table(), &mut owned);
                }
            }
        }
        reached
    }

    /// The functions that the cycle calls have their ranks already. Other crates' have no rank here.
    fn rank_cycle(&mut self, cycle: &BTreeSet<ItemId>) {
        let (mut rank, mut is_recursive) = (0u32, false);
        for function in cycle.iter().filter_map(|id| self.functions.get(id)) {
            for id in &ranked_callees(function.uses()) {
                if cycle.contains(id) {
                    is_recursive = true;
                } else if let Some(callee) = self.functions.get(id) {
                    rank = rank.max(callee.rank.saturating_add(1));
                }
            }
        }

        let first = if is_recursive {
            cycle.iter().next().copied()
        } else {
            None
        };
        for id in cycle {
            if let Some(function) = self.functions.get_mut(id) {
                function.rank = rank;
                function.caller.cycle = first;
            }
        }
        if is_recursive {
            for id in cycle {
                self.find_uses_again(*id);
            }
        }
    }

    /// Its calls within its cycle have another reach, now that the cycle is known.
    fn find_uses_again(&mut self, id: ItemId) {
        if let Some(mut function) = self.functions.get(&id).cloned() {
            function.uses = without_terms(&self.uses_with_terms(&function));
            self.functions.insert(id, function);
        }
    }
}

pub(super) fn without_terms(uses: &[(Use, Term)]) -> Vec<Use> {
    uses.iter().map(|it| it.0).collect()
}

pub(super) fn is_its_fields(item: &types::Item) -> bool {
    matches!(item.kind(), types::ItemKind::Type(it) if it.proof_view() != types::ProofView::Custom)
}

/// A proof that opens a type describes each field, and a type is `Copy` or `Sync` only if its fields are.
/// An `impl Owns` may also say what it owns through them.
fn add_field_types(table: &Table, found: &mut Vec<ItemId>) {
    for index in 0..table.len() {
        let ty = types::Ty::from_index(index);
        match table.head_at(ty) {
            types::Head::Named(field) => found.push(field),
            types::Head::Tuple => found.push(statements::tuple_id(table.children_at(ty).len())),
            _ => {}
        }
    }
}

pub(super) fn ranked_callees(uses: &[Use]) -> Vec<ItemId> {
    let mut callees = Vec::new();
    for it in uses {
        if let Use::Calls(id, _, Reach::Lower, _) = *it {
            callees.push(id);
        }
    }
    callees
}
