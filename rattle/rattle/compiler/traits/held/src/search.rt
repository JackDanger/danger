// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Following a marker through all that some types of one body hold.
//!
//! The solver does most of it. Each witness that it takes on trust is then read back, and leads to more
//! types or to a condition.

ghost { from Rattle.held.specs.Verdicts use arguments_needed };
ghost { from Rattle.types.specs.Arity use Cover, parameters_in };
ghost { from RattleLemmas.Options use IfSome };

mod lifetimes;

use crate::conditions::Conditions;
use crate::holdings::{Holder, Holdings, is_for_threads};
use crate::rules::{Crate, Lack, Reason, Verdict};
use crate::types_in::TypesIn;
use crate::verdicts::{Key, Verdicts};
use base::checked::to_u32;
use base::{ItemId, SmallVec};
use limits::{MAX_MARKER_CONDITION_NODES, MAX_MARKER_CONDITION_PARTS, MAX_MARKER_CONDITIONS};
use std::collections::{HashMap, HashSet};
use std::mem::replace;
use std::sync::Arc;
use traits::{Trust, is_hidden_in};
use types::{Head, Item, ItemKind, Items, LangItem, Parameter, Table, Ty};
use walk::Preorder;

#[derive(Drop)]
pub(crate) struct Search<'a> {
    items: &'a Items,
    item: &'a Item,
    holdings: &'a Holdings,
    holders: HashMap<Head, &'a Holder>,
    /// The other hidden types' verdicts so far.
    verdicts: &'a Verdicts,
    types: TypesIn<'a>,
    parameters: Vec<Ty>,
    pending: Vec<(Ty, ItemId)>,
    /// The closures and blocks whose contents have been added, each for a trait.
    opened: HashSet<(Head, ItemId)>,
    seen: HashSet<Ty>,
    conditions: Vec<(Ty, ItemId)>,
    /// The same, as a caller reads them.
    stated: Conditions,
    /// How many parameters those may name.
    stated_count: usize,
    /// The verdicts that it has read.
    pub(crate) read: Vec<Key>,
    ghost covers: { Cover holdings.now.table parameters },
    ghost are_few: { parameters_in stated.table ≤ stated_count },
}

impl<'a> Search<'a> {
    /// A caller has this many `arguments` for the conditions.
    pub fn new(
        krate: &Crate<'a>,
        holdings: &'a Holdings,
        verdicts: &'a Verdicts,
        trust: Trust,
        arguments: usize,
    ) -> Option<Self>
        ensures { IfSome result λ it. it.stated_count ≤ arguments }
    {
        let mut types = TypesIn::new(krate.items, krate.impls, holdings.item, trust)?;
        let item = krate.items.find(holdings.item)?;
        let (parameters, mut holders) = (
            parameters_of(&mut types, &holdings.table),
            HashMap::new(),
        );
        for holder in &holdings.holders {
            holders.insert(holder.head, holder);
        }
        Some(Search {
            items: krate.items,
            item,
            holdings,
            holders,
            verdicts,
            types,
            parameters,
            pending: Vec::new(),
            opened: HashSet::new(),
            seen: HashSet::new(),
            conditions: Vec::new(),
            stated: Conditions::none(),
            stated_count: arguments.min(item.generics().parameters().len()),
            read: Vec::new(),
        })
    }

    /// The types are in the holdings' table. After any verdict but `Holds`, the search is spent.
    pub fn decide(&mut self, types: &[Ty], marker: ItemId) -> Verdict
        ensures { arguments_needed result ≤ self.old.stated_count }
    {
        if self.add_all(types, marker).is_none() {
            return Verdict::Undecided;
        }
        while let Some((ty, needed)) = self.pending.pop() {
            if let Some(verdict) = self.refute(ty, needed) {
                return verdict;
            }
        }
        if self.types.has_failed() {
            return Verdict::Undecided;
        }
        self.conditions.clear();
        Verdict::Holds(replace(&mut self.stated, Conditions::none()))
    }

    fn add_all(&mut self, types: &[Ty], needed: ItemId) -> Option<()>
        ensures { self.new.stated_count ≡ self.old.stated_count }
    {
        let own = self
            .types
            .instantiate(&self.holdings.table, types, &self.parameters)?;
        for &ty in own.iter().rev() {
            self.pending.push((ty, needed));
        }
        Some(())
    }

    /// It is `None` if the type has the trait, given all that is pending.
    fn refute(&mut self, ty: Ty, needed: ItemId) -> Option<Verdict>
        ensures same { self.new.stated_count ≡ self.old.stated_count }
        ensures refuted { IfSome result λ it. arguments_needed it ≡ 0 }
    {
        let Some(whole) = self.types.witness(needed, ty) else {
            return Some(self.lack(ty, needed, Reason::Unimplemented));
        };
        let mut witnesses = vec![whole];
        while let Some(witness) = witnesses.pop() {
            if !self.seen.insert(self.types.resolve(witness)) {
                continue;
            }
            if !self.holds_at_any_lifetime(witness) {
                return Some(self.lack(ty, needed, Reason::Lifetimes));
            }
            self.add_premises(witness, &mut witnesses);
            if let Head::BuiltIn(trait_id) = self.types.head(witness)
                && let Some(verdict) = self.follow(witness, trait_id)
            {
                return Some(verdict);
            }
        }
        None
    }

    /// The witnesses that this one rests on.
    fn add_premises(&self, witness: Ty, premises: &mut Vec<Ty>) {
        let (head, children) = (self.types.head(witness), self.types.children(witness));
        for (index, &child) in children.iter().enumerate() {
            let is_premise = match head {
                Head::BuiltIn(_) => index > 0,
                Head::Impl(id) =>
                    matches!(self.items.find(id), Some(it) if is_condition(self.items, it, index)),
                _ => false,
            };
            if is_premise {
                premises.push(child);
            }
        }
    }

    fn follow(&mut self, witness: Ty, trait_id: ItemId) -> Option<Verdict>
        ensures same { self.new.stated_count ≡ self.old.stated_count }
        ensures refuted { IfSome result λ it. arguments_needed it ≡ 0 }
    {
        let subject = *self.types.children(witness).first()?;
        let head = self.types.head(subject);
        let is_followed = match head {
            Head::Closure(_) | Head::AsyncBlock(_) => self.open(head, trait_id).is_some(),
            _ if !is_for_threads(self.items, trait_id) => true,
            Head::Parameter(_) | Head::Part(_) => self.add_condition(subject, trait_id),
            Head::Named(id) if is_hidden_in(self.items, self.item, head) => {
                return self.apply_rule(subject, id, trait_id);
            }
            _ => true,
        };
        if is_followed {
            None
        } else {
            Some(self.lack(subject, trait_id, Reason::Unimplemented))
        }
    }

    fn open(&mut self, head: Head, trait_id: ItemId) -> Option<()>
        ensures { self.new.stated_count ≡ self.old.stated_count }
    {
        let holder = *self.holders.get(&head)?;
        match (self.items.find(trait_id)?.lang()?, holder.call) {
            (LangItem::FnOnce | LangItem::Future, _)
            | (LangItem::FnMut, Some(LangItem::Fn | LangItem::FnMut))
            | (LangItem::Fn, Some(LangItem::Fn)) => Some(()),
            (LangItem::Fn | LangItem::FnMut, _) => None,
            _ if self.opened.contains(&(head, trait_id)) => Some(()),
            _ => {
                self.opened.insert((head, trait_id));
                self.add_all(&holder.types, trait_id)
            }
        }
    }

    /// A type with no verdict yet counts as having the marker.
    fn apply_rule(&mut self, subject: Ty, hidden: ItemId, marker: ItemId) -> Option<Verdict>
        ensures same { self.new.stated_count ≡ self.old.stated_count }
        ensures refuted { IfSome result λ it. arguments_needed it ≡ 0 }
    {
        let arguments = SmallVec::from_slice(self.types.children(subject));
        let key = (hidden, marker, arguments.len());
        self.read.push(key);
        let conditions = match self.verdicts.get(key)? {
            Verdict::Holds(conditions) => conditions,
            Verdict::Lacks(lack) => return Some(Verdict::Lacks(lack.clone())),
            Verdict::Unchecked => return Some(Verdict::Unchecked),
            Verdict::Undecided => return Some(Verdict::Undecided),
        };
        let Some(own) = self.types.instantiate(
            &conditions.table,
            &conditions.subjects(),
            arguments.as_slice(),
        )
        else {
            return Some(Verdict::Undecided);
        };
        for (&ty, condition) in own.iter().zip(conditions.all.iter()) {
            self.pending.push((ty, condition.1));
        }
        None
    }

    /// Whether it is small, and has no closure or block. Those are numbered in their body.
    fn can_be_stated(&self, subject: Ty) -> bool {
        let (mut walk, mut parts_left) = (Preorder::new(subject), MAX_MARKER_CONDITION_PARTS);
        for _ in 0..MAX_MARKER_CONDITION_NODES {
            let Some(part) = walk.next() else {
                return true;
            };
            match self.types.head(part) {
                Head::Closure(_) | Head::AsyncBlock(_) => return false,
                Head::Part(_) if parts_left == 0 => return false,
                Head::Part(_) => parts_left -= 1,
                _ => {}
            }
            walk.enter(self.types.children(part));
        }
        false
    }

    fn add_condition(&mut self, subject: Ty, marker: ItemId) -> bool
        ensures { self.new.stated_count ≡ self.old.stated_count }
    {
        if !self.can_be_stated(subject) {
            return false;
        }
        for &(ty, needed) in &self.conditions {
            if needed == marker && self.types.are_equal(ty, subject) {
                return true;
            }
        }
        self.conditions.push((subject, marker));
        self.state(subject, marker) && self.conditions.len() <= MAX_MARKER_CONDITIONS
    }

    /// It fails on a type that a `dyn` hides, which is a parameter only in its body.
    fn state(&mut self, subject: Ty, marker: ItemId) -> bool
        ensures { self.new.stated_count ≡ self.old.stated_count }
    {
        let mut stated = replace(&mut self.stated, Conditions::none());
        let Some(copy) = self.types.copy_into(&mut stated.table, subject) else {
            return false;
        };
        if stated.table.parameters_needed() > self.stated_count {
            return false;
        }
        stated.all.push((copy, marker));
        self.stated = stated;
        true
    }

    fn lack(&self, lacking: Ty, needed: ItemId, reason: Reason) -> Verdict
        ensures { arguments_needed result ≡ 0 }
    {
        let (item, mut table) = (self.holdings.item, Table::new());
        match self.types.copy_into(&mut table, lacking) {
            Some(ty) if !self.types.has_failed() => Verdict::Lacks(Arc::new(Lack {
                item,
                table,
                ty,
                needed,
                reason,
            })),
            _ => Verdict::Undecided,
        }
    }
}

/// Those of the types that a `dyn` hides come after the item's own.
fn parameters_of(types: &mut TypesIn<'_>, table: &Table) -> Vec<Ty>
    ensures { Cover table.now result }
{
    let mut parameters = Vec::new();
    for index in 0..table.len() {
        if let Head::Parameter(own) = table.head_at(Ty::from_index(index)) {
            while parameters.len() <= own as usize {
                parameters.push(types.parameter(parameters.len() as u32));
            }
        }
    }
    parameters
}

/// Whether this parameter of an impl is a witness that its type doesn't have already. Nothing relies on
/// the two bounds that a dialect adds to every impl.
fn is_condition(items: &Items, item: &Item, index: usize) -> bool {
    let table = item.table();
    let (ItemKind::Impl(it), Some(&Parameter::Witness(bound))) = (
        item.kind(),
        item.generics().parameters().get(index),
    ) else {
        return false;
    };
    if !table.has(bound) || !table.has(it.self_ty()) {
        return true;
    }
    !is_implicit(items, table.head_at(bound)) && !has_parameter(table, it.self_ty(), to_u32(index))
}

/// An associated type is replaced by its value, which needn't have the witness that it came from.
fn has_parameter(table: &Table, ty: Ty, index: u32) -> bool {
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next()
        && table.has(part)
    {
        match table.head_at(part) {
            Head::Parameter(own) if own == index => return true,
            Head::Part(_) => {}
            _ => walk.enter(table.children_at(part)),
        }
    }
    false
}

fn is_implicit(items: &Items, bound: Head) -> bool {
    matches!(bound, Head::Bound { trait_id, .. }
        if items.lang(LangItem::Drop) == Some(trait_id) || items.lang(LangItem::Unconditional) == Some(trait_id))
}
