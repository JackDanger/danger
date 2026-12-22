// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules for `Send` and `Sync`, as uses and as what a crate proves. A static that nobody describes has a
//! type of its own, and so a rule.

use crate::levels::levels_of;
use crate::uses::{of_type, tuple_arity};
use crate::{
    Declared, Group, Groups, Instance, Library, Plan, Use, at_levels, instances, linking,
    never_type,
};
use antt::Term;
use base::ItemId;
use quote::{quote_id, quote_index};
use statements::{list, logic, quote_bool};
use std::collections::BTreeSet;
use types::{Head, HeadRef, ItemKind, ItemRef, KindRef, LangItem, Level, ProofView};

impl<'a> Plan<'a> {
    /// The logic's `StatedRule`, if this crate knows one for the type.
    fn stated_rule(&self, id: ItemId) -> Option<Term> {
        if id == statements::never_id() {
            return Some(of_tuple("tuple_rule", id, 0));
        }
        if let Some(arity) = tuple_arity(id) {
            return Some(of_tuple("tuple_rule", id, arity));
        }
        if let Some(rule) = self.linked_rule(id) {
            return Some(rule);
        }

        self.summaries().marker_rule(id)?;
        if self.is_own(id) && self.is_unstated(id) {
            return None;
        }
        Some(of_type(self.items().find(id)?, "threads-rule"))
    }

    pub fn has_rule(&self, ty: ItemId) -> bool {
        self.stated_rule(ty).is_some()
    }

    /// A list of its one `marker_rule`.
    pub fn rule_uses(&self, ty: ItemId, levels: &[Level]) -> Option<Term> {
        let rule = at_levels(self.stated_rule(ty)?, levels);
        Some(list(vec![logic("rule_use").apply(rule)]))
    }

    /// The logic's `Use`, for a type that another crate hides or defines.
    pub(crate) fn hidden_rule(&self, ty: ItemId) -> Option<Term> {
        if self.is_unstated(ty) || self.is_defined_elsewhere(ty) {
            self.rule_use(ty)
        } else {
            None
        }
    }

    pub(crate) fn rule_use(&self, ty: ItemId) -> Option<Term> {
        Some(logic("rule_use").apply(self.stated_rule(ty)?))
    }

    pub(crate) fn add_rule(&self, ty: ItemId, number: u64, levels: &[Level], groups: &mut Groups) {
        if let Some(uses) = self.rule_uses(ty, levels) {
            groups.push((Group::Rule(ty, number), uses));
        }
    }

    /// Whether one of the crate's declarations has a rule to prove.
    pub fn owes_rule(&self, id: ItemId) -> bool {
        self.read_only(id).is_some()
            || self.has_cells(id)
            || self.has_rule(id) && self.ownership(id).is_some()
    }

    /// The rules of all the types that a declaration leads to. With no instance, they are at any levels.
    pub fn rules_beside(&self, id: ItemId, linked: Option<Instance>) -> Groups {
        let uses = self.static_uses(id);
        let mut groups = self.groups(&uses);
        for (it, _) in &uses {
            if let Use::Rule(hidden) = *it {
                self.add_rule(hidden, 0, &[], &mut groups);
            }
        }
        // An `impl Owns` may hold an `Option` that no field has.
        if self.with_rule_goal(id).is_some()
            && let Some(option) = self.items().lang(LangItem::Option)
        {
            groups.append(&mut self.groups(&self.static_uses(option)));
        }
        if let Some(item) = self.closed().find(id)
            && item.types().iter().any(|ty| ty.head() == Head::Never)
        {
            self.add_rule(statements::never_id(), 0, &[], &mut groups);
        }
        groups.append(&mut self.meanings(&self.asked_beside(id), linked));

        let (mut rules, mut seen) = (Vec::new(), BTreeSet::new());
        for (group, uses) in groups {
            if matches!(group, Group::Rule(..)) && seen.insert(group) {
                rules.push((group, uses));
            }
        }
        rules
    }

    /// The uses that its goal takes its rules from. Only a type's fields say which ones they need.
    fn relied_on(&self, id: ItemId) -> Term {
        let mut lists = Vec::new();
        if self.has_cells(id) || self.with_rule_goal(id).is_some() {
            for (_, uses) in self.rules_beside(id, None) {
                lists.push(uses);
            }
            if self.level_count(id) > 0 {
                lists.extend(self.rule_uses(id, &[]));
            }
        } else if let Some(item) = self.closed().find(id) {
            lists = self.rules_of_fields(item);
        }
        linking("joined").apply(list(lists))
    }

    /// In a type with further levels, ids don't compute, so each rule has its declaration's id for a key.
    fn rules_of_fields(&self, item: ItemRef<'a>) -> Vec<Term> {
        let mut held = Vec::new();
        for ty in item.types() {
            held.push(match &ty.head_ref() {
                HeadRef::Named(it) if self.closure(it.id()).is_some() => (it.id(), Vec::new()),
                HeadRef::Named(it) => (it.id(), levels_of(ty)),
                HeadRef::Plain(Head::Tuple) if ty.children().len() > 0 => {
                    (statements::tuple_id(ty.children().len()), Vec::new())
                }
                HeadRef::Plain(Head::Never) => (statements::never_id(), Vec::new()),
                _ => continue,
            });
        }
        for id in crate::mentions::inner_to(item).0 {
            if self.level_count(id) == 0 {
                held.push((id, Vec::new()));
            }
        }

        let (mut lists, mut seen) = (Vec::new(), BTreeSet::new());
        for (id, levels) in held {
            if (seen.insert(id) || !levels.is_empty())
                && let Some(uses) = self.rule_uses(id, &levels)
            {
                lists.push(if self.level_count(item.id()) > 0 {
                    instances("each_locally").apply(quote_id(id)).apply(uses)
                } else {
                    uses
                });
            }
        }
        lists
    }

    /// The type, if it has an `impl Owns`.
    fn with_rule_goal(&self, id: ItemId) -> Option<ItemRef<'a>> {
        let item = self.closed().find(id)?;
        match item.get().kind() {
            ItemKind::Type(it) if it.proof_view() == ProofView::Custom => Some(item),
            _ => None,
        }
    }

    /// The logic's `TypeRule` for a type.
    pub fn type_rule(&self, ty: ItemId) -> Option<Term> {
        if let Some((rule, _)) = self.future_rule(ty) {
            return Some(rule);
        }
        Some(
            linking("rule_item")
                .apply(self.ownership(ty)?)
                .apply(self.stated_rule(ty)?)
                .apply(self.relied_on(ty)),
        )
    }

    /// The same for any declaration.
    pub fn declared_rule(&self, it: &Declared) -> Option<Term> {
        if self.read_only(it.id()).is_some() {
            Some(linking("read_only_rule").apply(it.mir()))
        } else if self.has_cells(it.id()) {
            Some(self.with_cells("cells_rule", it))
        } else {
            self.type_rule(it.id())
        }
    }

    /// The logic's `ProvedRule`.
    pub fn proved_rule(&self, it: &Declared) -> Option<Term> {
        let id = it.id();
        if self.read_only(id).is_some() {
            return Some(linking("proved_read_only_rule").apply(it.mir()));
        }
        if self.has_cells(id) {
            let passes = Term::lambda("_", linking("refl"));
            return Some(self.with_cells("proved_cells_rule", it).apply(passes));
        }

        if let Some((rule, proof)) = self.future_rule(id) {
            return Some(linking("rule_by_goal").apply(rule).apply(proof));
        }

        let rule = self.type_rule(id)?;
        if let Some(proof) = self.linked_rule_proof(id) {
            return Some(linking("rule_by_goal").apply(rule).apply(proof));
        }
        if let Some(item) = self.with_rule_goal(id) {
            let proof = Library::Theorems.cite(self.krate(), &statements::rule_goal(item));
            return Some(linking("rule_by_goal").apply(rule).apply(proof));
        }

        let passes = Term::lambda("_", Term::lambda("_", linking("refl")));
        Some(
            linking("rule_by_fields")
                .apply(self.data_type(id)?.apply(logic("no_layout")))
                .apply(self.stated_rule(id)?)
                .apply(self.relied_on(id))
                .apply(quote_bool(self.level_count(id) > 0))
                .apply(passes),
        )
    }

    fn future_rule(&self, id: ItemId) -> Option<(Term, Term)> {
        match self.closed().find(id)?.kind() {
            KindRef::Type(ty) => statements::future_rule(self.summaries(), ty),
            _ => None,
        }
    }

    fn with_cells(&self, head: &str, it: &Declared) -> Term {
        linking(head)
            .apply(self.cells(it))
            .apply(self.relied_on(it.id()))
    }

    /// The logic's `DataType`, given its MIR.
    fn data_type(&self, id: ItemId) -> Option<Term> {
        if id == statements::never_id() {
            return Some(never_type());
        }
        match tuple_arity(id) {
            Some(arity) => Some(of_tuple("tuple_type", id, arity)),
            None => Some(of_type(self.items().find(id)?, "type")),
        }
    }
}

fn of_tuple(head: &str, id: ItemId, arity: u32) -> Term {
    linking(head).apply(quote_id(id)).apply(quote_index(arity))
}
