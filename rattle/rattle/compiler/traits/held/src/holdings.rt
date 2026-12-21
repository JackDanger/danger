// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What one body says about hidden types.

use base::ItemId;
use std::collections::HashSet;
use traits::is_hidden_in;
use types::proved::Inference;
use types::{Head, Item, Items, LangItem, Table, Ty};

/// Its types are as an inference has them, so they name closures and `async` blocks by number.
#[derive(Drop)]
pub struct Holdings {
    pub(crate) item: ItemId,
    pub(crate) table: Table,
    pub(crate) holders: Vec<Holder>,
    /// Each hidden type that the body took to have a marker, with that marker.
    pub(crate) assumed: Vec<(Ty, ItemId)>,
}

#[derive(Drop)]
pub(crate) struct Holder {
    /// That of its type, inside the body.
    pub(crate) head: Head,
    /// A closure or a block has none, since no other body can name it.
    pub(crate) id: Option<ItemId>,
    /// A closure's first of `Fn`, `FnMut` and `FnOnce`.
    pub(crate) call: Option<LangItem>,
    pub(crate) types: Vec<Ty>,
}

impl Holder {
    #[total]
    fn is_same(&self, other: &Holder) -> bool {
        self.head == other.head
            && self.id == other.id
            && self.call == other.call
            && self.types == other.types
    }
}

impl Holdings {
    pub fn new(item: ItemId) -> Self {
        Holdings {
            item,
            table: Table::new(),
            holders: Vec::new(),
            assumed: Vec::new(),
        }
    }

    /// An impl assumes what the witnesses of its associated types do. This gives each type and marker.
    pub fn promised_by(items: &Items, item: &Item) -> Vec<(ItemId, ItemId)> {
        let (table, mut promised) = (item.table(), Vec::new());
        for index in 0..table.len() {
            let witness = Ty::from_index(index);
            if let Head::BuiltIn(marker) = table.head_at(witness)
                && let Some(&subject) = table.children_at(witness).first()
                && let Head::Named(id) = table.head_at(subject)
                && is_assumed(items, item, marker, Head::Named(id))
                && !promised.contains(&(id, marker))
            {
                promised.push((id, marker));
            }
        }
        promised
    }

    pub fn item(&self) -> ItemId {
        self.item
    }

    pub fn is_empty(&self) -> bool {
        self.holders.is_empty() && self.assumed.is_empty()
    }

    #[total]
    pub fn is_same(&self, other: &Holdings) -> bool {
        self.item == other.item
            && self.table == other.table
            && self.assumed == other.assumed
            && self.holders.len() == other.holders.len()
            && self
                .holders
                .iter()
                .zip(other.holders.iter())
                .all(|(a, b)| a.is_same(b))
    }

    pub fn add_block(&mut self, inference: &Inference, number: u32, held: &[Ty]) {
        let (head, types) = (Head::AsyncBlock(number), self.copy_all(inference, held));
        self.holders.push(Holder {
            head,
            id: None,
            call: None,
            types,
        });
    }

    pub fn add_hidden(&mut self, inference: &Inference, id: ItemId, held: &[Ty]) {
        let (head, types) = (Head::Named(id), self.copy_all(inference, held));
        self.holders.push(Holder {
            head,
            id: Some(id),
            call: None,
            types,
        });
    }

    pub fn add_closure(
        &mut self,
        inference: &Inference,
        number: u32,
        call: LangItem,
        captured: &[Ty],
    ) {
        let (head, types) = (Head::Closure(number), self.copy_all(inference, captured));
        self.holders.push(Holder {
            head,
            id: None,
            call: Some(call),
            types,
        });
    }

    /// The solver leaves a witness for each assumption. This gives their subjects, in order.
    pub fn add_assumed(&mut self, items: &Items, item: &Item, inference: &Inference) -> Vec<Ty> {
        let (mut subjects, mut seen) = (Vec::new(), HashSet::new());
        for index in 0..inference.count() {
            if let Some((marker, subject)) = assumption_at(items, item, inference, index)
                && seen.insert((subject, marker))
                && let Some(copy) = copy_of(inference, &mut self.table, subject)
            {
                self.assumed.push((copy, marker));
                subjects.push(subject);
            }
        }
        subjects
    }

    fn copy_all(&mut self, inference: &Inference, types: &[Ty]) -> Vec<Ty> {
        let mut copies = Vec::new();
        for &ty in types {
            copies.extend(copy_of(inference, &mut self.table, ty));
        }
        copies
    }
}

#[inline(always)]
fn assumption_at(
    items: &Items,
    item: &Item,
    inference: &Inference,
    index: u32,
) -> Option<(ItemId, Ty)> {
    let (table, witness) = (inference.table(), Ty::from_index(index));
    if table.has(witness)
        && let Head::BuiltIn(marker) = table.head_at(witness)
        && let &[subject] = table.children_at(witness)
        && is_assumed(items, item, marker, inference.head(subject))
    {
        return Some((marker, inference.resolve(subject)));
    }
    None
}

fn is_assumed(items: &Items, item: &Item, marker: ItemId, head: Head) -> bool {
    is_for_threads(items, marker) && is_hidden_in(items, item, head)
}

pub(crate) fn is_for_threads(items: &Items, trait_id: ItemId) -> bool {
    items.lang(LangItem::Send) == Some(trait_id) || items.lang(LangItem::Sync) == Some(trait_id)
}

pub(crate) fn copy_of(inference: &Inference, table: &mut Table, ty: Ty) -> Option<Ty> {
    if !inference.table().has(ty) {
        inference.note_flaw();
        return None;
    }
    Some(inference.copy_into(table, ty))
}
