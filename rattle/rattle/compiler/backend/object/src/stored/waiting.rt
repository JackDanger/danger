// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The declarations of copies that an object has, each with the other items that it names.

ghost { from Rattle.base.specs.ItemIndex use positions };
ghost {
  from Rattle.object.specs.Waiting use
    AreApart, Extends, Opens, gathered, needs_of, static_of, waiting_of
};
ghost { from RattleLemmas.Options use ForSome };
ghost { from std.List use map };
ghost { from std.Option use map as option_map };

use super::{List, Waiting};
use crate::directory::Description;
use crate::{Kinds, Symbol, declaration_of_copy};
use base::{ItemId, ItemIndex};

/// The targets of some items.
#[derive(Drop)]
struct Gathered {
    index: ItemIndex,
    lists: Vec<Vec<ItemId>>,
    ghost in_range: { (id : ℕ) → ForSome (positions index id) (λ at. at < length lists) },
    ghost apart: { AreApart index },
}

impl Gathered {
    fn new() -> Self
        ensures { (id : ℕ) → gathered result.index result.lists id ≡ None }
    {
        Gathered {
            index: ItemIndex::new(),
            lists: Vec::new(),
        }
    }

    fn open(&mut self, id: ItemId)
        ensures {
            Opens (gathered self.old.index self.old.lists) (gathered self.new.index self.new.lists)
              id
        }
    {
        if self.index.get_or_insert(id, self.lists.len()).is_none() {
            self.lists.push(Vec::new());
        }
    }

    fn extend(&mut self, id: ItemId, targets: &[ItemId])
        ensures {
            Extends (gathered self.old.index self.old.lists)
              (gathered self.new.index self.new.lists) id targets.now
        }
    {
        if let Some(at) = self.index.get(id) {
            self.lists[at].extend_from_slice(targets);
        }
    }

    fn get(&self, id: ItemId) -> Option<&Vec<ItemId>>
        ensures { option_map (λ it. it.now) result ≡ gathered self.now.index self.now.lists id }
    {
        Some(&self.lists[self.index.get(id)?])
    }
}

pub(super) fn static_in(it: &Description) -> Option<ItemId>
    ensures { result ≡ static_of it.now.entry }
{
    let id = it.entry.item?;
    if it.entry.kinds.meets(Kinds::of(Symbol::Static(id))) {
        Some(id)
    } else {
        None
    }
}

/// A declaration has a static, and may have other blocks.
pub(super) fn waiting_in(descriptions: &[Description]) -> Vec<Waiting>
    ensures { result ≡ waiting_of (map (λ it. (it.entry, it.targets)) descriptions.now) }
{
    let mut targets = Gathered::new();
    'statics: for it in descriptions {
        if let Some(id) = static_in(it) {
            targets.open(id);
        }
    }
    'targets: for it in descriptions {
        if let Some(id) = it.entry.item {
            targets.extend(id, &it.targets);
        }
    }

    let mut waiting = Vec::new();
    'needs: for it in descriptions {
        if let Some(id) = static_in(it)
            && let Some(all) = targets.get(id)
            && let Some(needs) = needs_of_declaration(id, all)
        {
            waiting.push((id, List::from_vec(needs)));
        }
    }
    waiting
}

/// What else it names, if it is the declaration of a copy among these.
pub fn needs_of_declaration(id: ItemId, targets: &[ItemId]) -> Option<Vec<ItemId>>
    ensures { result ≡ needs_of id targets.now }
{
    let (mut needs, mut has_copy) = (Vec::new(), false);
    for &other in targets {
        if declaration_of_copy(other) == id {
            has_copy = true;
        } else if other != id {
            needs.push(other);
        }
    }
    if has_copy { Some(needs) } else { None }
}
