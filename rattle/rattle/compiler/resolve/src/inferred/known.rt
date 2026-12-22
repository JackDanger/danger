// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.base.specs.ItemIndex use positions };
ghost { from Rattle.resolve.specs.Arities use IsFlawless };
ghost { from Rattle.resolve.specs.Inferred use Describes, IsAbout, IsAboutAny };
ghost { from Rattle.resolve.specs.Terms use HasData };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, HasTraits };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from native.List use get_or as slice_index_or };

use super::Facts;
use super::arity::data_item;
use base::{ItemId, ItemIndex};
use types::{Item, Items};

/// The answers for some of `total` types.
#[derive(Drop)]
pub(super) struct FactTable<'a> {
    items: &'a Items,
    pub(super) total: usize,
    by_id: ItemIndex,
    all: Vec<Facts>,
    ghost describes: { All (Describes items.now total) all },
    ghost indexed: {
        (id position : ℕ)
        → positions by_id id ≡ Some position
        → (position < length all)
          × ((default : _) → (slice_index_or all position default).id ≡ id)
    },
}

impl<'a> FactTable<'a> {
    ghost { from Rattle.resolve.specs.Rounds use IsFor };

    pub(super) fn new(items: &'a Items, total: usize) -> Self
        ensures { IsFor items.now total result }
    {
        FactTable {
            items,
            total,
            by_id: ItemIndex::new(),
            all: Vec::new(),
        }
    }

    pub(super) fn all(&self) -> &[Facts]
        ensures { result.now ≡ self.now.all }
    {
        self.all.as_slice()
    }

    pub(super) fn into_all(self) -> Vec<Facts>
        ensures { All (Describes self.items.now self.total) result }
    {
        let FactTable { all, .. } = self;
        all
    }

    pub(super) fn get(&self, id: ItemId) -> Option<&Facts>
        ensures {
            IfSome result
              (λ it. (it.now.id ≡ id) × Describes self.now.items.now self.now.total it.now)
        }
    {
        let position = self.by_id.get(id)?;
        Some(&self.all[position])
    }

    pub(super) fn insert(&mut self, facts: Facts)
        requires { Describes self.old.items.now self.old.total facts }
        ensures { IsFor self.old.items.now self.old.total self.new }
    {
        match self.by_id.get(facts.id) {
            Some(position) => self.replace(position, facts),
            None => self.push(facts),
        }
    }

    fn replace(&mut self, position: usize, facts: Facts)
        requires facts { Describes self.old.items.now self.old.total facts }
        requires position { positions self.old.by_id facts.id ≡ Some position }
        ensures { IsFor self.old.items.now self.old.total self.new }
    {
        self.all[position] = facts;
    }

    fn push(&mut self, facts: Facts)
        requires { Describes self.old.items.now self.old.total facts }
        ensures { IsFor self.old.items.now self.old.total self.new }
    {
        self.by_id.insert(facts.id, self.all.len());
        self.all.push(facts);
    }

    pub(super) fn insert_all(&mut self, list: Vec<Facts>)
        requires { All (Describes self.old.items.now self.old.total) list }
        ensures { IsFor self.old.items.now self.old.total self.new }
    {
        for facts in list {
            self.insert(facts);
        }
    }
}

/// The answers so far, as one thread sees them.
#[derive(Clone, Copy)]
pub(crate) struct Known<'a> {
    pub(super) earlier: &'a FactTable<'a>,
    /// Those of its own that have changed in this round.
    pub(super) lowered: &'a FactTable<'a>,
}

impl<'a> Known<'a> {
    ghost { from Rattle.resolve.specs.Rounds use IsOf };

    /// Gives `None` for a type whose definition has its answers already.
    pub(super) fn get(&self, id: ItemId) -> Option<&Facts>
        requires { IsOf self.now.earlier.now.items.now self.now }
        ensures { IfSome result (λ it. IsAboutAny self.now.earlier.now.items.now id it.now) }
    {
        self.latest(id)
    }

    fn latest(&self, id: ItemId) -> Option<&Facts>
        requires { IsOf self.now.earlier.now.items.now self.now }
        ensures {
            IfSome result (λ it.
              (it.now.id ≡ id)
              × Describes self.now.earlier.now.items.now self.now.earlier.now.total it.now)
        }
    {
        match self.lowered.get(id) {
            Some(facts) => Some(facts),
            None => self.earlier.get(id),
        }
    }
}

pub(crate) fn subject_of<'a>(items: &'a Items, _total: usize, facts: &Facts) -> &'a Item
    requires { Describes items.now _total facts.now }
    ensures index { facts.now.index < _total }
    ensures about { IsAbout result.now facts.now }
    ensures item { IsFlawless items.now result.now }
    ensures has { HasData items.now result.now.path.id }
    ensures traits { HasTraits items.now → HasItsTraits items.now result.now }
{
    data_item(items, facts.id)
}
