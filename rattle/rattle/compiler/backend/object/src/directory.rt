// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an object's listing says of each block, so that a link can tell which blocks it needs.

ghost { from Rattle.base.specs.ItemIndex use positions };
ghost { use Rattle.object.specs.Directory as spec };
ghost { from Rattle.object.specs.Directory use Describes, Gains, item_of, sum_of };
ghost { from RattleLemmas.Lists use filter_map, flat_map };
ghost { from RattleLemmas.Options use ForSome, option_to_list };
ghost { from native.List use get_or as slice_index_or };
ghost { from std.List use map };

use crate::{Declaration, Definition, Group, Kinds, Pointer, Relocation, Symbol};
use base::{ItemId, ItemIndex};

/// A block holds one group of definitions.
#[derive(Clone, Copy)]
pub(crate) struct Entry {
    pub(crate) item: Option<ItemId>,
    pub(crate) kinds: Kinds,
    /// That of each of its declarations.
    pub(crate) sum: u64,
}

impl Declaration {
    /// A hash of its name and interface.
    pub fn sum(&self) -> u64
        ensures { result ≡ sum_of self.now }
    {
        let name = u64::from_le_bytes(encoding::checksum_of(self.name().as_str().as_bytes()));
        let interface = u64::from_le_bytes(encoding::checksum_of(self.interface()));
        name.wrapping_mul(3).wrapping_add(interface)
    }
}

/// An entry, and the items that its block refers to.
#[derive(Drop)]
pub(crate) struct Description {
    pub(crate) entry: Entry,
    pub(crate) targets: Vec<ItemId>,
}

pub(crate) fn describe(group: &Group<'_>) -> Description
    ensures { Describes result.entry result.targets group.now.definitions.now }
{
    let targets = targets_of(group.definitions());
    let entry = Entry {
        item: group.item(),
        kinds: group.kinds(),
        sum: group.first().declaration().sum(),
    };
    Description { entry, targets }
}

/// Each comes once.
#[derive(Drop)]
struct Targets {
    ids: Vec<ItemId>,
    seen: ItemIndex,
    ghost are_listed: {
        (id : ℕ)
        → ForSome
            (positions seen id)
            λ at. (at < length ids) × (slice_index_or ids at id ≡ id)
    },
}

impl Targets {
    fn add(&mut self, target: Symbol)
        ensures { Gains self.old.ids (option_to_list (item_of target)) self.new.ids }
    {
        if let Some(id) = target.item() {
            self.add_item(id);
        }
    }

    fn add_item(&mut self, id: ItemId)
        ensures { Gains self.old.ids [ id ] self.new.ids }
    {
        if let Some(_earlier) = self.seen.get(id) {
            return;
        }
        self.seen.insert(id, self.ids.len());
        self.ids.push(id);
    }

    fn add_code(&mut self, relocations: &[Relocation<Symbol>])
        ensures {
            Gains self.old.ids
              (filter_map item_of (map (λ it. it.target) relocations.now))
              self.new.ids
        }
    {
        for relocation in relocations {
            self.add(relocation.target());
        }
    }

    fn add_data(&mut self, pointers: &[Pointer])
        ensures {
            Gains self.old.ids
              (filter_map item_of (map (λ it. it.target) pointers.now))
              self.new.ids
        }
    {
        for pointer in pointers {
            self.add(pointer.target());
        }
    }

    fn add_those_of(&mut self, definition: &Definition)
        ensures { Gains self.old.ids (spec.targets_of definition.now) self.new.ids }
    {
        self.add_code(definition.contents().relocations());
        self.add_data(definition.contents().pointers());
    }
}

fn targets_of(definitions: &[Definition]) -> Vec<ItemId>
    ensures { Gains [] (flat_map spec.targets_of definitions.now) result }
{
    let mut targets = Targets {
        ids: Vec::new(),
        seen: ItemIndex::new(),
    };
    for definition in definitions {
        targets.add_those_of(definition);
    }
    let Targets { ids, .. } = targets;
    ids
}
