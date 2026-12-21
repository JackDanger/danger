// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which system calls get a routine.

ghost { from Rattle.runtime.specs.Object use every_call, has_id, wanted_by, wants_clock };

use base::ItemId;

/// A set of system calls, each by the id of its routine.
#[derive(Drop)]
pub struct Calls {
    has_all: bool,
    ids: Vec<u64>,
}

impl Calls {
    pub fn all() -> Self
        ensures { wanted_by result ≡ every_call }
    {
        Calls {
            has_all: true,
            ids: Vec::new(),
        }
    }

    pub fn none() -> Self {
        Calls {
            has_all: false,
            ids: Vec::new(),
        }
    }

    pub fn add(&mut self, id: ItemId)
        ensures keeps {
            (other : ℕ) → wanted_by self.old other ≡ true → wanted_by self.new other ≡ true
        }
        ensures adds { wanted_by self.new id ≡ true }
    {
        if !self.has(id) {
            self.ids.push(id.to_bits());
        }
    }

    pub fn add_all(&mut self, more: &Calls)
        ensures keeps { (id : ℕ) → wanted_by self.old id ≡ true → wanted_by self.new id ≡ true }
        ensures adds { (id : ℕ) → wanted_by more.now id ≡ true → wanted_by self.new id ≡ true }
    {
        if more.has_all {
            *self = Calls::all();
            return;
        }
        for id in more.ids.as_slice() {
            self.add(ItemId::from_bits(*id));
        }
    }

    pub(crate) fn has_clock(&self) -> bool
        ensures { result ≡ wants_clock (wanted_by self.now) }
    {
        self.has(ItemId::root("clock_gettime"))
    }

    pub(crate) fn has(&self, id: ItemId) -> bool
        ensures { result ≡ wanted_by self.now id }
    {
        self.has_all || has_id(self.ids.as_slice(), id.to_bits())
    }
}

fn has_id(ids: &[u64], id: u64) -> bool
    ensures { result ≡ has_id ids.now id }
{
    for own in ids {
        if *own == id {
            return true;
        }
    }
    false
}
