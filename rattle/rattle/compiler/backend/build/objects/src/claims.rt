// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Several threads may want the same item or instance. The first to ask compiles it.

ghost { from Rattle.specializer.specs.Shelves use AllAre, IsOwn };
ghost { from Rattle.std_lemmas.specs.Maps use contains };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.Bool use eqb as nat_eq };

use base::ItemId;
use mir::PackedFunction;
use specializer::{Library, Locks};
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicBool, Ordering};

type Identities = HashMap<ItemId, (Usage, Identity)>;

pub type Described = (Usage, PackedFunction);

/// Those that an earlier build made.
pub type Instances = HashMap<ItemId, Described>;

/// Ids are hashes, so two instances are only the same if these are.
#[derive(Drop)]
pub enum Identity {
    /// Among those of the only specializer.
    Number(u32),
    Description(PackedFunction),
    /// What declares an instance. No two instances give that the same id.
    Declaration,
}

impl Identity {
    fn is_same(&self, other: &Identity) -> bool {
        match (self, other) {
            (Identity::Number(one), Identity::Number(two)) => one == two,
            (Identity::Description(one), Identity::Description(two)) => one.is_same(two),
            (Identity::Declaration, Identity::Declaration) => true,
            _ => false,
        }
    }
}

/// One of a library's own items.
#[derive(Clone, Copy)]
pub struct Own<'a> {
    library: &'a Library<'a, 'a>,
    id: ItemId,
    ghost is_own: { IsOwn library.now id },
}

impl<'a> Own<'a> {
    pub fn all(library: &'a Library<'a, 'a>, ids: &[ItemId]) -> Vec<Self>
        requires { AllAre (IsOwn library.now) ids.now }
    {
        let mut all = Vec::with_capacity(ids.len());
        for &id in ids {
            all.push(Own { library, id });
        }
        all
    }

    /// Threads take shares of what is left, so what costs little goes first. One thread keeps the
    /// order, which decides the first error.
    pub fn for_threads(all: Vec<Self>, threads: usize) -> Vec<Self> {
        if threads == 1 {
            return all;
        }
        let (mut first, mut last) = (Vec::with_capacity(all.len()), Vec::new());
        for it in all {
            if it.library.own_function(it.id).is_some() {
                last.push(it);
            } else {
                first.push(it);
            }
        }
        first.append(&mut last);
        first
    }

    #[total]
    pub fn library(self) -> &'a Library<'a, 'a>
        ensures { result.now ≡ self.library.now }
    {
        self.library
    }

    #[total]
    pub fn id(self) -> ItemId
        ensures same { result ≡ self.id }
        ensures is_own { IsOwn self.library.now result }
    {
        self.id
    }
}

#[derive(Drop)]
pub struct Claims<'a> {
    library: &'a Library<'a, 'a>,
    /// The items that are only compiled if code refers to them.
    optional: HashSet<ItemId>,
    referred: Locks<HashSet<ItemId>>,
    instances: Locks<Identities>,
    /// It is `None` unless what is made now is to be kept too.
    kept: Option<&'a Instances>,
    /// With one thread, one specializer hands out every instance.
    pub has_one_source: bool,
    has_declared: AtomicBool,
    ghost are_own: { (id : ℕ) → IsTrue (contains nat_eq optional id) → IsOwn library.now id },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Usage {
    Called,
    /// It needs a thunk too, so one that was only called is compiled again.
    Declared,
}

impl Usage {
    pub fn is_declared(self) -> bool {
        self == Usage::Declared
    }
}

#[derive(Clone, Copy)]
pub enum Claim {
    New,
    Repeat,
    /// Another instance, or one's declaration, has the same id.
    Clash,
}

impl<'a> Claims<'a> {
    pub fn new(library: &'a Library<'a, 'a>, roots: &[ItemId], threads: usize) -> Self {
        Claims {
            library,
            optional: own_but(library, roots),
            referred: Locks::new(threads),
            instances: Locks::new(threads),
            kept: None,
            has_one_source: threads == 1,
            has_declared: AtomicBool::new(false),
        }
    }

    pub fn note_declared(&self) {
        self.has_declared.store(true, Ordering::Relaxed);
    }

    pub fn has_declared(&self) -> bool {
        self.has_declared.load(Ordering::Relaxed)
    }

    /// For a crate, whose items are all roots or kept.
    pub fn beside(library: &'a Library<'a, 'a>, kept: &'a Instances, threads: usize) -> Self {
        Claims {
            library,
            optional: HashSet::new(),
            referred: Locks::new(1),
            instances: Locks::new(threads),
            kept: Some(kept),
            has_one_source: false,
            has_declared: AtomicBool::new(false),
        }
    }

    #[total]
    pub fn keeps(&self) -> bool {
        self.kept.is_some()
    }

    /// `None` unless it is optional, and no code has referred to it yet.
    pub fn item(&self, id: ItemId) -> Option<Own<'a>> {
        if !self.optional.contains(&id) || !self.referred.of(id).lock().insert(id) {
            return None;
        }
        let library = self.library;
        Some(Own { library, id })
    }

    pub fn instance(&self, id: ItemId, usage: Usage, identity: Identity) -> Claim {
        if let Some(kept) = self.kept
            && let Some(first) = kept.get(&id)
        {
            if !matches!(&identity, Identity::Description(it) if it.is_same(&first.1)) {
                return Claim::Clash;
            }
            if first.0 == Usage::Declared || usage == Usage::Called {
                return Claim::Repeat;
            }
        }
        add(&mut *self.instances.of(id).lock(), id, usage, identity)
    }
}

fn own_but(library: &Library<'_, '_>, roots: &[ItemId]) -> HashSet<ItemId>
    ensures { (id : ℕ) → IsTrue (contains nat_eq result id) → IsOwn library.now id }
{
    let mut left = HashSet::with_capacity(library.own_ids().len());
    'all: for &id in library.own_ids() {
        left.insert(id);
    }
    'roots: for id in roots {
        left.remove(id);
    }
    left
}

fn add(known: &mut Identities, id: ItemId, usage: Usage, identity: Identity) -> Claim {
    if let Some(first) = known.get(&id) {
        if !first.1.is_same(&identity) {
            return Claim::Clash;
        }
        if first.0 == Usage::Declared || usage == Usage::Called {
            return Claim::Repeat;
        }
    }
    known.insert(id, (usage, identity));
    Claim::New
}
