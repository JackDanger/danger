// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The walk from the roots, which specializes each function that it reaches.

ghost { from Rattle.specializing.specs.Internal.Walking use Finishes, KeepsWalking };

use crate::claims::Claims;
use crate::offers::Offers;
use crate::walker::Walker;
use crate::worker::Worker;
use base::ItemId;
use specializer::{Library, Policy, Taken, Visitor};
use std::collections::HashSet;
use std::sync::Mutex;

/// What a walk compiles. No proof relies on it.
#[derive(Drop)]
pub(crate) struct Scope {
    pub(crate) crate_id: ItemId,
    pub(crate) policy: Policy,
    /// The last walk knows it.
    pub(crate) main: Option<ItemId>,
    /// The copies that were bought to go behind descriptors.
    pub(crate) declared: Mutex<HashSet<u64>>,
    /// The last walk compiles all that the others have left.
    pub(crate) is_last: bool,
    /// What the others have compiled.
    pub(crate) compiled: HashSet<u64>,
    pub(crate) offers: Offers,
}

impl Scope {
    pub(crate) fn declare(&self, id: ItemId) {
        self.declared.lock().insert(id.to_bits());
    }

    pub(crate) fn declared(&self) -> HashSet<u64> {
        self.declared.lock().clone()
    }

    pub(crate) fn compiles(&self, library: &Library<'_, '_>, id: ItemId) -> bool {
        if self.is_last {
            !self.compiled.contains(&id.to_bits())
        } else {
            library.is_own(id)
        }
    }
}

/// One thread's walker, with what the threads share.
#[derive(Drop)]
pub(crate) struct Reach<'r, 's, 'a, 'w> {
    pub(crate) walker: Walker<'w>,
    library: &'r Library<'s, 'a>,
    scope: &'r Scope,
    claims: &'r Claims,
    /// The ids that it was first to reach. The verdict checks that none is missing.
    pub(crate) reached: Vec<ItemId>,
    named: Vec<ItemId>,
}

impl<'r, 's, 'a, 'w> Visitor for Reach<'r, 's, 'a, 'w> {
    type Item = ItemId;

    ghost leads = { λ old new. KeepsWalking old.walker new.walker };

    ghost stays = { λ _. record { at = λ _ walking. walking } };

    ghost chains = {
        λ _ _ _ sooner later. record {
          at = λ program walking. later.at program (sooner.at program walking);
        }
    };

    #[total]
    fn id(item: ItemId) -> ItemId {
        item
    }

    fn visit(&mut self, item: ItemId, found: &mut Vec<ItemId>) {
        visit(&mut self.walker, self.library, item, &mut self.named);
        self.add_named(found);
    }

    fn take_instance(&mut self, found: &mut Vec<ItemId>) -> Option<Taken> {
        if self.has_failed() {
            return None;
        }
        let taken = instantiate(&mut self.walker, self.scope, self.claims, &mut self.named);
        self.add_named(found);
        taken
    }

    fn pass_function(&mut self, id: ItemId) {
        self.walker.pass_function(id);
    }

    fn pass_instance(&mut self, id: ItemId) {
        self.walker.pass_instance(id);
    }

    #[total]
    fn waiting(&self) -> u32 {
        self.walker.session.waiting()
    }

    #[total]
    fn explored(&self) -> u32 {
        self.walker.session.explored()
    }

    #[total]
    fn has_failed(&self) -> bool {
        self.walker.too_large.is_some()
    }
}

impl<'r, 's, 'a, 'w> Reach<'r, 's, 'a, 'w> {
    pub(crate) fn new(
        walker: Walker<'w>,
        library: &'r Library<'s, 'a>,
        scope: &'r Scope,
        claims: &'r Claims,
    ) -> Self
        ensures { result.walker ≡ walker }
    {
        Reach {
            walker,
            library,
            scope,
            claims,
            reached: Vec::new(),
            named: Vec::new(),
        }
    }

    /// The walk has left no instance waiting, and this shows it.
    pub(crate) fn finish<level l>(&mut self)
    where
        l >= 1,
        logic l
        ensures keeps { KeepsWalking self.old.walker self.new.walker }
        ensures is_done { Finishes self.old.walker self.new.walker }
    {
        instantiate_all(&mut self.walker, self.scope, self.claims, &mut self.named);
    }

    /// An instance's id names nothing in the library, so there is nothing to visit.
    fn add_named(&mut self, found: &mut Vec<ItemId>)
        ensures { self.new.walker ≡ self.old.walker }
    {
        let new = self.claims.reach_all(&self.named);
        self.named.clear();
        add_compiled(&new, self.library, self.scope, found);
        self.reached.extend_from_slice(&new);
    }
}

fn add_compiled(ids: &[ItemId], library: &Library<'_, '_>, scope: &Scope, found: &mut Vec<ItemId>) {
    for &id in ids {
        let is_known = library.function(id).is_some() || library.declaration(id).is_some();
        if is_known && scope.compiles(library, id) {
            found.push(id);
        }
    }
}

fn visit<level l>(
    walker: &mut Walker<'_>,
    library: &Library<'_, '_>,
    id: ItemId,
    named: &mut Vec<ItemId>,
)
where
    l >= 1,
    logic l
    ensures { KeepsWalking walker.old walker.new }
{
    let Some(function) = library.function(id) else {
        if let Some(declared) = library.declaration(id) {
            pruning::add_declaration(declared.declaration.get(), named);
        }
        return;
    };
    if walker.specialize(id, function.name) {
        add_latest(&walker.worker, named);
    } else if let Some(body) = function.body {
        pruning::add_function(body.get(), named);
    }
}

fn instantiate_all<level l>(
    walker: &mut Walker<'_>,
    scope: &Scope,
    claims: &Claims,
    named: &mut Vec<ItemId>,
)
where
    l >= 1,
    logic l
    ensures keeps { KeepsWalking walker.old walker.new }
    ensures is_done { Finishes walker.old walker.new }
{
    while let Some(_taken) = instantiate(walker, scope, claims, named) {}
}

fn instantiate<level l>(
    walker: &mut Walker<'_>,
    scope: &Scope,
    claims: &Claims,
    named: &mut Vec<ItemId>,
) -> Option<Taken>
where
    l >= 1,
    logic l
    ensures keeps { KeepsWalking walker.old walker.new }
    ensures is_done { result ≡ None → Finishes walker.old walker.new }
{
    let count = walker.worker.made.len();
    let taken = walker.instantiate(scope, claims, named);
    if walker.worker.made.len() > count {
        add_latest(&walker.worker, named);
    }
    taken
}

fn add_latest(worker: &Worker, named: &mut Vec<ItemId>)
    requires { 0 < length worker.now.made }
{
    let made = &worker.made[worker.made.len() - 1];
    pruning::add_function(made.shown.item().get(), named);
}
