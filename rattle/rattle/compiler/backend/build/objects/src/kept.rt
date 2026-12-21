// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles a crate again, and makes only the code that an edit reaches.
//!
//! The code of an item or an instance doesn't depend on the thread that makes it, so it follows from
//! what it leads to.

ghost { from Rattle.specializer.specs.Shelves use AllAre, IsOwn };

mod parts;
mod stocks;
mod users;

use crate::build::Build;
use crate::claims::{Claims, Instances, Own};
use crate::emitted::Output;
use crate::{
    Afterward, Compiled, Scope, compile_shelves, foreign_clash, foreign_functions, linking, shelves,
};
use base::{ItemId, Name};
use codegen::BuildError;
use limits::{CompilationConfig, STALE_ITEMS_PER_THREAD};
use mir_library::{Bodies, Change, Stock};
use parts::Parts;
use pool::Pool;
use specializer::{Library, Policy, Queue, Shelf};
use std::collections::HashSet;
use stocks::{Picked, Stocks};
use users::Users;

/// What the last build of a crate left.
#[derive(Drop)]
pub struct Kept {
    users: Users,
    instances: Instances,
    parts: Parts,
}

impl Kept {
    pub fn new() -> Self {
        Kept {
            users: Users::new(),
            instances: Instances::new(),
            parts: Parts::new(),
        }
    }

    /// Whether an edit has replaced some of the code.
    pub fn is_patched(&self) -> bool {
        self.parts.has_removed()
    }

    /// Whether it is better, or the only way, to make all again.
    fn is_spent(&self, changed: &[ItemId]) -> bool {
        self.parts.is_empty()
            || self.parts.is_sparse()
            || changed.iter().any(|id| self.parts.has_copy(*id))
    }

    fn remove(&mut self, stale: &HashSet<ItemId>) {
        for &id in stale.iter() {
            self.parts.remove(id);
            self.instances.remove(&id);
        }
    }

    /// Gives the functions whose callers now look into them.
    fn add(
        &mut self,
        library: &Library<'_, '_>,
        roots: &[ItemId],
        output: Output,
        pool: &Pool,
    ) -> Vec<ItemId> {
        let Output {
            emitted,
            laid_out,
            described,
            noted,
            small,
            uses,
            uses_by_statics,
            ..
        } = output;
        self.users.add_uses(uses, uses_by_statics);
        let mut made = Vec::with_capacity(described.len());
        'described: for (id, it) in described {
            made.push(id);
            self.users.add_instance(id, &it.1);
            if !matches!(self.instances.get(&id), Some(first) if first.0.is_declared()) {
                self.instances.insert(id, it);
            }
        }

        let order = linking::order_of(library, roots, &emitted, pool);
        self.parts.add(library, &self.instances, emitted, &order);
        'unreached: for id in &made {
            if !self.parts.has_copy(*id) {
                self.instances.remove(id);
            }
        }
        self.parts.add_noted(noted);
        self.parts.add_laid_out(library, &laid_out);
        self.users.note_made(library, roots, &small)
    }
}

/// They are the same for all the builds of a crate.
#[derive(Clone, Copy)]
pub struct Settings<'a> {
    pub crate_name: &'a str,
    pub policy: Policy,
    pub limits: CompilationConfig,
}

impl Kept {
    /// Like [`crate::specialize_crate`], but the object has another order.
    pub fn renew<'a>(
        &mut self,
        settings: Settings<'_>,
        own: &'a Bodies,
        below: &'a [Bodies],
        pool: &Pool,
    ) -> Result<Compiled, BuildError> {
        let own_shelf = shelves::of_one(&*own);
        let lower_shelf = shelves::below(vec![&*own], &*below);
        let foreign = foreign_functions(own.foreign().to_vec(), &*below);

        *self = Kept::new();
        self.users = Users::of(&crates_of(&*own, &*below));
        if let Some(made) = make_all(self, settings, &own_shelf, &lower_shelf, &foreign, pool) {
            return Ok(made);
        }

        // This finds the error, or what to do without.
        *self = Kept::new();
        compile_shelves(
            ItemId::root(settings.crate_name),
            &own_shelf,
            &lower_shelf,
            &foreign,
            Scope::Crate,
            None,
            settings.policy,
            settings.limits,
            Afterward::GoesOn,
            pool,
        )
    }

    /// The same after these changes, in the crate and below it, but the object may also have copies
    /// that nothing wants any more. After `None`, this has to be renewed.
    pub fn patch(
        &mut self,
        settings: Settings<'_>,
        own: &Stock,
        below: &Stock,
        changes: &[Change],
        pool: &Pool,
    ) -> Option<Compiled> {
        let (stocks, changed) = (Stocks { own, below }, ids_of(changes));
        if self.is_spent(&changed) || stocks.may_clash(&changed) {
            return None;
        }

        let mut stale = self.users.update(stocks, &changed, &redeclared_in(changes));
        let mut next = stale.all.clone();
        while !next.is_empty() {
            self.remove(&next);
            let picked = stocks.pick_reached(&next, &self.users);
            let opened = make_stale(self, settings, stocks, &picked, &next, pool)?;
            next = self.users.spread(opened, &mut stale).into_iter().collect();
        }

        let picked = stocks.pick(&self.parts.forget_imports(&changed));
        let own_shelf = shelves::of_one(&picked.own);
        let lower_shelf = shelves::below(vec![&picked.own], &picked.below);
        finish(self, settings, &own_shelf, &lower_shelf, &stocks.foreign())
    }
}

fn crates_of<'a>(own: &'a Bodies, below: &'a [Bodies]) -> Vec<&'a Bodies> {
    let mut all = vec![own];
    for bodies in below {
        all.push(bodies);
    }
    all
}

fn ids_of(changes: &[Change]) -> Vec<ItemId> {
    changes.iter().map(|it| it.id).collect()
}

fn redeclared_in(changes: &[Change]) -> Vec<ItemId> {
    let mut ids = Vec::new();
    for it in changes {
        if !it.is_only_body {
            ids.push(it.id);
        }
    }
    ids
}

fn make_all<'s, 'a>(
    kept: &mut Kept,
    settings: Settings<'_>,
    own: &'s Shelf<'a>,
    below: &'s Shelf<'a>,
    foreign: &[Name],
    pool: &Pool,
) -> Option<Compiled> {
    let library = Library::new(own, vec![below], settings.limits);
    if library
        .clash()
        .or(foreign_clash(&library, foreign))
        .is_some()
    {
        return None;
    }
    let roots = library.own_ids();
    let output = make_roots(kept, settings, &library, roots, pool)?;
    kept.add(&library, roots, output, pool);
    finish(kept, settings, own, below, foreign)
}

/// Gives the functions whose callers now look into them.
fn make_stale(
    kept: &mut Kept,
    settings: Settings<'_>,
    stocks: Stocks<'_>,
    picked: &Picked,
    stale: &HashSet<ItemId>,
    pool: &Pool,
) -> Option<Vec<ItemId>> {
    let own_shelf = shelves::of_one(&picked.own);
    let lower_shelf = shelves::below(vec![&picked.own], &picked.below);
    make_among(
        kept,
        settings,
        stocks,
        &own_shelf,
        &lower_shelf,
        stale,
        pool,
    )
}

fn make_among<'s, 'a>(
    kept: &mut Kept,
    settings: Settings<'_>,
    stocks: Stocks<'_>,
    own: &'s Shelf<'a>,
    below: &'s Shelf<'a>,
    stale: &HashSet<ItemId>,
    pool: &Pool,
) -> Option<Vec<ItemId>> {
    let library = Library::new(own, vec![below], settings.limits);
    let roots = own_among(&library, stale);
    let output = make_roots(kept, settings, &library, &roots, pool)?;
    // The shelves lack some of the items whose ids an instance mustn't have.
    if output.described.iter().any(|it| stocks.have(it.0)) {
        return None;
    }
    Some(kept.add(&library, &roots, output, pool))
}

/// The shelves have each import that lacks its declaration. It is `None` if some code still calls an
/// instance that is gone.
fn finish<'s, 'a>(
    kept: &mut Kept,
    settings: Settings<'_>,
    own: &'s Shelf<'a>,
    below: &'s Shelf<'a>,
    foreign: &[Name],
) -> Option<Compiled> {
    for id in kept.parts.remove_unused()? {
        kept.instances.remove(&id);
    }
    let library = Library::new(own, vec![below], settings.limits);
    Some(Compiled {
        object: linking::with_foreign(kept.parts.object(&library), foreign),
        fallbacks: kept.parts.fallbacks(),
        retries: Vec::new(),
    })
}

fn own_among(library: &Library<'_, '_>, wanted: &HashSet<ItemId>) -> Vec<ItemId>
    ensures { AllAre (IsOwn library.now) result }
{
    let mut ids = Vec::new();
    for &id in library.own_ids() {
        if wanted.contains(&id) {
            ids.push(id);
        }
    }
    ids
}

fn make_roots<'a>(
    kept: &'a Kept,
    settings: Settings<'_>,
    library: &'a Library<'a, 'a>,
    roots: &[ItemId],
    pool: &Pool,
) -> Option<Output>
    requires { AllAre (IsOwn library.now) roots.now }
{
    let (crate_id, policy) = (ItemId::root(settings.crate_name), settings.policy);
    make(&kept.instances, crate_id, library, roots, policy, pool).ok()
}

fn make<'a>(
    instances: &'a Instances,
    crate_id: ItemId,
    library: &'a Library<'a, 'a>,
    roots: &[ItemId],
    policy: Policy,
    pool: &Pool,
) -> Result<Output, BuildError>
    requires { AllAre (IsOwn library.now) roots.now }
{
    let wanted = roots.len().div_ceil(STALE_ITEMS_PER_THREAD);
    let threads = pool.threads().min(wanted).max(1);
    let build = Build {
        crate_id,
        library,
        scope: Scope::Crate,
        policy,
        is_staged: policy.fuel > 0,
        claims: Claims::beside(library, instances, threads),
        queue: Queue::new(Own::for_threads(Own::all(library, roots), threads), threads),
    };
    build.run_on(threads, pool)
}
