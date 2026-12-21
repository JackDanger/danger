// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Detaching a thread.
//!
//! A handle and its thread each have a claim on one cell. A handle that is dropped leaves its right to join
//! there. Whichever gives up its claim last then joins the thread, and drops the result.

use super::Joiner;
use crate::intrinsics;
use crate::sync::Arc;
use core::mem;
use core::sync::SetOnce;

pub(super) struct Claim<T> {
    cell: Option<Arc<SetOnce<Joiner<T>>>>,

    /// A scoped thread with such a claim can be joined before it has dropped its thread locals.
    is_early: bool,
}

impl<T> Drop for Claim<T> {
    fn drop(&mut self);
}

pub(super) struct Claims<T> {
    pub(super) mine: Claim<T>,
    pub(super) theirs: Claim<T>,
}

pub(super) fn claims<T>() -> Claims<T> {
    scoped_claims(false)
}

pub(super) fn scoped_claims<T>(is_early: bool) -> Claims<T> {
    let cell = Arc::new(SetOnce::new());
    Claims { mine: Claim { cell: Some(cell.clone()), is_early }, theirs: Claim { cell: Some(cell), is_early } }
}

impl Claim<()> {
    /// For a thread that has no handle.
    pub(super) fn none() -> Claim<()> {
        Claim::empty()
    }
}

impl<T> Claim<T> {
    fn empty() -> Claim<T> {
        Claim { cell: None, is_early: false }
    }

    pub(super) fn give_up(self) -> Left<T> {
        if let Claim { cell: Some(shared), is_early: _ } = self
            && let Some(cell) = Arc::into_inner(shared)
            && let Some(joiner) = cell.into_inner()
        {
            return Left::Orphan(joiner);
        }
        Left::Nothing
    }

    /// Whether the other claim has been given up.
    pub(super) fn is_last(&self) -> bool {
        match &self.cell {
            Some(shared) => Arc::strong_count(shared) == 1,
            None => true,
        }
    }

    pub(super) fn next(self) -> Next<T> {
        if self.is_early {
            return Next::Signal(Owed::Claim(self));
        }
        match self.give_up() {
            Left::Nothing => Next::End,
            Left::Orphan(joiner) => Next::Signal(Owed::Join(joiner)),
        }
    }
}

/// What a scoped thread does first when its closure has returned.
pub(super) enum Next<T> {
    /// It drops its thread locals.
    End,

    /// It sets its flag, and settles this while its thread locals are alive.
    Signal(Owed<T>),
}

pub(super) enum Owed<T> {
    Claim(Claim<T>),
    Join(Joiner<T>),
}

#[partial]
pub(super) fn settle<T: Drop>(owed: Owed<T>)
    panics_only_if { (value : T) × T-Drop.drop-allows this-call value panic }
{
    match owed {
        Owed::Claim(claim) => leave(claim),
        Owed::Join(joiner) => {
            let _result = joiner.join();
        }
    }
}

/// Gives up a claim, and joins the thread if the handle left that to whoever was last.
#[partial]
fn leave<T: Drop>(claim: Claim<T>)
    panics_only_if { (value : T) × T-Drop.drop-allows this-call value panic }
{
    if let Left::Orphan(joiner) = claim.give_up() {
        let _result = joiner.join();
    }
}

/// It is linear, so that no caller loses the thread.
pub(super) enum Left<T> {
    Nothing,
    Orphan(Joiner<T>),
}

/// For a thread whose flag is set.
pub(super) fn reap<T: Drop + 'static>(joiner: Joiner<T>)
    total_if { (value : T) → T-Drop.drop-total_if this-call value }
    panics_only_if { (value : T) × T-Drop.drop-allows this-call value panic }
{
    if let Ok(_result) = joiner.try_join() {}
}

pub(super) struct Held<T> {
    /// It is `None` once the thread is being joined.
    pub(super) joiner: Option<Joiner<T>>,
    pub(super) claim: Claim<T>,
}

impl<T> Held<T> {
    pub(super) fn into_joiner(mut self) -> Joiner<T>
        requires { self.joiner ≢ None }
        ensures { self.joiner ≡ Some result }
    {
        let joiner = self.joiner.take();
        self.claim = Claim::empty();
        forget(self);
        joiner.unwrap()
    }

    /// Leaves the right to join in the cell, and returns the claim to give up.
    pub(super) fn release(&mut self) -> Claim<T> {
        let claim = mem::replace(&mut self.claim, Claim::empty());
        if let Some(cell) = &claim.cell
            && let Some(joiner) = self.joiner.take()
        {
            // Only this sets the cell.
            let _ = cell.set(joiner);
        }
        claim
    }
}

/// For one that is empty, so that joining is total and needs no `T: Drop`.
fn forget<T>(held: Held<T>) {
    intrinsics::forget(held)
}

impl<T: Drop> Drop for Held<T> {
    #[partial]
    fn drop(&mut self)
        panics_only_if { (value : T) × T-Drop.drop-allows this-call value panic }
    {
        // If this is the last claim, the closure has returned, so it waits at most for the destructors.
        leave(self.release());
    }
}
