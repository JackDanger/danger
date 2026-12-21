// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `Rc` of a `dyn`, and a weak pointer to one. Each is the plain pointer, with its value's table.

mod counts;

use core::marker::Model;
use core::ops::DerefUnsized;
use crate::alloc::out_of_memory;
use crate::fmt::{self, Debug, Formatter};
use crate::object::tail::{FromSizedCell, LendCell, Tail};
use crate::object::{DynDrop, FromSized, MutDyn, RefDyn, Table};
use crate::sync::{counted_pointers, pointers_to_dyns};
use counts::{Counts, Observer, Owner, hide};
use super::{Rc, Weak};

pointers_to_dyns!(Rc, RcDyn, RcTail);

impl<D> Model for RcDyn<D> {
    ghost Value = { D };
    ghost RcDyn = { λ object. object };
}

impl<D, C, O> Owner<D, C, O> {
    fn downgrade(&self) -> MaybeObserver<D, C, O> {
        observe(Counts::of_owner(self))
    }

    fn strong_count(&self) -> usize {
        Counts::of_owner(self).owners()
    }

    fn weak_count(&self) -> usize {
        Counts::of_owner(self).observers().saturating_sub(1)
    }

    fn ptr_eq(&self, other: &Self) -> bool {
        Counts::of_owner(self).address() == Counts::of_owner(other).address()
    }
}

impl<D, C, O> Clone for Owner<D, C, O> {
    ghost is_clone = { specs.clone.Equal };

    /// A full count is like a full heap.
    #[inline]
    fn clone(&self) -> Self {
        match Counts::of_owner(self).try_own() {
            Some(owner) => owner,
            None => out_of_memory(),
        }
    }
}

struct MaybeObserver<D, C, O>(Option<Observer<D, C, O>>);

fn observe<D, C, O>(counts: Counts<'_, D, C, O>) -> MaybeObserver<D, C, O> {
    match counts.try_observe() {
        Some(observer) => MaybeObserver(Some(observer)),
        None => out_of_memory(),
    }
}

impl<D: DynDrop, C, #[may_dangle] O> MaybeObserver<D, C, O> {
    fn new<U, T>(source: super::Observer<U>, table: Table<T, D>, tail: Tail<U, T, D, C, O>) -> Self {
        MaybeObserver(Some(hide(source, table, tail)))
    }
}

impl<D, C, O> MaybeObserver<D, C, O> {
    const fn none() -> Self {
        MaybeObserver(None)
    }

    fn upgrade(&self) -> Option<Owner<D, C, O>> {
        let observer = self.0.as_ref()?;
        match Counts::of_observer(observer).try_own() {
            Some(owner) => Some(owner),
            None => {
                if Counts::of_observer(observer).owners() > 0 {
                    out_of_memory();
                }
                None
            }
        }
    }

    fn strong_count(&self) -> usize {
        let Some(observer) = &self.0 else {
            return 0;
        };
        Counts::of_observer(observer).owners()
    }

    fn weak_count(&self) -> usize {
        match &self.0 {
            Some(observer) if self.strong_count() > 0 => Counts::of_observer(observer).observers().saturating_sub(1),
            _ => 0,
        }
    }

    fn ptr_eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Some(this), Some(other)) => Counts::of_observer(this).address() == Counts::of_observer(other).address(),
            (None, None) => true,
            _ => false,
        }
    }
}

impl<D, C, O> Clone for MaybeObserver<D, C, O> {
    fn clone(&self) -> Self {
        match &self.0 {
            Some(observer) => observe(Counts::of_observer(observer)),
            None => MaybeObserver(None),
        }
    }
}

impl<D, C, O> Drop for MaybeObserver<D, C, O> {
    fn drop(&mut self);
}
