// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `Arc` of a `dyn`, and a weak pointer to one. Each is the plain pointer, with its value's table.

mod counts;
mod forms;

pub(crate) use counts::{Block, field, round_up, value_offset};
pub(crate) use forms::{counted_pointers, from_boxed_dyn, pointers_to_dyns};

use core::marker::Model;
use core::ops::DerefUnsized;
use crate::fmt::{self, Debug, Formatter};
use crate::object::tail::{FromSizedCell, LendCell, Tail};
use crate::object::{DynDrop, FromSized, MutDyn, RefDyn, Table};
use counts::{Counts, Observer, Owner, hide};
use super::adding::{may_retry, owners_in};
use super::{Arc, Weak};

pointers_to_dyns!(Arc, ArcDyn, ArcTail);

impl<D> Model for ArcDyn<D> {
    ghost Value = { D };
    ghost ArcDyn = { λ object. object };
}

impl<D, C, O> Owner<D, C, O> {
    fn downgrade(&self) -> MaybeObserver<D, C, O> {
        MaybeObserver(Some(Counts::of_owner(self).observe()))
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

struct MaybeObserver<D, C, O>(Option<Observer<D, C, O>>);

impl<D: DynDrop, C, #[may_dangle] O> MaybeObserver<D, C, O> {
    fn new<U, T>(source: super::Observer<U>, table: Table<T, D>, tail: Tail<U, T, D, C, O>) -> Self {
        MaybeObserver(Some(hide(source, table, tail)))
    }
}

impl<D, C, O> MaybeObserver<D, C, O> {
    const fn none() -> Self {
        MaybeObserver(None)
    }

    #[partial]
    #[never_panics]
    fn upgrade(&self) -> Option<Owner<D, C, O>> {
        let observer = self.0.as_ref()?;
        loop {
            if let Some(owner) = Counts::of_observer(observer).try_own() {
                return Some(owner);
            }
            if !may_retry(Counts::of_observer(observer).owners()) {
                return None;
            }
        }
    }

    fn strong_count(&self) -> usize {
        let Some(observer) = &self.0 else {
            return 0;
        };
        owners_in(Counts::of_observer(observer).owners())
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
            Some(observer) => MaybeObserver(Some(Counts::of_observer(observer).observe())),
            None => MaybeObserver(None),
        }
    }
}

impl<D, C, O> Drop for MaybeObserver<D, C, O> {
    fn drop(&mut self);
}
