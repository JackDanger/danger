// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `as_deref` for guards, and for the pointers whose target no contract follows.

use crate::borrow::{CowSized, CowSlice};
use crate::ffi::RefOsStr;
use crate::lang::rust::sync as dialect;
use crate::object::RefDyn;
use crate::path::{ArcPath, CowPath, RcPath, RefPath};
use crate::rc::RcDyn;
use crate::sync::{ArcDyn, MutexGuard, RwLockReadGuard, RwLockWriteGuard};

core::to_targets! {
    |it| &**it;
    ['a, D] &'a ArcDyn<D> => RefDyn<'a, D>;
    ['a, D] &'a RcDyn<D> => RefDyn<'a, D>;
    ['a, 'b: 'a, T: Clone] &'a CowSized<'b, T> => &'a T;
    ['a, 'b: 'a, T: Clone] &'a CowSlice<'b, T> => &'a [T];

    ['a] &'a ArcPath => RefPath<'a>;
    ['a] &'a RcPath => RefPath<'a>;
    ['a, 'b: 'a] &'a CowPath<'b> => RefPath<'a>;
    ['a, 'b: 'a] &'a RefPath<'b> => RefPath<'a>;
    ['a, 'b: 'a] &'a RefOsStr<'b> => RefOsStr<'a>;

    ['a, 'b: 'a, T] &'a MutexGuard<'b, T> => &'a T;
    ['a, 'b: 'a, T] &'a dialect::MutexGuard<'b, T> => &'a T;
    ['a, 'b: 'a, T] &'a RwLockReadGuard<'b, T> => &'a T;
    ['a, 'b: 'a, T] &'a RwLockWriteGuard<'b, T> => &'a T;
}

core::to_targets! {
    |it| &mut **it;
    ['a, 'b: 'a, T] &'a mut MutexGuard<'b, T> => &'a mut T;
    ['a, 'b: 'a, T] &'a mut dialect::MutexGuard<'b, T> => &'a mut T;
    ['a, 'b: 'a, T] &'a mut RwLockWriteGuard<'b, T> => &'a mut T;
}
