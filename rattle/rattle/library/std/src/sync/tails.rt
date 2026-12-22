// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::object::DynDrop;
use core::object::tail::{FromSizedCell, Tail};
use super::{Mutex, RwLock};

impl<T, D: DynDrop> FromSizedCell<Mutex<T>> for Mutex<D> {
    type Value = T;
    type Bounds = D;
    type Outer = ();

    #[inline]
    fn tail() -> Tail<Mutex<T>, T, D, Self, ()> {
        unsafe { Tail::new() }
    }
}

impl<T, D: DynDrop> FromSizedCell<RwLock<T>> for RwLock<D> {
    type Value = T;
    type Bounds = D;
    type Outer = ();

    #[inline]
    fn tail() -> Tail<RwLock<T>, T, D, Self, ()> {
        unsafe { Tail::new() }
    }
}
