// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Cell` and `RefCell` for what a test's plug-in remembers: a plug-in may be called from several threads.

use std::sync::{PoisonError, RwLock, RwLockReadGuard, RwLockWriteGuard};

#[derive(Debug, Default)]
pub struct RefCell<T>(RwLock<T>);

pub type Cell<T> = RefCell<T>;

impl<T> RefCell<T> {
    pub fn borrow(&self) -> RwLockReadGuard<'_, T> {
        self.0.read().unwrap_or_else(PoisonError::into_inner)
    }

    pub fn borrow_mut(&self) -> RwLockWriteGuard<'_, T> {
        self.0.write().unwrap_or_else(PoisonError::into_inner)
    }

    pub fn set(&self, it: T) {
        *self.borrow_mut() = it;
    }

    pub fn replace(&self, it: T) -> T {
        std::mem::replace(&mut self.borrow_mut(), it)
    }

    pub fn get(&self) -> T
    where
        T: Copy,
    {
        *self.borrow()
    }

    pub fn take(&self) -> T
    where
        T: Default,
    {
        std::mem::take(&mut self.borrow_mut())
    }
}
