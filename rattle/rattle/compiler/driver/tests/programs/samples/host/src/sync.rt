// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A lock that sleeps, and a counted pointer.

use crate::alloc::{allocate, deallocate};
use crate::intrinsics::{fetch_add, wait, wake_all};
use core::cell::UnsafeCell;
use core::operations::{drop_in_place, store, swap};
use core::ops::{Deref, DerefMut};
use core::ptr::NonNull;

const FREE: u32 = 0;

const HELD: u32 = 1;

#[derive(Drop)]
pub struct Mutex<T> {
    state: UnsafeCell<u32>,
    value: UnsafeCell<T>,
}

unsafe impl<T: Send> Send for Mutex<T> {}

unsafe impl<T: Send> Sync for Mutex<T> {}

impl<T> Mutex<T> {
    pub fn new(value: T) -> Mutex<T> {
        Mutex {
            state: UnsafeCell::new(FREE),
            value: UnsafeCell::new(value),
        }
    }

    pub fn lock(&self) -> MutexGuard<'_, T> {
        let state = self.state.get();
        while unsafe { swap(state, HELD) } != FREE {
            unsafe { wait(state, HELD) };
        }
        MutexGuard {
            state,
            value: unsafe { &mut *self.value.get() },
        }
    }
}

pub struct MutexGuard<'a, T> {
    state: *mut u32,
    value: &'a mut T,
}

impl<T> Deref for MutexGuard<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        self.value
    }
}

impl<T> DerefMut for MutexGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        self.value
    }
}

impl<T> Drop for MutexGuard<'_, T> {
    fn drop(&mut self) {
        let state = self.state;
        unsafe { swap(state, FREE) };
        wake_all(state);
    }
}

struct Counted<T> {
    count: usize,
    value: T,
}

pub struct Arc<T>(NonNull<Counted<T>>);

unsafe impl<T: Send + Sync> Send for Arc<T> {}

unsafe impl<T: Send + Sync> Sync for Arc<T> {}

impl<T> Arc<T> {
    pub fn new(value: T) -> Arc<T> {
        let place = allocate::<Counted<T>>(1);
        unsafe { store(place.as_ptr(), Counted { count: 1, value }) };
        Arc(place)
    }
}

impl<T> Clone for Arc<T> {
    fn clone(&self) -> Arc<T> {
        unsafe { fetch_add(&raw mut (*self.0.as_ptr()).count, 1) };
        Arc(self.0)
    }
}

impl<T> Deref for Arc<T> {
    type Target = T;

    fn deref(&self) -> &T {
        unsafe { &(*self.0.as_ptr()).value }
    }
}

impl<T: Drop> Drop for Arc<T> {
    fn drop(&mut self) {
        let place = self.0;
        // Adding the largest number takes one away.
        if unsafe { fetch_add(&raw mut (*place.as_ptr()).count, usize::MAX) } == 1 {
            unsafe {
                drop_in_place(&raw mut (*place.as_ptr()).value);
                deallocate(place, 1);
            }
        }
    }
}
