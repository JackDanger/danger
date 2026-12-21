// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A waker that is made of a pointer and a table of functions on it.

use core::marker::Unconditional;
use core::task::{Task, Waker};
use crate::boxed::Box;
use crate::fmt::{self, Debug, Formatter};

/// A proof can give only functions that are safe at any pointer. It can state a static of this type, since
/// the fields are public.
#[derive(Clone, Copy)]
pub struct RawWakerVTable {
    pub clone: unsafe fn(*const ()) -> RawWaker,
    pub wake: unsafe fn(*const ()),
    pub wake_by_ref: unsafe fn(*const ()),
    pub drop: unsafe fn(*const ()),
}

impl RawWakerVTable {
    pub const fn new(
        clone: unsafe fn(*const ()) -> RawWaker,
        wake: unsafe fn(*const ()),
        wake_by_ref: unsafe fn(*const ()),
        drop: unsafe fn(*const ()),
    ) -> RawWakerVTable
    where
        unsafe fn(*const ()) -> RawWaker: Unconditional,
        unsafe fn(*const ()): Unconditional,
    {
        RawWakerVTable { clone, wake, wake_by_ref, drop }
    }
}

#[derive(Drop)]
pub struct RawWaker {
    data: *const (),
    vtable: &'static RawWakerVTable,
}

impl RawWaker {
    pub const fn new(data: *const (), vtable: &'static RawWakerVTable) -> RawWaker {
        RawWaker { data, vtable }
    }
}

impl Debug for RawWakerVTable {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("RawWakerVTable")
    }
}

impl Debug for RawWaker {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("RawWaker")
    }
}

pub trait FromRawWaker {
    /// The table's functions have to be safe to call at that pointer, from any thread.
    unsafe fn from_raw(raw: RawWaker) -> Self;
}

impl FromRawWaker for Waker {
    #[partial]
    unsafe fn from_raw(raw: RawWaker) -> Waker {
        Waker::new(Boxed(Some(Box::new(raw))))
    }
}

/// A task takes one word. It is empty only between `wake` and its drop.
struct Boxed(Option<Box<RawWaker>>);

unsafe impl Send for Boxed {}
unsafe impl Sync for Boxed {}

impl Task for Boxed {
    #[partial]
    fn wake_by_ref(&self) {
        if let Some(raw) = &self.0 {
            unsafe { (raw.vtable.wake_by_ref)(raw.data) };
        }
    }

    #[partial]
    fn waker(&self) -> Waker {
        match &self.0 {
            Some(raw) => unsafe { Waker::from_raw((raw.vtable.clone)(raw.data)) },
            None => Waker::noop().clone(),
        }
    }

    #[partial]
    fn wake(&mut self) {
        if let Some(raw) = self.0.take() {
            unsafe { (raw.vtable.wake)(raw.data) };
        }
    }
}

impl Drop for Boxed {
    #[partial]
    fn drop(&mut self) {
        if let Some(raw) = &self.0 {
            unsafe { (raw.vtable.drop)(raw.data) };
        }
    }
}
