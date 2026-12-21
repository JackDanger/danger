// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A ring of one slot, between one producer and one consumer. Each has a counter that only it stores to.
//!
//! A counter may wrap, so the only sign of a new value is that it has changed. That is sound only because a
//! load never finds an older write than its thread has seen.

use core::operations::{load, store};
use core::sync::atomic::{AtomicU32, Ordering};

/// Reads the other side's counter. If that has changed, the slot is the caller's.
#[total]
pub unsafe fn poll<T>(counter: *const AtomicU32, _slot: *mut T) -> u32
    ghost it: { specs.Counter }
    ghost side: { specs.Side }
    requires* { specs.may_poll T-name counter _slot it side }
    ensures* { specs.has_polled T-name _slot it side result-mir }
{
    unsafe { (*counter).load(Ordering::Acquire) }
}

#[total]
pub unsafe fn push<T>(tail: *const AtomicU32, slot: *mut T, pushed: u32, value: T)
    ghost it: { specs.Counter }
    requires* { specs.may_advance T-name tail slot it specs.of_pushes }
    ensures* { specs.has_stored it pushed-mir }
{
    unsafe { store(slot, value) };
    unsafe { (*tail).store(pushed, Ordering::Release) };
}

#[total]
pub unsafe fn pop<T>(head: *const AtomicU32, slot: *mut T, popped: u32) -> T
    ghost it: { specs.Counter }
    requires* { specs.may_advance T-name head slot it specs.of_pops }
    ensures* { specs.has_stored it popped-mir }
{
    let value = unsafe { load(slot) };
    unsafe { (*head).store(popped, Ordering::Release) };
    value
}
