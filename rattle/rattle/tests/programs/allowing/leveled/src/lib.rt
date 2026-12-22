// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Locks with levels, under the limit in `specs/Allows.antt`.

use std::sync::{Leveled, Mutex, RwLock};

pub fn double(slot: &Mutex<u8, Leveled>) -> u8
    total_if { specs.MayLock slot.now this-call.lock_limit }
    panics_only_if { ⊥ }
{
    let guard = slot.lock();
    guard.wrapping_mul(2)
}

pub fn clear(slot: &Mutex<u8, Leveled>)
    total_if { specs.MayLock slot.now this-call.lock_limit }
    panics_only_if { ⊥ }
{
    let mut guard = slot.lock();
    *guard = 0;
    guard.unlock();
}

pub fn peek(slot: &RwLock<u8, Leveled>) -> u8
    total_if { specs.MayLock slot.now this-call.lock_limit }
    panics_only_if { ⊥ }
{
    let guard = slot.read();
    *guard
}

pub fn reset(slot: &RwLock<u8, Leveled>)
    total_if { specs.MayLock slot.now this-call.lock_limit }
    panics_only_if { ⊥ }
{
    let mut guard = slot.write();
    *guard = 0;
}
