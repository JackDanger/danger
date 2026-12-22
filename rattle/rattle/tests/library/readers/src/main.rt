// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading and writing an `RwLock` that has a level are total, whatever other threads do with it.

use std::sync::{Arc, Leveled, RwLock};
use std::thread;

fn get(slot: &RwLock<u8, Leveled>) -> u8
    total_if { specs.MayLock slot.now this-call.lock_limit }
    panics_only_if { ⊥ }
{
    let guard = slot.read();
    *guard
}

fn set(slot: &RwLock<u8, Leveled>, value: u8)
    total_if { specs.MayLock slot.now this-call.lock_limit }
    panics_only_if { ⊥ }
{
    let mut guard = slot.write();
    *guard = value;
}

fn main() -> u8 {
    let slot = Arc::new(RwLock::with_level(0u8));
    let theirs = slot.clone();
    thread::spawn_detached(move || set(&*theirs, 7));
    loop {
        let value = get(&*slot);
        if value != 0 {
            return value;
        }
    }
}
