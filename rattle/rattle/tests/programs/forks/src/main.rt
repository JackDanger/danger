// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound holds at every lock level, so total generic code can fork and join to any depth.

use std::sync::{Leveled, Mutex};
use std::thread;

fn leaf<F: Fn(u32) -> u32>(x: u32, f: &F) -> u32
    requires { F-Fn.pre f.now x }
    ensures { F-Fn.post f.now x result }
    total_if { F-Fn.call-total_if this-call f x }
    panics_only_if { F-Fn.call-allows this-call f x panic }
{
    f(x)
}

fn both<F: Fn(u32) -> u32 + Sync + Send>(x: u32, f: &F, depth: u32) -> u32
    requires { F-Fn.pre f.now x }
    ensures { F-Fn.post f.now x result }
    total_if { 2 + depth < this-call.lock_limit × ((c : _) → F-Fn.call-total_if c f x) }
    panics_only_if { (c : _) × F-Fn.call-allows c f x panic }
{
    if depth == 0 {
        return leaf(x, f);
    }
    let (a, _) = thread::join(
        ||
            requires { F-Fn.pre f.now x.now × 0 < depth.now }
            ensures { F-Fn.post f.now x.now result }
            total_if { 1 + depth.now < this-call.lock_limit × ((c : _) → F-Fn.call-total_if c f x.now) }
            panics_only_if { (c : _) × F-Fn.call-allows c f x.now panic }
        { both(x, f, depth - 1) },
        ||
            requires { F-Fn.pre f.now x.now × 0 < depth.now }
            ensures { F-Fn.post f.now x.now result }
            total_if { 1 + depth.now < this-call.lock_limit × ((c : _) → F-Fn.call-total_if c f x.now) }
            panics_only_if { (c : _) × F-Fn.call-allows c f x.now panic }
        { both(x, f, depth - 1) },
    );
    a
}

fn beside<F: FnOnce() + Send>(work: F)
    requires { F-FnOnce.pre work tt }
    total_if { 2 < this-call.lock_limit × F-FnOnce.call_once-total_if (specs.child_call this-call) work tt }
{
    thread::join(work, || total_if { ⊤ } {});
}

/// The child may take only a lock that is lower than the one that its parent holds.
fn join_under_lock(held: &Mutex<u8, Leveled>, taken: &Mutex<u8, Leveled>)
    requires { (held.now ≡ Some 3) × (taken.now ≡ Some 1) }
    total_if { 4 < this-call.lock_limit }
{
    let guard = held.lock();
    beside(move ||
        total_if { specs.MayLock taken.now this-call.lock_limit }
    { taken.lock().unlock() });
    guard.unlock();
}

#[total]
fn main() -> u8
    ensures { result ≡ 3 }
{
    both(3, &|x: u32| -> u32 ensures { result ≡ x } { x }, 2) as u8
}
