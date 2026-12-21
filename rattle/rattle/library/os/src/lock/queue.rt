// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A queue of sleeping threads, which follows Dice and Kogan's Hemlock.
//!
//! A node is two flags on its thread's stack. The first lets the next thread go, and that one answers
//! with the second once it is done with the node.

use crate::intrinsics;

/// Returns at the head of the queue.
pub unsafe fn enqueue(tail: *mut *mut u32, node: *mut u32)
    spec rows { specs.lock_rows.Enqueues }
{
    unsafe {
        intrinsics::store(node, 0);
        let ahead = intrinsics::swap(tail, node);
        if intrinsics::addr(ahead) == 0 {
            return;
        }
        wait_for(ahead);
        signal(intrinsics::with_addr(ahead, intrinsics::addr(ahead) + 4));
    }
}

pub unsafe fn dequeue(tail: *mut *mut u32, node: *mut u32)
    spec rows { specs.lock_rows.Dequeues }
{
    unsafe {
        let last = intrinsics::compare_exchange(tail, node, 0 as *mut u32);
        if intrinsics::addr(last) == intrinsics::addr(node) {
            return;
        }
        let answer = intrinsics::with_addr(node, intrinsics::addr(node) + 4);
        intrinsics::store(answer, 0);
        signal(node);
        wait_for(answer);
    }
}

unsafe fn wait_for(flag: *mut u32)
    spec rows { specs.lock_rows.Awaits }
{
    while unsafe { intrinsics::atomic_load(flag) } == 0 {
        unsafe { intrinsics::wait(flag, 0) };
    }
}

unsafe fn signal(flag: *mut u32)
    spec rows { specs.lock_rows.Signals }
{
    // The flag may be gone as soon as it is set, but waking reads no memory.
    unsafe { intrinsics::atomic_store(flag, 1) };
    intrinsics::wake_all(flag);
}
