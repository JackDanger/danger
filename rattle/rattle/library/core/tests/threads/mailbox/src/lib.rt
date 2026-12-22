// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Message passing, by a release store and an acquire load. Both are proved outside `core`.

use core::sync::atomic::{AtomicU32, Ordering};

#[total]
pub unsafe fn send(ready: *const AtomicU32, letter: *mut u8)
    ghost name: { ℕ }
    requires* { specs.may_send ready letter name }
{
    unsafe { *letter = 42 };
    unsafe { (*ready).store(1, Ordering::Release) };
}

#[total]
pub unsafe fn receive(ready: *const AtomicU32, letter: *mut u8) -> u8
    ghost name: { ℕ }
    requires* { specs.may_receive ready letter name }
    ensures { result ≡ 42 }
{
    if unsafe { (*ready).load(Ordering::Acquire) } == 0 {
        return 42;
    }
    unsafe { *letter }
}
