// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A thread local's type has to be `Drop`, with no destructor. Those named `BAD` are refused.

use core::cell::UnsafeCell;
use core::sync::atomic::AtomicU32;

struct Written;

impl Drop for Written {
    fn drop(&mut self) {
        let Written = *self;
    }
}

#[derive(Drop)]
struct Derived<T>(T);

#[derive(Drop)]
struct Holder(Option<Written>);

struct Linear(u8);

#[thread_local]
static PLAIN: Derived<(u8, *const Written, *mut Written)>;

#[thread_local]
static CELLS: ([AtomicU32; 2], UnsafeCell<u8>, u8, u8);

#[thread_local]
static BAD_LINEAR: Linear = Linear(0);

#[thread_local]
static BAD_WRITTEN: Written = Written;

#[thread_local]
static BAD_ARGUMENT: Derived<[Written; 2]>;

#[thread_local]
static BAD_FIELD: Holder;

#[thread_local]
static BAD_HIDDEN: UnsafeCell<Option<Box<u8>>>;
