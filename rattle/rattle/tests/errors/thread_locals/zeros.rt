// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A thread local with no value starts as zeros. Those named `BAD` are refused.

use core::cell::UnsafeCell;
use core::ptr::NonNull;

#[derive(Drop)]
struct Points<T>(*mut T);

#[derive(Drop)]
struct Borrows(&'static u8);

#[thread_local]
static PLAIN: (bool, [f64; 2], Points<Option<bool>>);

#[thread_local]
static BAD_ENUM: Option<bool>;

#[thread_local]
static BAD_FIELD: Borrows;

#[thread_local]
static BAD_FUNCTION: fn() -> u8;

#[thread_local]
static BAD_HIDDEN: UnsafeCell<NonNull<u8>>;

// Its pointer is a private field of another crate's type.
#[thread_local]
static BAD_SLICE: &[u8];

// Their `drop`s are written, but have no body.
#[thread_local]
static CELLS: (core::sync::atomic::AtomicU64, core::cell::Cell<u8>);

#[thread_local]
static BAD_CONTENT: core::cell::Cell<&'static u8>;

// Its drop ignores what it holds.
#[thread_local]
static BAD_UNDROPPED: core::mem::ManuallyDrop<&'static u8>;
