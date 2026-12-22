// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operations of MIR that `core::operations` lacks.

use core::ptr::NonNull;

#[intrinsic = "retype"]
pub unsafe fn retype<From, To>(value: From) -> To;

#[intrinsic = "drop_from"]
pub unsafe fn drop_from(table: NonNull<()>, target: NonNull<u8>);

#[intrinsic = "size_from"]
pub unsafe fn size_from(table: NonNull<()>) -> usize;

#[intrinsic = "fetch_add"]
pub unsafe fn fetch_add<T>(target: *mut T, amount: T) -> T;

#[intrinsic = "spawn"]
pub unsafe fn spawn<T>(entry: unsafe fn(*mut T), argument: *mut T, stack_size: u64) -> bool;

#[intrinsic = "wait"]
pub unsafe fn wait(word: *const u32, expected: u32);

#[intrinsic = "wake"]
pub fn wake_all(word: *const u32);
