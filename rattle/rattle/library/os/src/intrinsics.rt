// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operations of MIR that this crate uses. As in `core`, a call becomes the operation, in place.

#[intrinsic = "load"]
pub unsafe fn load<T>(source: *const T) -> T;

#[intrinsic = "store"]
pub unsafe fn store<T>(target: *mut T, value: T);

#[intrinsic = "retype"]
pub unsafe fn retype<From, To>(value: From) -> To;

#[intrinsic = "addr"]
pub fn addr<T>(pointer: *const T) -> usize;

#[intrinsic = "with_addr"]
pub fn with_addr<T>(pointer: *const T, address: usize) -> *mut T;

#[intrinsic = "atomic_load"]
pub unsafe fn atomic_load<T>(source: *const T) -> T;

#[intrinsic = "atomic_store"]
pub unsafe fn atomic_store<T>(target: *mut T, value: T);

#[intrinsic = "swap"]
pub unsafe fn swap<T>(target: *mut T, value: T) -> T;

#[intrinsic = "compare_exchange"]
pub unsafe fn compare_exchange<T>(target: *mut T, expected: T, new: T) -> T;

#[intrinsic = "fetch_add"]
pub unsafe fn fetch_add<T>(target: *mut T, amount: T) -> T;

#[intrinsic = "wait"]
pub unsafe fn wait(word: *const u32, expected: u32);

#[intrinsic = "wait"]
pub unsafe fn timed_wait(word: *const u32, expected: u32, nanoseconds: u64);

#[intrinsic = "wake"]
pub fn wake_all(word: *const u32);

#[intrinsic = "spin_loop"]
pub fn spin_loop();
