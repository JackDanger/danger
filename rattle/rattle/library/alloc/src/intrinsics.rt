// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operations of MIR that this crate uses. As in `core`, a call becomes the operation, in place.

use core::ptr::NonNull;
use core::simd::{LaneCount, Simd, SimdElement, SupportedLaneCount};

#[intrinsic = "size_of"]
pub fn size_of<T>() -> usize;

#[intrinsic = "align_of"]
pub fn align_of<T>() -> usize;

#[intrinsic = "retype"]
pub unsafe fn retype<From, To>(value: From) -> To;

#[intrinsic = "forget"]
pub fn forget<T>(value: T);

#[intrinsic = "addr"]
pub fn addr<T>(pointer: *const T) -> usize;

#[intrinsic = "load"]
pub unsafe fn load<T>(source: *const T) -> T;

#[intrinsic = "store"]
pub unsafe fn store<T>(target: *mut T, value: T);

#[intrinsic = "drop_in_place"]
pub unsafe fn drop_in_place<level m, T: Drop<m>>(target: *mut T);

#[intrinsic = "with_addr"]
pub fn with_addr<T>(pointer: *const T, address: usize) -> *mut T;

#[intrinsic = "heap_overflow"]
pub fn heap_overflow() -> !;

#[intrinsic = "drop_from"]
pub unsafe fn drop_from(table: NonNull<()>, target: NonNull<u8>);

#[intrinsic = "size_from"]
pub unsafe fn size_from(table: NonNull<()>) -> usize;

#[intrinsic = "align_from"]
pub unsafe fn align_from(table: NonNull<()>) -> usize;
