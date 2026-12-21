// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A crate outside the library adds to a count in one step.

#![total]

use core::operations;

pub unsafe fn add_one<'a>(count: *mut usize) -> usize
    requires* { specs.count lifetime-a count }
{
    unsafe { operations::fetch_add(count, 1) }
}
