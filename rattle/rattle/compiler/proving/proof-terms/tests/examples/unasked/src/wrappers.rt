// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure in a field of what is called.

use core::marker::Unconditional;
use std::panic::{AssertUnwindSafe, catch_unwind};

fn counts(count: &mut u8) -> bool {
    catch_unwind(AssertUnwindSafe(|| *count = 1)).is_ok()
}

fn passes_on<F: FnOnce() -> u8 + Unconditional>(work: F) -> bool {
    catch_unwind(AssertUnwindSafe(work)).is_ok()
}

pub trait Maps {
    fn by_pointer<U>(&self, value: U, step: fn(u8) -> u8) -> U;

    fn by_object<U>(&self, value: U, step: &dyn Fn(u8) -> u8) -> U;
}

/// Its bound's generic methods take code to call.
pub fn bounded_by_generic_methods<T: Maps>(_maps: &T) {}
