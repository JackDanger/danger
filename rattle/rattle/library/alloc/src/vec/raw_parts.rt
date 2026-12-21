// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `Vec`'s buffer and length, set by the caller.

use super::{Header, Vec};
use crate::alloc::{Allocator, Global};
use crate::intrinsics;

impl<T> Vec<T> {
    pub unsafe fn from_raw_parts(buffer: *mut T, len: usize, capacity: usize) -> Vec<T>
        ghost models: { List specs.Model }
        requires { length models ≡ len }
        requires* { specs.vec.contents T-name buffer capacity models }
        ensures* { specs.fact (result-model ≡ specs.vec.listed models) }
    {
        Vec { header: Header { buffer: unsafe { intrinsics::retype(buffer) }, capacity, len }, alloc: Global }
    }
}

impl<T, A: Allocator> Vec<T, A> {
    /// A proof can only shorten a vector this way, which leaks the rest, since nothing lends it the spare room.
    #[inline]
    pub unsafe fn set_len(&mut self, len: usize)
        requires { len ≤ length self.old }
        ensures { self.new ≡ take len self.old }
        total_if { ⊤ }
        panics_only_if { ⊥ }
        spec defaults { record { ends = λ _. tt; panics = λ cause. absurd cause } }
    {
        let header = self as *mut Vec<T, A> as *mut Header<T>;
        unsafe { (*header).len = len };
    }
}
