// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The program's allocator. `std` calls it, and each program defines it.
//!
//! Each function has the allowance `fallible_allocations`, so the allocator's crate has to list its methods too.

use core::alloc::{AllocError, Allocator};
use core::marker::{Owns, PhantomData};

unsafe extern "Rattle" {
    /// What the allocator needs to take a block back, besides its bytes.
    pub type Held;

    #[total]
    pub safe fn allocate(size: usize, align: usize) -> Result<*mut u8, AllocError>
        requires { specs.IsAlignment align }
        ensures* { specs.if_ok result-mir (specs.allocated size align) };

    #[total]
    pub unsafe fn deallocate(p: *mut u8, size: usize, align: usize)
        requires* { specs.bytes_at p size }
        requires* { specs.held p size align };

    #[total]
    pub safe fn allocate_zeroed(size: usize, align: usize) -> Result<*mut u8, AllocError>
        requires { specs.IsAlignment align }
        ensures* { specs.if_ok result-mir (specs.zeroed size align) };

    #[total]
    pub unsafe fn reallocate(p: *mut u8, size: usize, new_size: usize, align: usize) -> Result<*mut u8, AllocError>
        ghost prefix: { specs.Prefix }
        requires { specs.IsAlignment align × prefix.size ≤ new_size }
        requires* { specs.starts_with p size prefix }
        requires* { specs.held p size align }
        ensures* { specs.if_ok result-mir (specs.grown prefix new_size align) }
        ensures* { specs.if_err result-mir [ specs.starts_with p size prefix, specs.held p size align ] };
}

/// The right to give a block back to an `A`. A program defines `Held` as this. Only proofs have one.
pub struct Lease<A: Allocator>(PhantomData<A>);

unsafe impl<A: Allocator> Send for Lease<A> {}

unsafe impl<A: Allocator> Owns for Lease<A> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.leased_from A-Allocator.heap A-Allocator.Extra };
}
