// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Stands in for `std`, so that what the samples measure changes only with the compiler. It has
//! what they use and nothing more.

pub mod alloc;
pub mod boxed;
mod intrinsics;
pub mod io;
pub mod sync;
pub mod thread;

pub mod prelude {
    pub use crate::boxed::Box;
}
