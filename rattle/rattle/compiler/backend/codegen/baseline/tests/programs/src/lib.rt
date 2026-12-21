// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Programs for testing a backend against the interpreter: random ones, and deep recursions.

mod aborts;
mod build;
mod check;
mod deep;
mod dense;
mod dense_memory;
mod generator;
mod items;
mod kernels;
mod memory;
mod moves;
mod operators;
mod optimized;
mod orderings;
mod program;
mod random;
mod rows;
mod scalars;
mod scopes;
mod statements;
mod statics;
mod types;
mod values;
mod vectors;

pub use build::{Backend, Unbuilt, executable};
pub use check::{Sample, descent, interpret, is_tested, orderings, samples, save};
pub use deep::Descent;
pub use dense::FIRST_DENSE_SEED;
pub use items::generate;
pub use optimized::FIRST_O3_SEED;
pub use program::{Fixed, Program};
pub use scopes::FIRST_SCOPE_SEED;
