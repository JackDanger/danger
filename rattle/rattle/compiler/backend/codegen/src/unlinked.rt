// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A proved build's code, for linking again with the hosted runtime.

use crate::program::link_with_libc;
use crate::{BuildError, fills};
use base::ItemId;
use limits::CompilationConfig;
use link::Rope;
use object::{Batch, Declaration, Object};
use pool::Pool;
use runtime::RuntimeConfig;

/// All of an executable but its runtime.
#[derive(Clone, Drop)]
pub struct Unlinked {
    batches: Vec<Batch>,
    /// What the runtime calls.
    entry: Declaration,
    /// The copies that it first puts behind descriptors.
    copies: Vec<ItemId>,
}

impl Unlinked {
    #[never_panics]
    pub(crate) fn of(batches: &[Batch], entry: &Declaration, copies: &[ItemId]) -> Self {
        Unlinked {
            batches: batches.to_vec(),
            entry: entry.clone(),
            copies: copies.to_vec(),
        }
    }

    /// Links it as a program that libc starts. No theorem covers this.
    #[never_panics]
    pub fn link_hosted(
        self,
        limits: CompilationConfig,
        config: RuntimeConfig,
        foreign_stack: u64,
        pool: &Pool,
    ) -> Result<Rope, BuildError> {
        let objects = vec![Object::from_batches(self.batches, Vec::new())];
        let (fills, _) = fills::of_statics(&objects, self.copies)?;
        fills::check_short(&fills)?;
        link_with_libc(
            objects,
            Some(self.entry),
            &fills,
            limits,
            config,
            foreign_stack,
            pool,
        )
    }
}
