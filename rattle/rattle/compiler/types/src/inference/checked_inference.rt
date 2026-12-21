// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An inference as the driver holds it between passes.

ghost { from Rattle.types.specs.Closure.Closed use Knows };

use crate::proved::Inference;
use crate::{Checkpoint, Head, Item, Table, Ty, UnknownKind};
use base::SmallVec;

/// It has some methods of [`Inference`] that need no proof.
#[derive(Drop)]
pub struct CheckedInference {
    pub inner: Inference,
}

impl CheckedInference {
    pub fn new() -> Self
        ensures { (items : _) → Knows items result.inner.table }
    {
        CheckedInference {
            inner: Inference::new(),
        }
    }

    #[inline(always)]
    pub fn proved(&self) -> &Inference {
        &self.inner
    }

    #[inline(always)]
    pub fn proved_mut(&mut self) -> &mut Inference {
        &mut self.inner
    }

    #[inline(always)]
    pub fn clear(&mut self)
        ensures { (items : _) → Knows items self.new.inner.table }
    {
        self.inner.clear();
    }

    #[inline(always)]
    pub fn has_named_impls(&self) -> bool {
        self.inner.has_named_impls()
    }

    #[inline(always)]
    pub fn checkpoint(&self) -> Checkpoint {
        self.inner.checkpoint()
    }

    #[inline(always)]
    pub fn rewind(&mut self, to: Checkpoint) {
        self.inner.rewind(to);
    }

    #[inline(always)]
    pub fn count(&self) -> u32 {
        self.inner.count()
    }

    #[inline(always)]
    pub fn leaf(&mut self, head: Head) -> Ty {
        self.inner.leaf(head)
    }

    #[inline(always)]
    pub fn fresh(&mut self, kind: UnknownKind) -> Ty {
        self.inner.fresh(kind)
    }

    #[inline(always)]
    pub fn fresh_arguments(&mut self, item: &Item) -> SmallVec<Ty>
        ensures { length result ≡ length item.now.generics.parameters }
    {
        self.inner.fresh_arguments(item)
    }

    #[inline(always)]
    pub fn is_settled(&self) -> bool {
        self.inner.is_settled()
    }

    #[inline(always)]
    pub fn default_numbers(&mut self) {
        self.inner.default_numbers();
    }
}
