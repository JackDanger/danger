// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A map's entries, while they are moved out or dropped. Its control bytes aren't written.

use crate::collections::hash_table::{Cursor, HashTable};
use crate::slot::Slots;
use core::marker::Model;

/// A contract sees the entries that are left. Its own drop leaks them.
#[derive_where(Drop)]
pub(crate) struct Remains<T> {
    pub(super) table: HashTable,
    pub(super) slots: Slots<T>,
    pub(super) cursor: Cursor,
    pub(super) len: usize,

    ghost is_laid_out: { specs.hash_slots.IsLaidOut (specs.table.is_ahead table cursor) table len slots },
}

impl<T> Model for Remains<T> {
    ghost Value = { List T };
    ghost Remains = { λ _ slots _ _. specs.slot.contents slots };
}

impl<#[may_dangle] T> Remains<T> {
    #[inline]
    pub(super) fn clear(&mut self)
    where
        T: Drop,
        ensures { self.new ≡ [] }
        ensures drops { specs.vec.All self.old T-Drop.dropped }
        total_if { specs.vec.All self.old (T-Drop.drop-total_if this-call) }
        panics_only_if { specs.vec.Any self.old (λ value. T-Drop.drop-allows this-call value panic) }
        spec defaults {
            record { ends = λ bounds _ x _. (bounds.0).0 x; panics = λ cause. inl (inl (cause.1, cause.3)) }
        }
    {
        let mut left = self.len;
        while left > 0 {
            left -= 1;
            let _entry = self.next();
        }
    }

    #[inline]
    pub(super) fn len(&self) -> usize
        ensures { result ≡ length self.now }
    {
        self.len
    }

    #[inline]
    pub(crate) fn next(&mut self) -> Option<T>
        ensures {
            elim result [ None ↦ (self.old ≡ []) × (self.new ≡ []) | Some first ↦ self.old ≡ first ∷ self.new ]
        }
    {
        if self.len == 0 {
            return None;
        }
        let Some(slot) = self.cursor.next(&self.table) else { return None };
        self.len -= 1;
        Some(self.slots.take(slot))
    }
}
