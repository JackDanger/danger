// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.engine.specs.Table use Table };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::key::QueryKey;

/// A program's keys and values, the contracts of its queries, and when a value counts as the same.
pub trait Rules: Drop + Send + Sync {
    type Key: QueryKey + Send + Sync;

    type Value: Drop + Send + Sync;

    /// This key may be set to this value, as an input.
    ghost can_set: { Self-Key → Self-Value → Type 0 };

    /// Having read this table, the query may return this value.
    ghost computes: { Table Self-Key Self-Value → Self-Key → Self-Value → Type 0 };

    /// Having read this table, the first query can't go on without the second.
    ghost needs: { Table Self-Key Self-Value → Self-Key → Self-Key → Type 0 };

    /// The first key may be asked for only once the second is set. An input is never unset.
    ///
    /// A key that presumes itself is never run.
    ghost presumes: { Self-Key → Self-Key → Type 0 };

    /// The first key may hold this value only once the second is set, as where the value names it.
    ghost names: { Self-Key → Self-Value → Self-Key → Type 0 };

    /// Whether the engine can keep `old` in place of `new`, and so not rerun the queries that read it.
    fn is_unchanged(key: Self::Key, old: &Self::Value, new: &Self::Value) -> bool
        ensures {
            IsTrue result
            → (reads : _) → computes reads key new.now
            → computes reads key old.now
        };
}
