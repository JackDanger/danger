// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tree whose keys ascend.

use super::RawMap;
use core::marker::Model;

/// A contract sees its shape, which a `BTreeMap`'s doesn't. So what holds a `Position` borrows this.
#[keyed_by(Ord)]
pub(crate) struct Sorted<K: Ord, V> {
    pub(crate) raw: RawMap<K, V>,

    pub(crate) ghost valid: { specs.raw_tree.IsValid K-Ord.cmp raw },
}

impl<K: Ord, V> Model for Sorted<K, V> {
    ghost Value = { specs.raw_tree.RawMap K V };
    ghost Sorted = { λ raw. raw };
}

unsafe impl<#[may_dangle] K: Drop, #[may_dangle] V: Drop> Drop for Sorted<K, V>
where
    K: Ord,
{
    ghost dropped = { λ it. specs.dropping.AllEntries it.entries K-Drop.dropped V-Drop.dropped };

    #[inline]
    fn drop(&mut self)
        total_if {
            specs.dropping.AllEntries self.entries (K-Drop.drop-total_if this-call) (V-Drop.drop-total_if this-call)
        }
        panics_only_if {
            specs.dropping.AnyPanics self.entries (K-Drop.drop-allows this-call) (V-Drop.drop-allows this-call)
        }
        spec defaults {
            record {
                ends = λ bounds _ it _. ((bounds.0).0 it.0, (bounds.1.0).0 it.1);
                panics = λ (_, it, _, cause). elim cause [
                    | inl key ↦ inl (inl (it.0, key))
                    | inr value ↦ inr (inl (inl (it.1, value)))
                ];
            }
        };
}
