// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a map does with a key, given how that compares with each of its own. It is safe and total for any comparison.
//!
//! Each goes down once. A change that splits or merges a node then starts again from the root, by position.

ghost { from Rattle.std.specs.Collections.BTree use Ascends, altered, lookup, lookup_key };
ghost { from Rattle.std.specs.Collections.Nodes.Balance use IsTree };
ghost {
  from Rattle.std.specs.Collections.Nodes.Spots use AltersAt, IsIn, IsRight, LendsRow, spot_of
};
ghost { from Rattle.std.specs.Collections.Nodes use key_of, shape_of, value_of };
ghost {
  from Rattle.std.specs.Collections.RawTree use Alters, IsLookup, IsValid, Lends, Locates, Searches
};

use super::node::{MOST, Node};
use super::position::Path;
use super::raw::{one_fewer, one_more};
use super::row::Row;
use super::search::{NO_TREND, Trend, search_along, search_by};
use super::{Position, RawMap};
use crate::collections::focus::Held;
use crate::collections::ord_key::{Key, Order, Sought};
use crate::vec;
use core::mem;

impl<K, V> RawMap<K, V> {
    #[inline]
    pub(crate) fn get_by<S: Sought<K>>(&self, sought: S) -> Option<(&K, &V)>
        ensures {
            (cmp : _) (query : _) → Searches (S-Sought.gives sought) cmp query → IsValid cmp self.now
            → IsLookup query self.now.entries result
        }
    {
        look_up(&self.root, self.len, sought)
    }

    #[inline]
    pub(crate) fn get_mut_by<S: Sought<K>>(&mut self, sought: S) -> Option<&mut V>
        ensures {
            (cmp : _) (query : _) → Searches (S-Sought.gives sought) cmp query → IsValid cmp self.old
            → Lends cmp self.old self.new query result
        }
    {
        let (row, place, _, _) = find_mut(&mut self.root, NO_TREND, self.len, sought);
        let Ok(index) = place else { return None };
        Some(row.at_mut(index).1)
    }

    /// Lends the equal key's entry, and writes its position. If there is none, it writes the gap where the key belongs.
    #[inline]
    pub(super) fn hold_by<S: Sought<K>>(
        &mut self,
        sought: S,
        position: &mut Position,
    ) -> Option<Held<'_, K, V>>
        ensures {
            (cmp : _) (query : _) → Searches (S-Sought.gives sought) cmp query → IsValid cmp self.old
            → IsValid cmp self.new × Locates query self.old self.new position.new.field-0 result
        }
    {
        let (row, place, found, _) = find_mut(&mut self.root, NO_TREND, self.len, sought);
        *position = found;
        let Ok(index) = place else { return None };
        Some(row.hold(index))
    }
}

impl<K: Drop, V: Drop> RawMap<K, V> {
    /// If the key is present, this keeps the stored key and returns the old value.
    ///
    /// It stays a call, since O3 would otherwise store a whole value for a `None`.
    #[inline(never)]
    pub(crate) fn insert_by<O: Order<K>>(&mut self, key: K, value: V, order: O) -> Option<V>
        ensures {
            (cmp : _) → Searches (λ stored. O-Order.gives (record { now = key }, stored)) cmp (cmp key)
            → IsValid cmp self.old
            → (result ≡ lookup (cmp key) self.old.entries)
              × Alters cmp self.old self.new (cmp key) (Some (key, value)) (Some value)
        }
        ensures drops { (old : V) → result ≡ Some old → K-Drop.dropped key }
    {
        let (row, place, gap, _) = find_mut(
            &mut self.root,
            self.insertions,
            self.len,
            Key(&key, order),
        );
        let index = match place {
            Ok(index) => return Some(mem::replace(row.at_mut(index).1, value)),
            Err(index) => index,
        };

        let count = row.len();
        self.insertions = self.insertions.after(index, count);
        if count >= MOST {
            self.insert_at(gap, (key, value));
            return None;
        }
        row.insert(index, key, value);
        self.len = one_more(self.len);
        None
    }

    /// If the key is present, this replaces it too, and returns the old key.
    #[inline]
    pub(crate) fn replace_by<O: Order<K>>(&mut self, key: K, value: V, order: O) -> Option<K>
        ensures {
            (cmp : _) → Searches (λ stored. O-Order.gives (record { now = key }, stored)) cmp (cmp key)
            → IsValid cmp self.old
            → (result ≡ lookup_key (cmp key) self.old.entries) × IsValid cmp self.new
              × (self.new.entries
                  ≡ altered (cmp key) (Some (key, value)) (Some value) (altered (cmp key) None None self.old.entries))
        }
    {
        let (row, place, gap, _) = find_mut(
            &mut self.root,
            self.insertions,
            self.len,
            Key(&key, order),
        );
        let index = match place {
            Ok(index) => return Some(row.replace(index, (key, value)).0),
            Err(index) => index,
        };
        self.insertions = self.insertions.after(index, row.len());
        self.insert_and_lend(gap, key, value);
        None
    }

    #[inline]
    pub(crate) fn remove_by<S: Sought<K>>(&mut self, sought: S) -> Option<(K, V)>
        ensures {
            (cmp : _) (query : _) → Searches (S-Sought.gives sought) cmp query → IsValid cmp self.old
            → (key_of result ≡ lookup_key query self.old.entries) × (value_of result ≡ lookup query self.old.entries)
              × Alters cmp self.old self.new query None None
        }
    {
        if self.len == 0 {
            return None;
        }
        let least = self.root.least_in_leaf();
        let (row, place, position, is_leaf) = find_mut(
            &mut self.root,
            self.removals,
            self.len,
            sought,
        );
        let Ok(index) = place else { return None };

        let count = row.len();
        self.removals = self.removals.after(index, count - 1);
        if is_leaf && count > least {
            self.len = one_fewer(self.len);
            return Some(row.remove(index));
        }
        Some(self.remove_at(position))
    }
}

#[inline(always)]
fn look_up<'a, K, V, S: Sought<K>>(
    root: &'a Node<K, V>,
    total: usize,
    sought: S,
) -> Option<(&'a K, &'a V)>
    requires { IsTree (shape_of root.now) }
    ensures {
        (cmp : _) (query : _) → Searches (S-Sought.gives sought) cmp query → Ascends cmp root.now.all
        → IsLookup query root.now.all result
    }
{
    let mut node = root;
    loop {
        let index = match search_by(&node.entries, total, sought) {
            Ok(index) => return Some(node.entries.at(index)),
            Err(index) => index,
        };
        if node.children.len() == 0 {
            return None;
        }
        node = vec::at(&node.children, index);
    }
}

/// The row that has the key, or else that of the leaf where it belongs. Then its place there and in the tree, and
/// whether the row is a leaf's.
#[inline(always)]
pub(super) fn find_mut<'a, K, V, S: Sought<K>>(
    root: &'a mut Node<K, V>,
    trend: Trend,
    total: usize,
    sought: S,
) -> (&'a mut Row<K, V>, Result<usize, usize>, Position, bool)
    requires { IsTree (shape_of root.old) }
    ensures inside { spot_of result.1 ≤ 2 * length result.0.old }
    ensures leaf { (index : ℕ) → result.1 ≡ Err index → result.3 ≡ true }
    ensures lends { LendsRow root result.0 result.3 }
    ensures names { IsIn root.old result.0.old result.1 result.2.field-0 }
    ensures right {
        (cmp : _) (query : _) → Searches (S-Sought.gives sought) cmp query → Ascends cmp root.old.all
        → IsRight query root.old result.0.old result.1 result.2.field-0 × AltersAt query root result.0 result.1 result.3
    }
{
    let mut node = root;
    let mut path = Path::root();
    loop {
        let is_leaf = node.children.len() == 0;
        let index = match search_along(&node.entries, trend, total, sought) {
            Ok(index) => return (&mut node.entries, Ok(index), path.after(index + 1), is_leaf),
            Err(index) => index,
        };
        if is_leaf {
            return (&mut node.entries, Err(index), path.after(index), true);
        }
        node = vec::at_mut(&mut node.children, index);
        path = path.to_child(index);
    }
}
