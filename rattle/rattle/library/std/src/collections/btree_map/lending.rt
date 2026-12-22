// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lending the values between two gaps, from both ends.

ghost { from Rattle.std.specs.Collections.Nodes.Lent use LendsFirst, LendsLast };
ghost { from Rattle.std.specs.Collections.RawTree use KeepsKeys, lent, place };

use super::ranges::Entries;
use super::{Position, RawMap};
use crate::intrinsics;
use core::marker::{Owns, PhantomData};

/// It shares the nodes with its walk, which reads no key or value, and holds a borrow of each entry that is left.
pub(super) struct EntriesMut<'a, K, V> {
    walk: Entries<'a, K, V>,
    /// The `&mut` keeps `K` and `V` invariant. `Address` is named so that the proofs can use its ownership.
    entries: PhantomData<(&'a mut (K, V), Address)>,
}

unsafe impl<'a, K, V> Owns for EntriesMut<'a, K, V> {
    ghost Value = { specs.MutValue (List (K × V)) };
    ghost decode = { specs.lent_nodes.decode K-decode V-decode };
    ghost reads_ends = { true };
    ghost definition = { specs.lent_nodes.definition K-name V-name lifetime-a };
}

unsafe impl<K: Send, V: Send> Send for EntriesMut<'_, K, V> {}

unsafe impl<K: Sync, V: Sync> Sync for EntriesMut<'_, K, V> {}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] K, #[may_dangle] V> Drop<m> for EntriesMut<
    'a,
    K,
    V,
> {
    ghost dropped = { λ it. Lift {0, m} (it.new ≡ it.old) };

    #[inline]
    fn drop(&mut self);
}

impl<'a, K, V> EntriesMut<'a, K, V> {
    #[inline(always)]
    pub(super) fn new(map: &'a mut RawMap<K, V>) -> Self
        ensures lends { result ≡ lent map }
        ensures keeps { KeepsKeys map.old map.new }
    {
        EntriesMut {
            walk: Entries::new(map),
            entries: PhantomData,
        }
    }

    #[inline(always)]
    pub(super) fn between(map: &'a mut RawMap<K, V>, start: Position, end: Position) -> Self
        ensures lends {
            specs.slice.LendsBetween (lent map) (place map.old start.field-0) (place map.old end.field-0) result
        }
        ensures as_many { length result.new ≡ length result.old }
        ensures keeps { KeepsKeys map.old map.new }
    {
        EntriesMut {
            walk: Entries::between(map, start, end),
            entries: PhantomData,
        }
    }

    #[inline(always)]
    pub(super) fn next(&mut self) -> Option<(&'a K, &'a mut V)>
        ensures { LendsFirst self.old result self.new }
    {
        unsafe { intrinsics::retype(self.walk.next()) }
    }

    #[inline(always)]
    pub(super) fn next_back(&mut self) -> Option<(&'a K, &'a mut V)>
        ensures { LendsLast self.old result self.new }
    {
        unsafe { intrinsics::retype(self.walk.next_back()) }
    }
}

/// What the proofs give the walk as the type of a key or a value. A `&` to one says where it points, and can't be read.
struct Address;

unsafe impl Owns for Address {
    ghost Value = { Unit {0} };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.lent_nodes.address };
}

unsafe impl Send for Address {}

unsafe impl Sync for Address {}
