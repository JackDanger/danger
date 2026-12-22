// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lending all of a map's entries at once.

use crate::slot::Slot;
use core::marker::{Owns, PhantomData};

/// A `&` to each pair's key and a `&mut` to its value. Unlike a `&mut` to the slots, it can't empty one or change
/// a key. A contract sees those references, in the slots that it still has.
///
/// `T` is `(K, V)`, which its definition can't otherwise name.
pub(super) struct Lent<'a, T, K, V> {
    start: *mut T,
    entries: PhantomData<&'a mut (K, V)>,
}

unsafe impl<'a, T, K, V> Owns for Lent<'a, T, K, V> {
    ghost Value = { List (Option (K × specs.MutValue V)) };
    ghost decode = { specs.lent.decode K-decode V-decode };
    ghost reads_ends = { true };
    ghost definition = { specs.lent.definition T-name K-name V-name lifetime-a };
}

unsafe impl<T: Send, K: Send, V: Send> Send for Lent<'_, T, K, V> {}

unsafe impl<T: Sync, K: Sync, V: Sync> Sync for Lent<'_, T, K, V> {}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] T, #[may_dangle] K, #[may_dangle] V> Drop<
    m,
> for Lent<'a, T, K, V> {
    ghost dropped = { λ it. Lift {0, m} (specs.hash_slots.as_returned it ≡ specs.hash_slots.as_lent it) };

    #[inline]
    fn drop(&mut self);
}

impl<'a, K, V> Lent<'a, (K, V), K, V> {
    #[inline]
    pub(super) fn new(slots: &'a mut [Slot<(K, V)>]) -> Self
        ensures before { specs.hash_slots.as_lent result ≡ slots.old }
        ensures after { specs.hash_slots.as_returned result ≡ slots.new }
    {
        Lent {
            start: slots.as_mut_ptr() as *mut (K, V),
            entries: PhantomData,
        }
    }

    #[inline]
    pub(super) fn take(&mut self, slot: usize) -> (&'a K, &'a mut V)
        requires { specs.hash_slots.is_full self.old slot ≡ true }
        ensures was { specs.slot.get_elem? self.old slot ≡ Some (Some (result.0.now, result.1)) }
        ensures empties { self.new ≡ specs.slot.set self.old slot None }
    {
        unsafe {
            let entry = self.start.add(slot);
            (&(*entry).0, &mut (*entry).1)
        }
    }
}
