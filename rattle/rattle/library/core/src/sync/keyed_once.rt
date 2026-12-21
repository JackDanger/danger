// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::cell::{Seen, UnsafeCell};
use crate::intrinsics;
use crate::marker::{Model, Owns, PhantomData};
use super::set_once::{EMPTY, FILLING, FULL};

/// What a value in a `KeyedOnce` has to do with that cell's key.
pub trait Suits<K> {
    ghost suits: { K → Self → Type 0 };
}

/// A `SetOnce` that is made for a key, and holds only a value that suits it. The key takes no room.
///
/// A contract sees only the key, so a struct's ghost field can tie that to its other fields.
#[derive(Drop)]
#[keyed_by(Suits)]
pub struct KeyedOnce<K, T: Suits<K>>(EntryOnce<Entry<K, T>>);

impl<K, T: Suits<K>> Model for KeyedOnce<K, T> {
    ghost Value = { K };

    ghost KeyedOnce = { λ entry. entry.key.1 };
}

impl<K, T: Suits<K>> KeyedOnce<K, T> {
    #[inline]
    pub fn new(key: &K) -> KeyedOnce<K, T>
        ensures { result ≡ key.now }
    {
        KeyedOnce(EntryOnce::new(key))
    }

    #[inline]
    pub fn get(&self) -> Option<&T>
        ensures { (it : _) → result ≡ Some it → T-Suits.suits self.now it.now }
    {
        match self.0.filled() {
            Some(Some(entry)) => Some(&entry.value),
            _ => None,
        }
    }

    /// The value comes back if an earlier call has set it, or has begun to.
    pub fn set(&self, value: T) -> Result<&T, T>
        requires { T-Suits.suits self.now value }
        ensures set { (it : _) → result ≡ Ok it → it.now ≡ value }
        ensures refused { (it : T) → result ≡ Err it → it ≡ value }
    {
        let key = self.0.key();
        match self.0.fill(Entry { key, value }) {
            Ok(slot) => match slot {
                Some(entry) => Ok(&entry.value),
                None => unreachable!(),
            },
            Err(Entry { key: _, value }) => Err(value),
        }
    }
}

/// An `impl Owns` can't cite `Suits`. So this does, and the cell only keeps `key` the same.
#[derive(Drop)]
#[keyed_by(Suits)]
struct Entry<K, T: Suits<K>> {
    key: Seen<K>,
    value: T,
    ghost suits_its_key: { T-Suits.suits key.1 value },
}

/// A contract sees an entry, of which only the first field means anything.
struct EntryOnce<E> {
    state: UnsafeCell<u32>,
    slot: UnsafeCell<Option<E>>,
}

unsafe impl<E> Owns for EntryOnce<E> {
    ghost Value = { E };
    ghost decode = { E-decode };
    ghost agrees = { true };
    ghost definition = { specs.keyed_once.definition Self-mir E-name };
}

unsafe impl<E: Send> Send for EntryOnce<E> {}

unsafe impl<E: Send + Sync> Sync for EntryOnce<E> {}

impl<K, T: Suits<K>> EntryOnce<Entry<K, T>> {
    #[inline]
    fn new(key: &K) -> EntryOnce<Entry<K, T>>
        ensures { result.key.1 ≡ key.now }
    {
        EntryOnce { state: UnsafeCell(EMPTY), slot: UnsafeCell(None) }
    }

    #[inline]
    fn key(&self) -> Seen<K>
        ensures { result ≡ self.now.key }
    {
        Seen(PhantomData)
    }

    #[inline]
    fn filled(&self) -> Option<&Option<Entry<K, T>>>
        ensures {
            (slot : _) (entry : _) → result ≡ Some slot → slot.now ≡ Some entry
            → entry.key ≡ self.now.key
        }
    {
        if unsafe { intrinsics::atomic_load(&raw const self.state as *const u32) } == FULL {
            Some(unsafe { &*(&raw const self.slot as *const Option<Entry<K, T>>) })
        } else {
            None
        }
    }

    fn fill(&self, entry: Entry<K, T>) -> Result<&Option<Entry<K, T>>, Entry<K, T>>
        requires { entry.key ≡ self.now.key }
        ensures set { (slot : _) → result ≡ Ok slot → slot.now ≡ Some entry }
        ensures refused { (it : _) → result ≡ Err it → it ≡ entry }
    {
        let state = &raw const self.state as *mut u32;
        let slot = &raw const self.slot as *mut Option<Entry<K, T>>;
        unsafe {
            if intrinsics::compare_exchange(state, EMPTY, FILLING) != EMPTY {
                return Err(entry);
            }
            intrinsics::store(slot, Some(entry));
            intrinsics::atomic_store(state, FULL);
            Ok(&*(&raw const self.slot as *const Option<Entry<K, T>>))
        }
    }
}

unsafe impl<#[may_dangle] E: Drop> Drop for EntryOnce<E> {
    fn drop(&mut self);

    #[inline]
    const fn drops_nothing() -> bool {
        E::drops_nothing()
    }
}
