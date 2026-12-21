// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::cell::UnsafeCell;
use crate::intrinsics;
use crate::marker::{Model, Owns, PhantomData};

/// What all the values of one `KeyedCell` have in common.
pub trait HasKey {
    ghost Key: { Type 0 };

    ghost key: { Self → Key };
}

/// A `Cell` whose values all have the same key. It has the size of a `T`.
///
/// A contract sees only `.first`, the value that it was made with. What it holds now has that one's key, so a
/// struct's ghost field can tie the key to its other fields.
#[derive(Drop)]
#[keyed_by(HasKey)]
pub struct KeyedCell<T: HasKey>(EntryCell<Entry<T>>);

impl<T: HasKey> Model for KeyedCell<T> {
    ghost Value = { specs.keyed_cell.FirstValue T };

    ghost KeyedCell = { λ entry. record { first = entry.first.1 } };
}

impl<T: HasKey> KeyedCell<T> {
    #[inline]
    pub fn new(value: T) -> KeyedCell<T>
        ensures { result.first ≡ value }
    {
        let first = Seen::of(&value);
        KeyedCell(EntryCell::new(Entry { first, value }))
    }

    #[inline]
    pub fn into_inner(self) -> T
        ensures { T-HasKey.key result ≡ T-HasKey.key self.first }
    {
        let KeyedCell(cell) = self;
        let Entry { first: _, value } = cell.into_inner();
        value
    }

    #[inline]
    pub fn replace(&self, value: T) -> T
        requires { T-HasKey.key value ≡ T-HasKey.key self.now.first }
        ensures { T-HasKey.key result ≡ T-HasKey.key self.now.first }
    {
        let first = self.0.first();
        let Entry { first: _, value } = self.0.replace(Entry { first, value });
        value
    }
}

/// An `impl Owns` can't cite `HasKey`. So this does, and the cell only keeps `first` the same.
#[derive(Drop)]
#[keyed_by(HasKey)]
struct Entry<T: HasKey> {
    first: Seen<T>,
    value: T,
    ghost has_its_key: { T-HasKey.key value ≡ T-HasKey.key first.1 },
}

/// It owns nothing. A contract sees the model and the value that some `T` had. A proof by hand in any crate
/// can pick which.
#[derive_where(Drop)]
pub struct Seen<T>(pub(crate) PhantomData<*mut T>);

unsafe impl<T> Owns for Seen<T> {
    ghost Value = { specs.keyed_cell.Model × T };
    ghost decode = { λ ends model. (model, T-decode ends model) };
    ghost agrees = { true };
    ghost definition = { specs.keyed_cell.owns_nothing };
}

unsafe impl<T> Send for Seen<T> {}

unsafe impl<T> Sync for Seen<T> {}

impl<T> Clone for Seen<T> {
    ghost is_clone = { specs.clone.Equal };
    ghost exact = { specs.clone.always };

    #[inline]
    fn clone(&self) -> Self {
        Seen(PhantomData)
    }
}

impl<T> Seen<T> {
    #[inline]
    pub fn of(value: &T) -> Seen<T>
        ensures { result.1 ≡ value.now }
    {
        Seen(PhantomData)
    }
}

/// A contract sees the entry that it was made of.
struct EntryCell<E> {
    value: UnsafeCell<E>,
}

unsafe impl<E> Owns for EntryCell<E> {
    ghost Value = { E };
    ghost decode = { E-decode };
    ghost agrees = { true };
    ghost definition = { specs.keyed_cell.definition Self-mir E-name };
}

unsafe impl<E: Send> Send for EntryCell<E> {}

impl<E> EntryCell<E> {
    #[inline]
    fn new(value: E) -> EntryCell<E>
        ensures { result ≡ value }
    {
        EntryCell { value: UnsafeCell(value) }
    }
}

impl<T: HasKey> EntryCell<Entry<T>> {
    #[inline]
    fn first(&self) -> Seen<T>
        ensures { result ≡ self.now.first }
    {
        Seen(PhantomData)
    }

    #[inline]
    fn into_inner(self) -> Entry<T>
        ensures { result.first ≡ self.first }
    {
        let EntryCell { value } = self;
        let UnsafeCell(content) = value;
        content
    }

    #[inline]
    fn replace(&self, value: Entry<T>) -> Entry<T>
        requires { value.first ≡ self.now.first }
        ensures { result.first ≡ self.now.first }
    {
        let place = &raw const self.value as *mut Entry<T>;
        let old = unsafe { intrinsics::load(place) };
        unsafe { intrinsics::store(place, value) };
        old
    }
}

unsafe impl<#[may_dangle] E: Drop> Drop for EntryCell<E> {
    fn drop(&mut self)
        total_if { (value : E) → E-Drop.drop-total_if this-call value }
        panics_only_if { (value : E) × E-Drop.drop-allows this-call value panic }
        spec defaults { record { ends = λ bounds. (bounds.0).0; panics = λ cause. inl (inl cause) } };

    #[inline]
    const fn drops_nothing() -> bool {
        E::drops_nothing()
    }
}
