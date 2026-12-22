// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tables, and typed indices into them.

ghost { use Rattle.core.specs.Lemmas.Traits.Cmp as orders };
ghost { from Rattle.core.specs.Lemmas.Traits.Cmp use list_equal as lists_equiv };
ghost { use Rattle.core.specs.Lemmas.Traits.Hash as hashes };
ghost { use Rattle.core.specs.Lemmas.Traits.PartialCmp as partial_orders };
ghost { from Rattle.core.specs.Lemmas.Traits.PartialCmp use list_equal as lists_per };
ghost { use Rattle.core.specs.Traits.Cmp as order };
ghost { from Rattle.core.specs.Traits.Cmp use list_eq as pointwise };
ghost { use Rattle.core.specs.Traits.Hash as hashing };
ghost { from Rattle.limits.specs.TheConstants use MAX_IDS };
ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from RattleLemmas.Quantifiers use AllZip };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get, set as slice_set };

use std::marker::{Model, PhantomData};

/// An index into an [`IdVec`]. `K` is only a tag, which makes using one table's id in another a
/// type error.
pub struct Id<K> {
    index: u32,
    kind: PhantomData<K>,
}

impl<K> Clone for Id<K> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K> Copy for Id<K> {}

impl<K> std::fmt::Debug for Id<K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Id {{ index: {:?} }}", self.index)
    }
}

impl<K> PartialEq for Id<K> {
    ghost eq = { λ x y. order.is_eq (order.nat_cmp x y) };
    ghost laws = { partial_orders.of_ties orders.nat_total };

    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.index == other.index
    }
}

impl<K> Eq for Id<K> {
    ghost laws = { orders.ties orders.nat_total };
}

impl<K> PartialOrd for Id<K> {
    ghost partial_cmp = { λ x y. Some (order.nat_cmp x y) };
    ghost laws = { partial_orders.of_total orders.nat_total };

    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<K> Ord for Id<K> {
    ghost cmp = { order.nat_cmp };
    ghost total = { orders.nat_total };
    ghost matches_partial_cmp = { λ _ _. refl };
    ghost matches_eq = { λ _ _. refl };

    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.index.cmp(&other.index)
    }
}

impl<K> std::hash::Hash for Id<K> {
    ghost hash = { hashing.unsigned 4 };
    ghost respects_eq = { hashes.of_nats _ };

    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.index.hash(state);
    }
}

impl<K> Model for Id<K> {
    ghost Value = { ℕ };

    ghost Id = {
        λ index kind. index
    };
}

impl<K> Id<K> {
    #[inline]
    pub fn new(index: u32) -> Self
        ensures { result ≡ index }
    {
        Id {
            index,
            kind: PhantomData,
        }
    }

    #[inline]
    pub fn index(self) -> u32
        ensures { result ≡ self }
    {
        self.index
    }
}

/// Ends the process, as running out of memory does. It is only for a table that has used up its ids.
#[cold]
pub fn table_is_full() -> ! {
    std::alloc::out_of_memory()
}

/// A table of `V`s that is indexed by `Id<K>`.
pub struct IdVec<K, V> {
    values: Vec<V>,
    kind: PhantomData<K>,
    ghost invariant: {
        length values ≤ MAX_IDS
    },
}

/// A derive would bound every parameter.
impl<K, V: Drop> Drop for IdVec<K, V> {
    fn drop(&mut self);
}

impl<K, V> Model for IdVec<K, V> {
    ghost Value = { List V };

    ghost IdVec = {
        λ values kind. values
    };
}

impl<K, V> IdVec<K, V> {
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        IdVec {
            values: Vec::new(),
            kind: PhantomData,
        }
    }

    pub fn with_capacity(capacity: usize) -> Self
        ensures { result ≡ [] }
    {
        IdVec {
            values: Vec::with_capacity(capacity),
            kind: PhantomData,
        }
    }

    pub fn into_vec(self) -> Vec<V>
        ensures { result ≡ self }
    {
        let IdVec { values, kind: _ } = self;
        values
    }

    #[inline]
    pub fn len(&self) -> u32
        ensures { result ≡ length self.now }
    {
        self.values.len() as u32
    }

    #[inline]
    pub fn is_empty(&self) -> bool
        ensures { IsTrue result ↔ (self.now ≡ []) }
    {
        self.values.is_empty()
    }

    /// `as_slice`, with a bound for a caller that adds lengths.
    #[inline]
    pub fn as_counted_slice(&self) -> &[V]
        ensures { result.now ≡ self.now }
        ensures few { length result.now < 4294967296 }
    {
        self.values.as_slice()
    }

    #[inline]
    pub fn as_slice(&self) -> &[V]
        ensures { result.now ≡ self.now }
    {
        self.values.as_slice()
    }

    #[inline]
    pub fn get(&self, id: Id<K>) -> Option<&V>
        ensures { option_copied result ≡ slice_get self.now id }
    {
        self.values.get(id.index as usize)
    }

    /// Like `get`, but it takes a proof in place of a bounds check.
    #[inline]
    pub fn at(&self, id: Id<K>) -> &V
        requires { id < length self.now }
        ensures { slice_get self.now id ≡ Some result.now }
    {
        &self.values[id.index as usize]
    }

    #[inline]
    pub fn at_mut(&mut self, id: Id<K>) -> &mut V
        requires { id < length self.old }
        // Once the borrow ends, the table has its last value at `id` and is otherwise unchanged.
        ensures writes_back {
            self.new ≡ slice_set self.old id result.new
        }
        ensures value { slice_get self.old id ≡ Some result.old }
    {
        &mut self.values[id.index as usize]
    }
}

impl<K, V: Drop> IdVec<K, V> {
    pub fn from_vec(values: Vec<V>) -> Self
        ensures { result ≡ values }
    {
        if values.len() > limits::MAX_IDS as usize {
            table_is_full();
        }
        IdVec {
            values,
            kind: PhantomData,
        }
    }

    #[inline]
    pub fn push(&mut self, value: V) -> Id<K>
        ensures id { result ≡ length self.old }
        ensures values { self.new ≡ self.old ++ value ∷ [] }
    {
        let index = self.len();
        if index >= limits::MAX_IDS {
            table_is_full();
        }
        self.values.push(value);
        Id::new(index)
    }

    pub fn truncate(&mut self, len: u32)
        ensures { self.new ≡ take len self.old }
    {
        self.values.truncate(len as usize);
    }

    /// Empties the table and keeps its memory.
    pub fn clear(&mut self)
        ensures { self.new ≡ [] }
    {
        self.values.clear();
    }
}

impl<K, V: Clone> Clone for IdVec<K, V> {
    ghost is_clone = { AllZip V-Clone.is_clone };

    fn clone(&self) -> Self {
        IdVec {
            values: self.values.clone(),
            kind: PhantomData,
        }
    }
}

impl<K, V: PartialEq> PartialEq for IdVec<K, V> {
    ghost eq = { pointwise V-PartialEq.eq };

    ghost laws = {
        record {
          symm = (lists_per (record { symm = V-PartialEq.laws.symm; trans = V-PartialEq.laws.trans; })).symm;
          trans = (lists_per (record { symm = V-PartialEq.laws.symm; trans = V-PartialEq.laws.trans; })).trans; }
    };

    fn eq(&self, other: &Self) -> bool {
        self.values == other.values
    }
}

impl<K, V: Eq> Eq for IdVec<K, V> {
    ghost laws = {
        record {
          refl = (lists_equiv (record { refl = V-Eq.laws.refl; symm = V-Eq.laws.symm; congr = V-Eq.laws.congr; })).refl;
          symm = (lists_equiv (record { refl = V-Eq.laws.refl; symm = V-Eq.laws.symm; congr = V-Eq.laws.congr; })).symm;
          congr = (lists_equiv (record { refl = V-Eq.laws.refl; symm = V-Eq.laws.symm; congr = V-Eq.laws.congr; })).congr; }
    };
}
