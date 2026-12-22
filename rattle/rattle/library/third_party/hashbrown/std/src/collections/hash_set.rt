// Modified by Anthropic, 2026-12-14

//! A set that finds a key by its hash. It is a map with no values.

mod methods;

pub use crate::collections::set_operations::{
    Selected as Difference, Selected as Intersection, Selected as SymmetricDifference, Selected as Union,
};
pub use methods::ExtractIf;

use crate::alloc::AllocError;
use crate::collections::hash_map::{self, HashMap, likely_new};
use crate::collections::halves::Firsts;
use crate::collections::{HashKey, HashQuery};
use crate::fmt::{self, Debug, Formatter};
use core::clone::ExactClone;
use core::hash::{BuildHasher, FoldState, Hash};
use core::marker::Model;
use core::ops::{BitAnd, BitOr, BitXor, Sub};

pub type Iter<'a, K> = hash_map::Keys<'a, K, ()>;
pub type IntoIter<K> = hash_map::IntoKeys<K, ()>;
pub type Drain<'a, K> = IntoIter<K>;

#[keyed_by(Eq, Hash, BuildHasher)]
pub struct HashSet<K: Hash, S: BuildHasher = FoldState> {
    pub(crate) map: HashMap<K, (), S>,
}

impl<K: Hash, S: BuildHasher> Model for HashSet<K, S> {
    ghost Value = { specs.hashed.Set K };
    ghost HashSet = { λ map. map };
}

unsafe impl<#[may_dangle] K: Drop, #[may_dangle] S: Drop> Drop for HashSet<K, S>
where
    K: Hash,
    S: BuildHasher,
{
    ghost dropped = { λ it. specs.vec.All (specs.hashed.entries it) (λ entry. K-Drop.dropped entry.0) };

    #[inline]
    fn drop(&mut self)
        total_if {
            specs.vec.All (specs.hashed.entries self) (λ entry. K-Drop.drop-total_if this-call entry.0)
            × ((hasher : S) → S-Drop.drop-total_if this-call hasher)
        }
        panics_only_if {
            specs.vec.Any (specs.hashed.entries self) (λ entry. K-Drop.drop-allows this-call entry.0 panic)
            ⊎ ((hasher : S) × S-Drop.drop-allows this-call hasher panic)
        }
        spec defaults {
            record {
                ends = λ bounds. (λ _ it _. (bounds.0).0 it.0, (bounds.1.0).0);
                panics = elim [ inl (_, it, _, key) ↦ inl (inl (it.0, key)) | inr hasher ↦ inr (inl (inl hasher)) ];
            }
        };
}

impl<K: Hash + Clone + ExactClone, S: BuildHasher + Clone> Clone for HashSet<K, S> {
    ghost is_clone = { λ original clone. specs.clone.IsEquality K-Clone.is_clone → clone ≡ original };
    ghost exact = { specs.clone.given K-Clone.exact λ keys _ _ it. it keys };

    fn clone(&self) -> Self {
        HashSet { map: self.map.clone() }
    }
}

impl<K: Hash> HashSet<K> {
    pub fn new() -> Self
        ensures { specs.hashed.IsEmptySet result }
    {
        HashSet::with_hasher(FoldState)
    }

    pub fn with_capacity(capacity: usize) -> Self
        ensures { specs.hashed.IsEmptySet result }
    {
        HashSet::with_capacity_and_hasher(capacity, FoldState)
    }
}

impl<K: Hash, S: BuildHasher> HashSet<K, S> {
    pub const fn with_hasher(hasher: S) -> Self
        ensures { specs.hashed.IsEmptySet result }
    {
        HashSet { map: HashMap::with_hasher(hasher) }
    }

    pub fn with_capacity_and_hasher(capacity: usize, hasher: S) -> Self
        ensures { specs.hashed.IsEmptySet result }
    {
        HashSet { map: HashMap::with_capacity_and_hasher(capacity, hasher) }
    }

    pub fn hasher(&self) -> &S {
        self.map.hasher()
    }

    pub fn len(&self) -> usize
        ensures size { result ≡ specs.hashed.size self.now }
        ensures entries {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.hashed.size self.now ≡ length (specs.hashed.entries self.now)
        }
        ensures is_set {
            specs.hashed.IsKept K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.now
        }
    {
        self.map.len()
    }

    pub fn is_empty(&self) -> bool
        ensures size { result ≡ eqb (specs.hashed.size self.now) 0 }
        ensures entries {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.hashed.size self.now ≡ length (specs.hashed.entries self.now)
        }
        ensures is_set {
            specs.hashed.IsKept K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.now
        }
    {
        self.map.is_empty()
    }

    pub fn iter(&self) -> Iter<'_, K>
        ensures keys { result ≡ specs.counted.firsts (specs.hashed.entries self.now) }
        ensures fits { length result < 2 ^ 64 }
    {
        self.map.keys()
    }

    pub fn clear(&mut self)
    where
        K: Drop,
        ensures { specs.hashed.IsEmptySet self.new }
    {
        self.map.clear();
    }

    pub fn contains<Q: HashQuery>(&self, key: Q) -> bool
    where
        K: HashKey<Q>,
        S: BuildHasher,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → result ≡ specs.hashed.has self.now (specs.against Q-PartialEq.eq K-Borrow.borrowed key)
        }
    {
        self.map.contains_key(key)
    }

    pub fn get<Q: HashQuery>(&self, key: Q) -> Option<&K>
    where
        K: HashKey<Q>,
        S: BuildHasher,
        ensures {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.hashed.referent result
              ≡ specs.hashed.lookup_key self.now (specs.against Q-PartialEq.eq K-Borrow.borrowed key)
        }
    {
        Some(self.map.get_key_value(key)?.0)
    }

    pub fn remove<Q: HashQuery>(&mut self, key: Q) -> bool
    where
        K: HashKey<Q>,
        S: BuildHasher,
        K: Drop,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            let test = specs.against Q-PartialEq.eq K-Borrow.borrowed key in
            specs.hash.IsFunction hashes
            → (result ≡ specs.hashed.has self.old test)
              × specs.hashed.Deletes K-PartialEq.eq hashes test self.old self.new
        }
    {
        self.map.remove(key).is_some()
    }

    pub fn retain<F: FnMut(&K) -> bool + Unconditional + Drop>(&mut self, mut keep: F)
    where
        K: Drop,
        ensures value {
            specs.visiting.InAnyOrder (specs.vec.Retains F-FnMut.post keep)
              (specs.counted.firsts self.old) (specs.counted.firsts self.new)
        }
        ensures was_set {
            specs.hashed.IsKept K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.old
        }
        ensures is_set {
            specs.hashed.IsKept K-PartialEq.eq (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash) self.new
        }
    {
        self.map.retain(move |key: &K, _value: &mut ()| -> bool
            ensures { F-FnMut.post keep key result after.keep }
        {
            keep(key)
        });
    }

    /// The set is empty at once, and gets a new table of the same capacity.
    pub fn drain(&mut self) -> Drain<'_, K>
        ensures { (result ≡ specs.hashed.entries self.old) × specs.hashed.IsEmptySet self.new }
        ensures fits { length result < 2 ^ 64 }
    {
        self.map.drain_keys()
    }
}

impl<K: Hash + Eq, S: BuildHasher> HashSet<K, S> {
    pub fn reserve(&mut self, additional: usize)
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes → specs.hashed.IsSameMap K-PartialEq.eq hashes self.old self.new
        }
    {
        self.map.reserve(additional);
    }

    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocError>
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes → specs.hashed.IsSameMap K-PartialEq.eq hashes self.old self.new
        }
    {
        self.map.try_reserve(additional)
    }

    /// Returns whether the key is new. If it isn't, the stored key stays.
    pub fn insert(&mut self, key: K) -> bool
    where
        K: Drop,
        ensures {
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes
            → (result ≡ not (specs.hashed.has self.old (K-PartialEq.eq key)))
              × specs.hashed.Adds K-PartialEq.eq hashes key self.old self.new
        }
    {
        self.map.insert(key, ()).is_none()
    }

    pub fn is_subset(&self, other: &HashSet<K, S>) -> bool
        ensures {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → ((result ≡ true) ↔ specs.set_operations.IsSubset K-PartialEq.eq self.now other.now)
        }
    {
        self.len() <= other.len() && self.difference(other).next().is_none()
    }

    pub fn is_superset(&self, other: &HashSet<K, S>) -> bool
        ensures {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → ((result ≡ true) ↔ specs.set_operations.IsSubset K-PartialEq.eq other.now self.now)
        }
    {
        other.is_subset(self)
    }

    pub fn is_disjoint(&self, other: &HashSet<K, S>) -> bool
        ensures {
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → ((result ≡ true) ↔ specs.set_operations.AreDisjoint K-PartialEq.eq self.now other.now)
        }
    {
        self.intersection(other).next().is_none()
    }
}

impl<K: Hash + Eq, S: BuildHasher> PartialEq for HashSet<K, S> {
    ghost eq = { specs.hashed.set_eq K-PartialEq.eq };

    fn eq(&self, other: &Self) -> bool {
        self.map == other.map
    }
}

impl<K: Hash + Eq, S: BuildHasher> Eq for HashSet<K, S> {}

impl<K: Hash + Debug, S: BuildHasher> Debug for HashSet<K, S> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

impl<K: Hash, S: BuildHasher + Default> Default for HashSet<K, S> {
    ghost is_default = { specs.hashed.IsEmptySet };

    fn default() -> HashSet<K, S> {
        HashSet::with_hasher(S::default())
    }
}

impl<K: Hash + Eq + Drop, const N: usize> From<[K; N]> for HashSet<K> {
    ghost from_gives = {
        λ items set. (key : K)
            → specs.hashed.has set (K-PartialEq.eq key) ≡ specs.hashed.is_among (K-PartialEq.eq key) false items
    };

    fn from(items: [K; N]) -> Self {
        items.into_iter().collect()
    }
}

impl<'a, K: Hash + Eq + Copy + 'a, S: BuildHasher> Extend<&'a K> for HashSet<K, S> {
    ghost extend_gives = {
        λ before after.
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.hashed.KeepsStored K-PartialEq.eq before after
    };
    ghost extend_one_gives = {
        λ before key after.
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes → specs.hashed.Adds K-PartialEq.eq hashes key.now before after
    };

    #[partial]
    #[never_panics]
    fn extend<I>(&mut self, items: I)
    where
        I: IntoIterator<Item = &'a K> + Drop,
        I::IntoIter: Drop,
    {
        let items = items.into_iter();
        self.reserve(likely_new(items.size_hint().0, self.is_empty()));
        for item in items {
            self.insert(*item);
        }
    }

    #[inline]
    fn extend_one(collection: &mut Self, item: &'a K) {
        collection.insert(*item);
    }
}

impl<K: Hash + Eq + Drop, S: BuildHasher> Extend<K> for HashSet<K, S> {
    ghost extend_gives = {
        λ before after.
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.hashed.KeepsStored K-PartialEq.eq before after
    };
    ghost extend_one_gives = {
        λ before key after.
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes → specs.hashed.Adds K-PartialEq.eq hashes key before after
    };

    #[partial]
    #[never_panics]
    fn extend<I>(&mut self, items: I)
    where
        I: IntoIterator<Item = K> + Drop,
        I::IntoIter: Drop,
    {
        let items = items.into_iter();
        self.reserve(likely_new(items.size_hint().0, self.is_empty()));
        for key in items {
            self.insert(key);
        }
    }

    #[inline]
    fn extend_one(collection: &mut Self, item: K) {
        collection.insert(item);
    }
}

impl<K: Hash + Eq + Drop, S: BuildHasher + Default> FromIterator<K> for HashSet<K, S> {
    ghost start_gives = { λ it. (empty : _) × (it ≡ Some empty) × specs.hashed.IsEmptySet empty };
    ghost collect_one_gives = {
        specs.accumulate.AlwaysTakes λ before key after.
            let hashes = specs.hash.Hashes S-BuildHasher.starts K-Hash.hash in
            specs.hash.IsFunction hashes → specs.hashed.Adds K-PartialEq.eq hashes key before after
    };

    #[partial]
    #[never_panics]
    fn from_iter<I>(items: I) -> HashSet<K, S>
    where
        I: IntoIterator<Item = K> + Drop,
        I::IntoIter: Drop,
    {
        let mut collected = Self::with_hasher(S::default());
        collected.extend(items);
        collected
    }

    fn start_collecting() -> Option<Self> {
        Some(Self::with_hasher(S::default()))
    }

    #[inline]
    fn collect_one(collected: &mut Self, item: K, more: usize) -> bool {
        if more != 0 {
            collected.reserve(more.saturating_add(1));
        }
        collected.insert(item);
        true
    }
}

impl<K: Hash, S: BuildHasher + Drop> IntoIterator for HashSet<K, S> {
    type Item = K;
    type IntoIter = IntoIter<K>;

    ghost into_iter_gives = { λ set made. (made ≡ specs.hashed.entries set) × length made < 2 ^ 64 };

    fn into_iter(self) -> IntoIter<K> {
        let HashSet { map } = self;
        Firsts(map.into_iter())
    }
}

impl<'a, K: Hash, S: BuildHasher> IntoIterator for &'a HashSet<K, S> {
    type Item = &'a K;
    type IntoIter = Iter<'a, K>;

    ghost into_iter_gives = {
        λ set made. (made ≡ specs.counted.firsts (specs.hashed.entries set.now)) × length made < 2 ^ 64
    };

    fn into_iter(self) -> Iter<'a, K> {
        self.iter()
    }
}

// ---- Operators, which build a new set

impl<'b, K: Hash + Eq + Clone + Drop, S: BuildHasher + Default> BitOr<&'b HashSet<K, S>> for &HashSet<K, S> {
    type Output = HashSet<K, S>;

    ghost gives = {
        λ left right result.
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.clone.IsEquality K-Clone.is_clone
            → specs.set_operations.Combines K-PartialEq.eq specs.set_operations.union left.now right.now result
    };

    fn bitor(self, other: &'b HashSet<K, S>) -> HashSet<K, S> {
        self.union(other).into_set()
    }
}

impl<'b, K: Hash + Eq + Clone + Drop, S: BuildHasher + Default> BitAnd<&'b HashSet<K, S>> for &HashSet<K, S> {
    type Output = HashSet<K, S>;

    ghost gives = {
        λ left right result.
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.clone.IsEquality K-Clone.is_clone
            → specs.set_operations.Combines K-PartialEq.eq specs.set_operations.intersection left.now right.now result
    };

    fn bitand(self, other: &'b HashSet<K, S>) -> HashSet<K, S> {
        self.intersection(other).into_set()
    }
}

impl<'b, K: Hash + Eq + Clone + Drop, S: BuildHasher + Default> Sub<&'b HashSet<K, S>> for &HashSet<K, S> {
    type Output = HashSet<K, S>;

    ghost gives = {
        λ left right result.
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.clone.IsEquality K-Clone.is_clone
            → specs.set_operations.Combines K-PartialEq.eq specs.set_operations.difference left.now right.now result
    };

    fn sub(self, other: &'b HashSet<K, S>) -> HashSet<K, S> {
        self.difference(other).into_set()
    }
}

impl<'b, K: Hash + Eq + Clone + Drop, S: BuildHasher + Default> BitXor<&'b HashSet<K, S>> for &HashSet<K, S> {
    type Output = HashSet<K, S>;

    ghost gives = {
        λ left right result.
            specs.hash.IsFunction (specs.hash.Hashes S-BuildHasher.starts K-Hash.hash)
            → specs.clone.IsEquality K-Clone.is_clone
            → specs.set_operations.Combines K-PartialEq.eq specs.set_operations.symmetric_difference
                left.now right.now result
    };

    fn bitxor(self, other: &'b HashSet<K, S>) -> HashSet<K, S> {
        self.symmetric_difference(other).into_set()
    }
}
