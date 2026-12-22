// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods of a `BTreeSet` that reach a stored key, or move many.

ghost {
  from Rattle.std.specs.Collections.Extracting use EndsAt, Extracting, Extracts, OnKeys, StartsAt
};
ghost { from Rattle.std.specs.Collections.RawTree use IsEnd, extracting };

use crate::collections::ord_key::ByOrd;
use crate::collections::{OrdKey, OrdQuery};
use crate::collections::btree_map::{Sorted, Untested};
use super::BTreeSet;
use core::marker::Model;
use core::ops::RangeBounds;

impl<K: Ord> BTreeSet<K> {
    pub fn get<Q: OrdQuery>(&self, key: Q) -> Option<&K>
    where
        K: OrdKey<Q>,
        ensures {
            specs.btree.seen result
            ≡ specs.btree.lookup_key (specs.against Q-Ord.cmp K-Borrow.borrowed key) (specs.btree.entries self.now)
        }
    {
        Some(self.map.get_key_value(key)?.0)
    }
}

impl<K: Ord + Drop> BTreeSet<K> {
    pub fn take<Q: OrdQuery>(&mut self, key: Q) -> Option<K>
    where
        K: OrdKey<Q>,
        ensures {
            let query = specs.against Q-Ord.cmp K-Borrow.borrowed key in
            (result ≡ specs.btree.lookup_key query (specs.btree.entries self.old))
            × specs.btree.Alters K-Ord.cmp self.old self.new query None None
        }
    {
        Some(self.map.remove_entry(key)?.0)
    }

    /// A backward range has no keys.
    pub fn extract_if<F, R>(&mut self, range: R, test: F) -> ExtractIf<'_, K, R, F>
    where
        F: FnMut(&K) -> bool + Unconditional,
        R: RangeBounds<K> + Drop,
        ensures lends { (result.map ≡ self) × (result.range ≡ range) × (result.test ≡ test) }
        ensures starts { StartsAt K-Ord.cmp R-RangeBounds.starts_at result }
        ensures ends { EndsAt K-Ord.cmp R-RangeBounds.ends_at result }
    {
        let start = self.map.sorted.raw.start_at(range.start_bound());
        let end = self.map.sorted.raw.end_at(range.end_bound());
        ExtractIf { map: &mut self.map.sorted, range, rest: Untested { start, end }, test }
    }

    /// Stores this key, and returns the equal one that was there.
    pub fn replace(&mut self, key: K) -> Option<K>
        ensures replaces {
            let query = K-Ord.cmp key in
            (result ≡ specs.btree.lookup_key query (specs.btree.entries self.old))
            × (without : _)
            × specs.btree.Alters K-Ord.cmp self.old without query None None
            × specs.btree.Alters K-Ord.cmp without self.new query (Some (key, tt)) (Some tt)
        }
        ensures stores { specs.btree.lookup_key (K-Ord.cmp key) (specs.btree.entries self.new) ≡ Some key }
    {
        self.map.sorted.raw.replace_by(key, (), ByOrd)
    }

    pub fn append(&mut self, other: &mut BTreeSet<K>)
        ensures value {
            specs.btree.entries self.new
            ≡ specs.merging.all_inserted K-Ord.cmp (specs.btree.entries self.old) (specs.btree.entries other.old)
        }
        ensures valid { specs.btree.IsValid K-Ord.cmp self.new }
        ensures empties { specs.btree.entries other.new ≡ [] }
    {
        self.map.append(&mut other.map);
    }

    /// Keeps the keys that are below this one, and returns the others.
    #[partial]
    #[never_panics]
    pub fn split_off<Q: OrdQuery>(&mut self, key: Q) -> BTreeSet<K>
    where
        K: OrdKey<Q>,
        ensures kept {
            specs.btree.entries self.new
            ≡ specs.key_ranges.below (specs.against Q-Ord.cmp K-Borrow.borrowed key) (specs.btree.entries self.old)
        }
        ensures moved {
            specs.btree.entries result
            ≡ specs.key_ranges.not_below (specs.against Q-Ord.cmp K-Borrow.borrowed key) (specs.btree.entries self.old)
        }
        ensures valid { specs.btree.IsValid K-Ord.cmp self.new × specs.btree.IsValid K-Ord.cmp result }
    {
        BTreeSet { map: self.map.split_off(key) }
    }
}

#[keyed_by(Ord, RangeBounds)]
pub struct ExtractIf<'a, K: Ord, R: RangeBounds<K>, F> {
    map: &'a mut Sorted<K, ()>,
    range: R,
    rest: Untested,
    test: F,

    ghost ends: { IsEnd K-Ord.cmp R-RangeBounds.ends_at range map.old rest.end.field-0 },
}

impl<'a, K: Ord, R: RangeBounds<K>, F> Model for ExtractIf<'a, K, R, F> {
    ghost Value = { Extracting K Unit R F };
    ghost ExtractIf = {
        λ map range rest test. extracting map.old map.new rest.start.field-0 rest.end.field-0 range test
    };
}

unsafe impl<#[may_dangle] 'a, #[may_dangle] K: Ord, #[may_dangle] R: RangeBounds<K> + Drop, #[may_dangle] F: Drop> Drop
    for ExtractIf<'a, K, R, F>
{
    ghost dropped = { λ it. (it.map.new ≡ it.map.old) × F-Drop.dropped it.test };

    fn drop(&mut self);
}

impl<K: Ord + Drop, R, F> Iterator for ExtractIf<'_, K, R, F>
where
    R: RangeBounds<K>,
    F: FnMut(&K) -> bool + Unconditional,
{
    type Item = K;

    ghost next_gives = {
        specs.counted.GivesPart (λ (entry : K × Unit). entry.0)
            (Extracts K-Ord.cmp R-RangeBounds.ends_at (OnKeys F-FnMut.post))
    };

    #[partial]
    #[never_panics]
    fn next(&mut self) -> Option<K> {
        let test = &mut self.test;
        let mut on_key = move |key: &K, _value: &mut ()| -> bool
            ensures { F-FnMut.post test.old key result after.test.old × (after.test.new ≡ test.new) }
        {
            test(key)
        };
        Some(self.map.remove_next(&self.range, &mut self.rest, &mut on_key)?.0)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(self.map.raw.len()))
    }
}
