// Modified by Anthropic, 2026-12-14

//! Going through two sets' keys together. It is safe and total for any comparison.

ghost { from Rattle.std.specs.Collections.BTree use keys };
ghost { from Rattle.std.specs.Collections.Nodes.Merge use Compares };
ghost {
  from Rattle.std.specs.Collections.OrderedSets use IsSubset, Merges, Picks, picked, untested
};
ghost { from Rattle.std.specs.Collections.RawTree use IsValid };
ghost { from Rattle.std.specs.Collections.SetOperations use endless, rule };
ghost {
  from Rattle.std.specs.Collections.Sides use
    AreLess, AreSorted, IsLessAt, IsSorted, Starts, keys_after, merging_of
};

use crate::collections::btree_map::{Position, RawMap};
use crate::collections::set_operations::Kept;
use core::cmp::Ordering::{self, Equal, Greater, Less};
use core::marker::Model;

/// A result starts with room for up to this many keys, so that a small one never grows.
const FIRST_ROOM: usize = 64;

const DIFFERENCE: Kept = Kept {
    left: true,
    both: false,
    right: false,
};
const INTERSECTION: Kept = Kept {
    left: false,
    both: true,
    right: false,
};

#[derive_where(Clone, Copy)]
pub(crate) struct Merge<'a, K> {
    left: Side<'a, K>,
    right: Side<'a, K>,
    /// Whether the right set is so much larger that each left key is looked up in it. Its side is then empty.
    is_searched: bool,
    kept: Kept,

    ghost with_right: { kept.right ≡ true → (kept.left ≡ true) × (is_searched ≡ false) },
    ghost without_right: { kept.right ≡ false → kept.both ≡ not kept.left },
}

impl<'a, K> Model for Merge<'a, K> {
    ghost Value = { specs.sides.Sides K };
    ghost Merge = {
        λ left right is_searched kept. record {
          left = left;
          right = right;
          is_searched = is_searched;
          rule = rule kept.left kept.both kept.right
        }
    };
}

impl<'a, K> Merge<'a, K> {
    #[inline(always)]
    pub(crate) fn new(left: &'a RawMap<K, ()>, right: &'a RawMap<K, ()>, kept: Kept) -> Self
        requires with_right { kept.left ≡ false → kept.right ≡ false }
        requires without_right { kept.right ≡ false → kept.both ≡ not kept.left }
        ensures picks {
            (cmp : _) → specs.cmp.IsTotalOrder cmp → IsValid cmp left.now → IsValid cmp right.now
            → AreSorted cmp result
              × Picks cmp (rule kept.left kept.both kept.right) left.now.entries right.now.entries
                  (picked cmp (merging_of result))
        }
        ensures fits { untested (merging_of result) < 2 ^ 65 }
        ensures keeps { result.rule ≡ rule kept.left kept.both kept.right }
    {
        let (left, right) = if !kept.left && dwarfs(left, right) {
            (right, left)
        } else {
            (left, right)
        };
        let is_searched = !kept.right && dwarfs(right, left);

        let (left, mut right) = (Side::new(left), Side::new(right));
        if is_searched {
            right.clear();
        }
        Merge {
            left,
            right,
            is_searched,
            kept,
        }
    }

    /// Each kind of operation gets its own copy of the loop, with only the tests that it needs.
    #[partial]
    #[never_panics]
    #[inline(never)]
    pub(crate) fn next<F>(&mut self, compare: &F) -> Option<&'a K>
    where
        F: Fn(&K, &K) -> Ordering + Unconditional,
        ensures {
            (cmp : _) → Compares (F-Fn.post compare.now) cmp → AreSorted cmp self.old
            → AreSorted cmp self.new × Merges cmp (merging_of self.old) result (merging_of self.new)
        }
        total_if { untested (merging_of self.old) < endless × bounds-end }
    {
        let Kept { left, both, right } = self.kept;
        if right {
            return self.next_as(
                Kept {
                    left: true,
                    both,
                    right: true,
                },
                compare,
            );
        }
        if left {
            return self.next_as(DIFFERENCE, compare);
        }
        self.next_as(INTERSECTION, compare)
    }

    #[partial]
    #[never_panics]
    #[inline(always)]
    fn next_as<F>(&mut self, kept: Kept, compare: &F) -> Option<&'a K>
    where
        F: Fn(&K, &K) -> Ordering + Unconditional,
        requires { self.old.rule ≡ rule kept.left kept.both kept.right }
        ensures {
            (cmp : _) → Compares (F-Fn.post compare.now) cmp → AreSorted cmp self.old
            → AreSorted cmp self.new × Merges cmp (merging_of self.old) result (merging_of self.new)
        }
        total_if { untested (merging_of self.old) < endless × bounds-end }
    {
        let is_searched = !kept.right && self.is_searched;
        let (left, right) = (&mut self.left, &mut self.right);
        while let Some(one) = left.peek() {
            let Some(other) = right.peek() else {
                if !is_searched && !kept.left {
                    return None;
                }
                left.step();
                let is_kept = if is_searched && has(right.set(), one, compare) {
                    kept.both
                } else {
                    kept.left
                };
                if is_kept {
                    return Some(one);
                }
                continue;
            };

            match compare(one, other) {
                Less if !kept.left => left.skip_below(other, compare),
                Greater if !kept.right => right.skip_below(one, compare),
                Less => {
                    left.step();
                    return Some(one);
                }
                Greater => {
                    right.step();
                    return Some(other);
                }
                Equal => {
                    left.step();
                    right.step();
                    if kept.both {
                        return Some(one);
                    }
                }
            }
        }

        if !kept.right {
            return None;
        }
        let other = right.peek()?;
        right.step();
        Some(other)
    }

    /// Room for the keys of two small sets, so that a vector of those needn't grow.
    #[inline]
    pub(crate) fn first_room(&self) -> usize {
        self.left
            .len()
            .wrapping_add(self.right.len())
            .min(FIRST_ROOM)
    }

    pub(crate) fn size_hint(&self) -> (usize, Option<usize>) {
        let right = if self.is_searched {
            self.right.set().len()
        } else {
            self.right.len()
        };
        self.kept.merged_hint(self.left.len(), right)
    }
}

impl<K> RawMap<K, ()> {
    #[inline(never)]
    pub(crate) fn is_subset_by<F>(&self, other: &Self, compare: &F) -> bool
    where
        F: Fn(&K, &K) -> Ordering + Unconditional,
        ensures {
            (cmp : _) → Compares (F-Fn.post compare.now) cmp → IsValid cmp self.now → IsValid cmp other.now
            → (result ≡ true) ↔ IsSubset cmp self.now.entries other.now.entries
        }
    {
        if let Some(last) = self.last_key_value()
            && ends_below(other, last.0, compare)
        {
            return false;
        }
        Merge::new(self, other, DIFFERENCE)
            .next_as(DIFFERENCE, compare)
            .is_none()
    }
}

/// The keys that one set has left.
#[derive_where(Clone, Copy)]
struct Side<'a, K> {
    /// Those before the index have passed.
    run: &'a [K],
    index: usize,
    set: &'a RawMap<K, ()>,
    /// The others follow this gap, and there are `later` of them.
    gap: Position,
    later: usize,
}

impl<'a, K> Model for Side<'a, K> {
    ghost Value = { specs.sides.Side K };
    ghost Side = { λ run index set gap _. specs.sides.side run.now index set.now gap.field-0 };
}

impl<'a, K> Side<'a, K> {
    #[inline(always)]
    fn new(set: &'a RawMap<K, ()>) -> Self
        ensures value { (result.set ≡ set.now) × (result.keys ≡ keys set.now.entries) }
        ensures fits { length result.keys < 2 ^ 63 }
    {
        let (run, gap) = set.first_keys();
        Side {
            run,
            index: 0,
            set,
            gap,
            later: set.len().wrapping_sub(run.len()),
        }
    }

    #[inline(always)]
    fn set(&self) -> &'a RawMap<K, ()>
        ensures { result.now ≡ self.now.set }
    {
        self.set
    }

    #[inline(always)]
    fn len(&self) -> usize {
        self.later
            .wrapping_add(self.run.len())
            .wrapping_sub(self.index)
    }

    #[inline(always)]
    fn peek(&mut self) -> Option<&'a K>
        ensures stays { (self.new.set ≡ self.old.set) × (self.new.keys ≡ self.old.keys) }
        ensures value { Starts self.new result }
    {
        if self.index >= self.run.len() {
            if self.gap.is_last() {
                return None;
            }
            let (run, gap) = self.set.next_keys(self.gap);
            (self.run, self.index, self.gap) = (run, 0, gap);
            self.later = self.later.wrapping_sub(run.len());
            return run.first();
        }
        Some(&self.run[self.index])
    }

    #[inline(always)]
    fn step(&mut self)
        requires { self.old.is_ready ≡ true }
        ensures { (self.new.set ≡ self.old.set) × (self.new.keys ≡ drop 1 self.old.keys) }
    {
        self.index += 1;
    }

    #[inline(always)]
    fn clear(&mut self)
        ensures { (self.new.set ≡ self.old.set) × (self.new.keys ≡ []) }
    {
        (self.index, self.gap, self.later) = (self.run.len(), Position::last(), 0);
    }

    /// Passes its first key, which is below this one. It passes a whole run, or the whole set, if that ends below it.
    #[inline(always)]
    fn skip_below<F>(&mut self, key: &K, compare: &F)
    where
        F: Fn(&K, &K) -> Ordering + Unconditional,
        requires { self.old.is_ready ≡ true }
        ensures moves { (self.new.set ≡ self.old.set) × length self.new.keys < length self.old.keys }
        ensures skips {
            (cmp : _) → Compares (F-Fn.post compare.now) cmp → IsSorted cmp self.old
            → IsLessAt cmp key.now self.old.keys 0
            → (passed : _) × (self.old.keys ≡ passed ++ self.new.keys) × AreLess cmp key.now passed
        }
    {
        let (run, index) = (self.run, self.index);
        if index > 0 || !compare(&run[run.len() - 1], key).is_lt() {
            self.index = index + 1;
            return;
        }
        if !self.gap.is_last() && ends_below(self.set, key, compare) {
            return self.clear();
        }
        self.index = run.len();
    }
}

#[inline]
fn ends_below<K, F>(set: &RawMap<K, ()>, key: &K, compare: &F) -> bool
where
    F: Fn(&K, &K) -> Ordering + Unconditional,
    ensures {
        result ≡ true → (cmp : _) → Compares (F-Fn.post compare.now) cmp → IsValid cmp set.now
        → AreLess cmp key.now (keys set.now.entries)
    }
{
    let Some(last) = set.last_key_value() else {
        return true
    };
    compare(last.0, key).is_lt()
}

#[inline(never)]
fn has<K, F>(set: &RawMap<K, ()>, key: &K, compare: &F) -> bool
where
    F: Fn(&K, &K) -> Ordering + Unconditional,
    ensures {
        (cmp : _) → Compares (F-Fn.post compare.now) cmp → IsValid cmp set.now
        → result ≡ specs.btree.has (cmp key.now) set.now.entries
    }
{
    set.get_by(&move |stored: &K| compare(key, stored))
        .is_some()
}

#[inline(always)]
fn dwarfs<K>(large: &RawMap<K, ()>, small: &RawMap<K, ()>) -> bool {
    large.len() / 16 >= small.len()
}
