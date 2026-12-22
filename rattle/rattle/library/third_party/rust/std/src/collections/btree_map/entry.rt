// Modified by Anthropic, 2026-12-14

//! A key's place in a `BTreeMap`.

ghost {
  from Rattle.std.specs.Collections.RawTree use HoldsAt, HoldsEnd, IsAt, IsValid, Locates, end_of
};

use super::methods::Place;
use super::{Position, Sorted};
use crate::collections::focus::{Focus, Held};
use core::marker::Model;
use core::mem;

#[keyed_by(Ord)]
pub enum Entry<'a, K: Ord, V> {
    Vacant(VacantEntry<'a, K, V>),
    Occupied(OccupiedEntry<'a, K, V>),
}

impl<'a, K: Ord, V> Model for Entry<'a, K, V> {
    ghost Value = { specs.entries.Entry K V };
    ghost Vacant = { specs.entries.vacant };
    ghost Occupied = { specs.entries.occupied };
}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] K: Ord + Drop<m>, #[may_dangle] V> Drop<m> for Entry<'a, K, V> {
    ghost dropped = { λ it. Lift {0, m} ((specs.entries.map_of it).new ≡ (specs.entries.map_of it).old) };

    fn drop(&mut self);
}

#[keyed_by(Ord)]
pub struct OccupiedEntry<'a, K: Ord, V> {
    focus: Focus<'a, Sorted<K, V>, K, V>,
    place: Place,

    ghost valid: { IsValid K-Ord.cmp focus.whole.old },
    ghost is_place: { specs.raw_tree.IsPlace focus.whole.old place },
    ghost is_entry: { specs.raw_tree.IsFocusedAt focus place },
}

impl<'a, K: Ord, V> Model for OccupiedEntry<'a, K, V> {
    ghost Value = { specs.entries.Occupied K V };
    ghost OccupiedEntry = { λ focus place. specs.raw_tree.occupied_at focus place };
}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] K: Ord, #[may_dangle] V> Drop<m> for OccupiedEntry<'a, K, V> {
    ghost dropped = { λ it. Lift {0, m} (it.map.new ≡ it.map.old) };

    fn drop(&mut self);
}

#[keyed_by(Ord)]
pub struct VacantEntry<'a, K: Ord, V> {
    map: &'a mut Sorted<K, V>,
    key: K,
    position: Position,

    ghost is_gap: { specs.raw_tree.IsGap (K-Ord.cmp key) map.old position.field-0 },
}

impl<'a, K: Ord, V> Model for VacantEntry<'a, K, V> {
    ghost Value = { specs.entries.Vacant K V };
    ghost VacantEntry = { λ map key _. record { map = specs.raw_tree.lent map; key = key } };
}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] K: Ord + Drop<m>, #[may_dangle] V> Drop<m> for VacantEntry<'a, K, V> {
    ghost dropped = { λ it. Lift {0, m} (it.map.new ≡ it.map.old) };

    fn drop(&mut self);
}

impl<K: Ord, V> Sorted<K, V> {
    #[inline]
    pub(super) fn end_entry(&mut self, is_first: bool) -> Option<OccupiedEntry<'_, K, V>>
        ensures { specs.entries.LendsEntry (specs.raw_tree.lent self) (end_of self.old is_first) result }
    {
        let found = Focus::new(
            self,
            move |map: &mut Self| -> Option<Held<'_, K, V>>
                ensures { IsValid K-Ord.cmp map.new × HoldsEnd map.old map.new is_first result }
            { map.raw.hold_end(is_first) },
        );
        let Ok(focus) = found else { return None };
        Some(OccupiedEntry {
            focus,
            place: Place::End(is_first),
        })
    }

    fn entry_at(&mut self, position: Position) -> OccupiedEntry<'_, K, V>
        requires { (index : ℕ) × IsAt self.old position.field-0 index }
        ensures lends { result.map ≡ specs.raw_tree.lent self }
        ensures index { (index : ℕ) → IsAt self.old position.field-0 index → result.index ≡ index }
    {
        let found = Focus::new(
            self,
            move |map: &mut Self| -> Option<Held<'_, K, V>>
                ensures { IsValid K-Ord.cmp map.new × HoldsAt map.old map.new position.field-0 result }
            { map.raw.hold_at(position) },
        );
        let focus = unsafe { found.ok().unwrap_unchecked() };
        OccupiedEntry {
            focus,
            place: Place::At(position),
        }
    }

    #[inline]
    pub(super) fn entry(&mut self, key: K) -> Entry<'_, K, V>
    where
        K: Drop,
        ensures lends { specs.entries.map_of result ≡ specs.raw_tree.lent self }
        ensures is_for { specs.entries.IsFor K-Ord.cmp key result }
    {
        let mut position = Position::first();
        let (sought, place) = (&key, &mut position);
        let found = Focus::new(
            self,
            move |map: &mut Self| -> Option<Held<'_, K, V>>
                ensures {
                IsValid K-Ord.cmp map.new × Locates (K-Ord.cmp sought.now) map.old map.new place.new.field-0 result
            }
            { map.raw.hold(sought, place) },
        );
        match found {
            Ok(focus) => return Entry::Occupied(OccupiedEntry {
                focus,
                place: Place::At(position),
            }),
            Err(map) => return Entry::Vacant(VacantEntry { map, key, position }),
        }
    }
}

impl<'a, K: Ord, V> Entry<'a, K, V> {
    pub fn or_insert(self, value: V) -> &'a mut V
    where
        V: Drop,
        ensures {
            (key : K) → specs.entries.IsFor K-Ord.cmp key self
            → specs.entries.Gives K-Ord.cmp key (λ it. it ≡ value) (specs.entries.map_of self) result
        }
    {
        match self {
            Entry::Occupied(entry) => return entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(value),
        }
    }

    pub fn or_insert_with<F: FnOnce() -> V + Unconditional + Drop>(self, make: F) -> &'a mut V
        ensures {
            (key : K) → specs.entries.IsFor K-Ord.cmp key self
            → specs.entries.Gives K-Ord.cmp key (F-FnOnce.post make tt) (specs.entries.map_of self) result
        }
        ensures unused { (entry : _) → self ≡ specs.entries.occupied entry → F-Drop.dropped make }
    {
        match self {
            Entry::Occupied(entry) => return entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(make()),
        }
    }

    pub fn key(&self) -> &K
        ensures { (key : K) → specs.entries.IsFor K-Ord.cmp key self.now → K-Ord.cmp key result.now ≡ specs.cmp.Equal }
    {
        match self {
            Entry::Occupied(entry) => return entry.key(),
            Entry::Vacant(entry) => entry.key(),
        }
    }

    pub fn or_insert_with_key<F: FnOnce(&K) -> V + Unconditional + Drop>(self, make: F) -> &'a mut V
        ensures {
            (key : K) → specs.entries.IsFor K-Ord.cmp key self
            → specs.entries.Gives K-Ord.cmp key (F-FnOnce.post make (record { now = key }))
                (specs.entries.map_of self) result
        }
        ensures unused { (entry : _) → self ≡ specs.entries.occupied entry → F-Drop.dropped make }
    {
        match self {
            Entry::Occupied(entry) => return entry.into_mut(),
            Entry::Vacant(entry) => {
                let value = make(entry.key());
                entry.insert(value)
            }
        }
    }

    pub fn insert_entry(self, value: V) -> OccupiedEntry<'a, K, V>
    where
        V: Drop,
        ensures {
            (key : K) → specs.entries.IsFor K-Ord.cmp key self
            → specs.entries.Holds K-Ord.cmp key value (specs.entries.map_of self) result
        }
    {
        match self {
            Entry::Occupied(mut entry) => {
                entry.insert(value);
                return entry;
            }
            Entry::Vacant(entry) => entry.insert_entry(value),
        }
    }

    pub fn or_default(self) -> &'a mut V
    where
        V: Default,
        ensures {
            (key : K) → specs.entries.IsFor K-Ord.cmp key self
            → specs.entries.Gives K-Ord.cmp key V-Default.is_default (specs.entries.map_of self) result
        }
    {
        match self {
            Entry::Occupied(entry) => return entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(V::default()),
        }
    }

    pub fn and_modify<F: FnOnce(&mut V) + Unconditional + Drop>(self, modify: F) -> Self
        ensures {
            (key : K) → specs.entries.IsFor K-Ord.cmp key self
            → specs.entries.Modifies K-Ord.cmp key (F-FnOnce.post modify) self result
        }
        ensures unused { (entry : _) → self ≡ specs.entries.vacant entry → F-Drop.dropped modify }
    {
        let Entry::Occupied(mut entry) = self else { return self };
        modify(entry.get_mut());
        Entry::Occupied(entry)
    }
}

impl<'a, K: Ord, V> OccupiedEntry<'a, K, V> {
    pub fn key(&self) -> &K
        ensures {
            (value : V)
            × (specs.btree.get_elem? (specs.btree.entries self.now.map.old) self.now.index ≡ Some (result.now, value))
        }
    {
        self.focus.get().0
    }

    pub fn get(&self) -> &V
        ensures value {
            (key : K)
            × (specs.btree.get_elem? (specs.btree.entries self.now.map.old) self.now.index ≡ Some (key, result.now))
        }
        ensures by_key {
            (key : K) → specs.entries.IsOf K-Ord.cmp key self.now
            → specs.btree.lookup (K-Ord.cmp key) (specs.btree.entries self.now.map.old) ≡ Some result.now
        }
    {
        self.focus.get().1
    }

    pub fn get_mut(&mut self) -> &mut V
        ensures value {
            specs.entries.LendsAt (specs.btree.entries self.old.map.old) (specs.btree.entries self.new.map.old)
                self.old.index result
            × (self.new.index ≡ self.old.index) × (self.new.map.new ≡ self.old.map.new)
        }
        ensures by_key {
            (key : K) → specs.entries.IsOf K-Ord.cmp key self.old
            → specs.entries.Changes K-Ord.cmp key self.old self.new result.old result.new
        }
    {
        self.focus.get_mut()
    }

    pub fn into_mut(self) -> &'a mut V
        ensures value {
            specs.entries.LendsAt (specs.btree.entries self.map.old) (specs.btree.entries self.map.new) self.index result
        }
        ensures by_key {
            (key : K) → specs.entries.IsOf K-Ord.cmp key self
            → specs.btree.Lends K-Ord.cmp self.map.old self.map.new (K-Ord.cmp key) (Some result)
        }
    {
        let OccupiedEntry { focus, place: _ } = self;
        focus.into_mut()
    }

    pub fn insert(&mut self, value: V) -> V
        ensures value {
            specs.entries.Replaces (specs.btree.entries self.old.map.old) (specs.btree.entries self.new.map.old)
                self.old.index result value
            × (self.new.index ≡ self.old.index) × (self.new.map.new ≡ self.old.map.new)
        }
        ensures by_key {
            (key : K) → specs.entries.IsOf K-Ord.cmp key self.old
            → specs.entries.Changes K-Ord.cmp key self.old self.new result value
        }
    {
        mem::replace(self.get_mut(), value)
    }

    pub fn remove(self) -> V
    where
        K: Drop,
        V: Drop,
        ensures value {
            (key : K)
            × specs.entries.TakesAt (specs.btree.entries self.map.old) (specs.btree.entries self.map.new) self.index
                (key, result)
        }
        ensures by_key {
            (key : K) → specs.entries.IsOf K-Ord.cmp key self
            → (specs.btree.lookup (K-Ord.cmp key) (specs.btree.entries self.map.old) ≡ Some result)
              × specs.btree.Alters K-Ord.cmp self.map.old self.map.new (K-Ord.cmp key) None None
        }
    {
        self.remove_entry().1
    }

    pub fn remove_entry(self) -> (K, V)
    where
        K: Drop,
        V: Drop,
        ensures value {
            specs.entries.TakesAt (specs.btree.entries self.map.old) (specs.btree.entries self.map.new) self.index result
        }
        ensures by_key {
            (key : K) → specs.entries.IsOf K-Ord.cmp key self
            → (specs.btree.lookup (K-Ord.cmp key) (specs.btree.entries self.map.old) ≡ Some result.1)
              × specs.btree.Alters K-Ord.cmp self.map.old self.map.new (K-Ord.cmp key) None None
        }
    {
        let OccupiedEntry { focus, place } = self;
        let map = focus.into_whole();
        map.raw.remove_from(place)
    }
}

impl<'a, K: Ord, V> VacantEntry<'a, K, V> {
    pub fn key(&self) -> &K
        ensures { result.now ≡ self.now.key }
    {
        &self.key
    }

    pub fn into_key(self) -> K
        ensures { (result ≡ self.key) × (self.map.new ≡ self.map.old) }
    {
        let VacantEntry { map: _, key, position: _ } = self;
        key
    }

    pub fn insert(self, value: V) -> &'a mut V
        ensures absent { specs.btree.lookup (K-Ord.cmp self.key) (specs.btree.entries self.map.old) ≡ None }
        ensures gives { specs.entries.Gives K-Ord.cmp self.key (λ it. it ≡ value) self.map result }
    {
        let VacantEntry { map, key, position } = self;
        map.raw.insert_and_lend(position, key, value)
    }

    pub fn insert_entry(self, value: V) -> OccupiedEntry<'a, K, V>
        ensures absent { specs.btree.lookup (K-Ord.cmp self.key) (specs.btree.entries self.map.old) ≡ None }
        ensures holds { specs.entries.Holds K-Ord.cmp self.key value self.map result }
    {
        let VacantEntry { map, key, position } = self;
        let position = map.raw.insert_at(position, (key, value));
        map.entry_at(position)
    }
}
