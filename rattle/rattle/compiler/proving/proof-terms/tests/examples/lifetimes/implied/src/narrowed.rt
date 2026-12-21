// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A proof picks a shorter lifetime for a callee's type, if what it passes on holds for less.

trait View<Q> {
    fn view(&self) -> &Q;
}

fn look<K: View<Q>, Q>(key: &K, _: &Q) {
    key.view();
}

// A bound that holds for a written `'a`

fn directly<'a, K: View<Q> + 'a, Q>(key: &K, other: &Q) {
    look(key, other);
}

struct Wrapped<K>(K);

impl<K: View<Q>, Q> View<Q> for Wrapped<K> {
    fn view(&self) -> &Q {
        self.0.view()
    }
}

fn by_an_impl<'a, K: View<Q> + 'a, Q>(key: &Wrapped<K>, other: &Q) {
    look(key, other);
}

fn by_a_closure<'a, K: View<Q> + 'a, Q>(key: &K, other: &Q) {
    let later = || look(key, other);
    later();
}

fn found<'k, K: View<Q>, Q>(key: &'k K, _: &Q) -> &'k K {
    key
}

/// The result may outlive `'a`.
fn for_another_lifetime<'a, 'k, K: View<Q> + 'a, Q>(key: &'k K, other: &Q) -> &'k K {
    found(key, other)
}

// A generic method's own bound

trait Table {
    type Key;

    fn find<Q>(&self, wanted: &Q) -> &Self::Key
    where
        Self::Key: View<Q>;
}

impl<K> Table for Wrapped<K> {
    type Key = K;

    fn find<Q>(&self, wanted: &Q) -> &K
    where
        K: View<Q>,
    {
        found(&self.0, wanted)
    }
}

fn by_a_bound<'t, T: Table, Q>(table: &'t T, wanted: &Q) -> &'t T::Key
where
    T::Key: View<Q>,
{
    table.find(wanted)
}

fn with_an_impl<'t, K: View<Q>, Q>(table: &'t Wrapped<K>, wanted: &Q) -> &'t K {
    by_a_bound(table, wanted)
}

// An associated type in a struct's name

struct Keyed<T: Table>(T::Key);

fn again<T>(it: &T) -> &T {
    it
}

fn with_a_fixed_key<'a, T: Table<Key = &'a u8>>(keyed: &Keyed<T>) {
    again(keyed);
}
