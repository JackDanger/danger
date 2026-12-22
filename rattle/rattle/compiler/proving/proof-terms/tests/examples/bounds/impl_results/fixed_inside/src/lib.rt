// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The caller's bound says what `L::Key` is, and the real type of its callee's result has that type in it.

#![dialect(Rust)]

pub trait Locker {
    type Key;
}

pub trait Trade<New> {
    type Old;

    fn trade(self, new: New) -> Self::Old;
}

struct Hook<'a, T>(&'a mut Option<T>);

impl<T> Trade<T> for Hook<'_, T> {
    type Old = Option<T>;

    fn trade(self, new: T) -> Option<T> {
        self.0.replace(new)
    }
}

fn hook<'a, L: Locker>(hanging: &'a mut Option<L::Key>) -> impl Trade<L::Key, Old = Option<L::Key>>
where
    L::Key: 'a,
{
    Hook(hanging)
}

pub fn change_key<K, L: Locker<Key = K>>(hanging: &mut Option<K>, spare: K) -> Option<K> {
    hook::<L>(hanging).trade(spare)
}
