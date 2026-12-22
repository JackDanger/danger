// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Copy` and `Sync` bounds that are for all lifetimes, which no contract assumes.

pub trait Visit {
    fn visit<T>(&self, it: &T)
    where
        for<'a> &'a T: Copy;
}

impl Visit for u8 {
    fn visit<T>(&self, _it: &T)
    where
        for<'a> &'a T: Copy,
    {
    }
}

fn twice<'a, T>(it: &'a T) -> (&'a T, &'a T)
where
    for<'b> &'b T: Copy,
{
    (it, it)
}

fn shared<T>(_it: &T)
where
    for<'a> &'a T: Sync,
{
}

pub struct Held<T>(pub T);

unsafe impl<T> Sync for Held<T> where for<'a> &'a T: Sync {}

fn sent<T: Sync>(_it: &T) {}

fn through_bound<V: Visit>(visitor: &V) {
    visitor.visit(&1u8)
}

pub fn all() -> u8 {
    shared(&1u8);
    sent(&Held(1u8));
    through_bound(&2u8);
    *twice(&3u8).0
}
