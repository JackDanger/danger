// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A slice of pairs whose keys can't change.

use crate::marker::Owns;
use crate::slice::patterns;

/// A contract sees a `&mut [T]`'s two values. It can end only with the keys that it began with.
pub(super) struct Keeping<'a, T> {
    items: &'a mut [T],
}

unsafe impl<'a, T> Owns for Keeping<'a, T> {
    ghost Value = { specs.MutValue (List T) };
    ghost decode = { specs.keeping.decode T-decode };
    ghost definition = { specs.keeping.definition T-name lifetime-a };
}

unsafe impl<T: Send> Send for Keeping<'_, T> {}
unsafe impl<T: Sync> Sync for Keeping<'_, T> {}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] T> Drop<m> for Keeping<'a, T> {
    ghost dropped = { λ it. Lift {0, m} (it.new ≡ it.old) };

    #[inline]
    fn drop(&mut self);
}

impl<'a, K, V> Keeping<'a, (K, V)> {
    #[inline]
    pub(super) fn new(items: &'a mut [(K, V)]) -> Self
        ensures lends { result ≡ items }
        ensures keeps_keys { specs.pairs.keys items.new ≡ specs.pairs.keys items.old }
    {
        Keeping { items }
    }

    #[inline]
    pub(super) fn split_first(self) -> ((&'a K, &'a mut V), Self)
        requires { 1 ≤ length self.old }
        ensures { specs.pairs.LendsFirst self result.0 result.1 }
    {
        let Keeping { items } = self;
        first_pair(items)
    }

    #[inline]
    pub(super) fn split_last(self) -> ((&'a K, &'a mut V), Self)
        requires { 1 ≤ length self.old }
        ensures { specs.pairs.LendsLast self result.0 result.1 }
    {
        let Keeping { items } = self;
        last_pair(items)
    }
}

// ---- These get the plain slice, since their contracts say that it ends with the same keys.

#[inline]
fn first_pair<'a, K, V>(items: &'a mut [(K, V)]) -> ((&'a K, &'a mut V), Keeping<'a, (K, V)>)
    requires { 1 ≤ length items.old }
    ensures lends { specs.pairs.LendsFirst items result.0 result.1 }
    ensures keeps_keys { specs.pairs.keys items.new ≡ specs.pairs.keys items.old }
{
    let (first, rest) = patterns::split_first_mut(items);
    ((&first.0, &mut first.1), Keeping::new(rest))
}

#[inline]
fn last_pair<'a, K, V>(items: &'a mut [(K, V)]) -> ((&'a K, &'a mut V), Keeping<'a, (K, V)>)
    requires { 1 ≤ length items.old }
    ensures lends { specs.pairs.LendsLast items result.0 result.1 }
    ensures keeps_keys { specs.pairs.keys items.new ≡ specs.pairs.keys items.old }
{
    let (last, rest) = patterns::split_last_mut(items);
    ((&last.0, &mut last.1), Keeping::new(rest))
}
