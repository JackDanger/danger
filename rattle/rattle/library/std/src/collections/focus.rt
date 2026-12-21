// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Holding one entry of a collection, with a way back to the whole of it.

ghost { from Rattle.std.specs.Collections.Focus use Focuses };

use core::marker::Owns;

/// A `&mut` that is only read. Unlike a `&`, it can go to another thread whenever its target can.
pub(crate) struct Unshared<'a, K> {
    target: &'a mut K,
}

unsafe impl<'a, K> Owns for Unshared<'a, K> {
    ghost Value = { specs.RefValue K };
    ghost decode = { λ ends model. record { now = K-decode ends model } };
    ghost definition = { specs.focus.unshared K-name lifetime-a };
}

unsafe impl<K: Send> Send for Unshared<'_, K> {}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] K> Drop<m> for Unshared<'a, K> {
    #[inline]
    fn drop(&mut self);
}

impl<'a, K> Unshared<'a, K> {
    #[inline(always)]
    pub(crate) fn new(target: &'a mut K) -> Self
        ensures { (result.now ≡ target.old) × (target.new ≡ target.old) }
    {
        Unshared { target }
    }
}

/// An entry whose value can change.
pub(crate) type Held<'a, K, V> = (Unshared<'a, K>, &'a mut V);

/// A `&mut T`, and an entry that is borrowed from it. A contract sees the whole as it will be once that borrow ends.
pub(crate) struct Focus<'a, T, K, V> {
    whole: &'a mut T,
    key: &'a mut K,
    value: &'a mut V,
}

unsafe impl<'a, T, K, V> Owns for Focus<'a, T, K, V> {
    ghost Value = { specs.focus.Focus T K V };
    ghost decode = { specs.focus.decode T-decode K-decode V-decode };
    ghost reads_ends = { true };
    ghost definition = { specs.focus.definition Self-mir T-name K-name V-name lifetime-a };
}

unsafe impl<T: Send, K: Send, V: Send> Send for Focus<'_, T, K, V> {}

unsafe impl<T: Sync, K: Sync, V: Sync> Sync for Focus<'_, T, K, V> {}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] T, #[may_dangle] K, #[may_dangle] V> Drop<
    m,
> for Focus<'a, T, K, V> {
    ghost dropped = { λ it. Lift {0, m} ((it.value.new ≡ it.value.old) × (it.whole.new ≡ it.whole.old)) };

    #[inline]
    fn drop(&mut self);
}

impl<'a, T, K, V> Focus<'a, T, K, V> {
    /// It gives the whole back if there is no entry.
    #[inline(always)]
    pub(crate) fn new<F>(whole: &'a mut T, find: F) -> Result<Self, &'a mut T>
    where
        F: FnOnce(&mut T) -> Option<Held<'_, K, V>> + Unconditional,
        ensures { Focuses (F-FnOnce.post find) whole result }
    {
        let whole = &raw mut *whole;
        match find_in(unsafe { &mut *whole }, find) {
            Ok(entry) => {
                let (key, value) = entry;
                let Unshared { target: key } = key;
                Ok(Focus {
                    whole: unsafe { &mut *whole },
                    key,
                    value,
                })
            }
            Err(_absent) => Err(unsafe { &mut *whole }),
        }
    }

    #[inline(always)]
    pub(crate) fn get(&self) -> (&K, &V)
        ensures { (result.0.now ≡ self.now.key) × (result.1.now ≡ self.now.value.old) }
    {
        (self.key, self.value)
    }

    #[inline(always)]
    pub(crate) fn get_mut(&mut self) -> &mut V
        ensures value { result.old ≡ self.old.value.old }
        ensures writes_back { self.new ≡ specs.focus.with_value self.old result.new }
    {
        self.value
    }

    #[inline(always)]
    pub(crate) fn into_mut(self) -> &'a mut V
        ensures { (result ≡ self.value) × (self.whole.new ≡ self.whole.old) }
    {
        let Focus {
            whole: _,
            key: _,
            value,
        } = self;
        value
    }

    #[inline(always)]
    pub(crate) fn into_whole(self) -> &'a mut T
        ensures { (result ≡ self.whole) × (self.value.new ≡ self.value.old) }
    {
        let Focus {
            whole,
            key: _,
            value: _,
        } = self;
        whole
    }
}

/// A match moves all of a `Result`, which leaves no drop to prove by hand.
#[inline(always)]
fn find_in<T, K, V, F>(whole: &mut T, find: F) -> Result<Held<'_, K, V>, ()>
where
    F: FnOnce(&mut T) -> Option<Held<'_, K, V>> + Unconditional,
    ensures { F-FnOnce.post find whole (elim result [ Ok it ↦ Some it | Err _ ↦ None ]) }
{
    find(whole).ok_or(())
}
