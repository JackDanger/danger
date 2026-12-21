// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bounds that reach one trait by two routes have one record of its ghost members.

pub mod impls;
pub mod pointers;

use std::hash::Hash;

pub fn hash_first<T: Hash + Eq>(x: &T, y: &T) -> bool
    ensures { result ≡ T-PartialEq.eq x.now y.now }
{
    x.eq(y)
}

pub fn declared_last<T: Ord + Hash + PartialEq>(x: &T, y: &T) -> bool
    ensures { result ≡ T-PartialEq.eq x.now y.now }
{
    hash_first(x, y)
}

pub fn at_an_impl<T: Eq + Hash>(x: &Option<T>, y: &Option<T>) -> bool {
    hash_first(x, y)
}

pub fn at_a_number(x: u8) -> bool
    ensures { result ≡ true }
{
    declared_last(&x, &x)
}

pub trait Base: Drop {
    ghost value: { Self → ℕ };

    fn get(&self) -> u8
        ensures { result ≡ value self.now };
}

pub trait Left: Base {
    fn left(&self) -> u8
        ensures { result ≡ Self-Base.value self.now };
}

pub trait Right: Base {
    fn right(&self) -> u8
        ensures { result ≡ Self-Base.value self.now };
}

pub trait Both: Left + Right {}

pub fn by_right<T: Both>(x: &T) -> u8
    ensures { result ≡ T-Base.value x.now }
{
    x.right()
}

fn by_either<T: Left + Right>(x: &T) -> u8 {
    x.right()
}

pub trait Keys {
    type Of<T>: Left + Right;

    fn same<K: Hash + Eq>(&self, key: &K) -> bool {
        hash_first(key, key)
    }
}

pub fn through_generic_members<X: Keys>(keys: &X, key: &X::Of<u8>) -> bool {
    by_either(key) == 0 && keys.same(&1u8)
}

pub trait Reads<B: Base> {
    fn read(&self, base: &B) -> u8
        ensures { result ≡ B-Base.value base.now };
}

pub fn through_a_parameter<B: Base, R: Reads<B>>(reader: &R, base: &B) -> u8
    ensures { result ≡ B-Base.value base.now }
{
    reader.read(base)
}

/// It has no contracts, so its `K: Ord` isn't shared.
pub trait Holds<K: Ord> {
    fn key(&self) -> &K;
}

pub trait Cache<K: Hash + Eq> {
    fn has(&self, key: &K) -> bool {
        hash_first(key, key)
    }
}

fn is_less<K: Ord, H: Holds<K>>(one: &H, other: &H) -> bool {
    one.key().lt(other.key())
}

pub fn beside_an_impl<K: Ord, H: Holds<Option<K>>>(one: &H) -> bool {
    is_less::<Option<K>, H>(one, one)
}
