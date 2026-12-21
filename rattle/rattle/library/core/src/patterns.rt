// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the compiler calls to match the pattern of an array. `slice::patterns` has the calls for a slice.

use crate::array::take_each;
use crate::marker::{Model, PhantomData};
use crate::mem::Discriminant;
use crate::process::abort;
use crate::slice::patterns::split_first_mut;
use crate::slice::to_mut_array;
use crate::slot::{self, Slot};

/// These two have no `requires`, so that a function which may panic gets no goal.
pub const fn as_array<T, const N: usize>(rest: &[T]) -> &[T; N]
    ensures { result.now ≡ rest.now }
    panics_only_if { ¬ (length rest.now ≡ N) }
{
    rest.as_array().unwrap()
}

pub const fn as_mut_array<T, const N: usize>(rest: &mut [T]) -> &mut [T; N]
    ensures before { result.old ≡ rest.old }
    ensures after { length result.new ≡ N → rest.new ≡ result.new }
    panics_only_if { ¬ (length rest.old ≡ N) }
{
    if rest.len() != N {
        abort();
    }
    to_mut_array(rest)
}

/// For an element that has the wrong variant, though earlier tests rule that out.
pub const fn mismatch() -> !
    ensures { ⊥ }
    panics_only_if { ⊤ }
{
    abort()
}

// A pattern that moves out of an array opens it in some room, and takes each element in turn. The lengths are
// numbers there, so a generated proof meets each `requires` by computing.

/// Holds the elements meanwhile.
pub struct Room<T, const N: usize>([Slot<T>; N]);

/// The elements that haven't been taken. It has no `Drop`, so none can be left behind.
pub struct Left<'a, T, const N: usize> {
    slots: &'a mut [Slot<T>],
    ghost full: { specs.slot.AreFull slots.old },
    ghost count: { length slots.old ≡ N },
}

impl<'a, T, const N: usize> Model for Left<'a, T, N> {
    ghost Value = { List T };
    ghost Left = { λ slots. specs.slot.contents slots.old };
}

#[inline(always)]
pub fn room<T, const N: usize>() -> Room<T, N> {
    Room(slot::empty_array())
}

#[inline(always)]
pub fn open<'a, T, const N: usize>(room: &'a mut Room<T, N>, items: [T; N]) -> Left<'a, T, N>
    ensures { result ≡ items }
{
    slot::fill_array(&mut room.0, items);
    Left { slots: &mut room.0 }
}

#[inline(always)]
pub fn take<'a, T, const N: usize, const M: usize>(left: Left<'a, T, N>) -> (T, Left<'a, T, M>)
    requires { N ≡ 1 + M }
    ensures { left ≡ result.0 ∷ result.1 }
{
    let Left { slots } = left;
    let (first, rest) = split_first_mut(slots);
    (first.take(), Left { slots: rest })
}

#[inline(always)]
pub fn take_several<'a, T, const N: usize, const M: usize, const K: usize>(
    left: Left<'a, T, N>,
) -> ([T; K], Left<'a, T, M>)
    requires { N ≡ K + M }
    ensures { left ≡ result.0 ++ result.1 }
{
    let Left { slots } = left;
    let (front, rest) = slots.split_at_mut(K);
    (take_each(front), Left { slots: rest })
}

#[inline(always)]
pub fn finish<T>(left: Left<'_, T, 0>)
    ensures { left ≡ [] }
{
    let Left { slots: _slots } = left;
}

#[inline(always)]
pub fn close<T, const N: usize>(room: Room<T, N>) {
    let Room(slots) = room;
    crate::mem::forget(slots)
}

/// What a call of `mem::discriminant` becomes.
#[inline]
pub const fn discriminant_with<T>(bits: u64) -> Discriminant<T> {
    Discriminant { bits, of: PhantomData }
}

/// What a call of `Simd::swizzle` or `Simd::shuffle` becomes, if its types and indices are known. After
/// the vectors come constants: the result's count, and a byte for each index, from the lowest. All lanes
/// have one type, and each index is in range.
#[intrinsic = "simd_shuffle"]
pub unsafe fn simd_shuffle<From, To>(
    first: From,
    second: From,
    count: u64,
    a: u64,
    b: u64,
    c: u64,
    d: u64,
    e: u64,
    f: u64,
    g: u64,
    h: u64,
) -> To;
