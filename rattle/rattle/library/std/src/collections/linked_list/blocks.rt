// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values in blocks of their own, with an owner that has no size. Only contracts know which blocks it has.
//!
//! So a caller keeps the addresses, and shows that each is the one at some index. No code reads an index.

use crate::alloc::{allocate_one, deallocate_one};
use crate::intrinsics;
use core::marker::{Model, Owns, PhantomData};

pub(super) type Address = *mut u8;

pub(super) struct Node<L, T> {
    pub(super) links: L,
    pub(super) value: T,
}

impl<L, T> Model for Node<L, T> {
    ghost Value = { specs.linked.Node L T };
    ghost Node = { λ links value. record { links = links; value = value } };
}

#[derive(Clone, Copy)]
pub(super) struct Links {
    pub(super) previous: Address,
    pub(super) next: Address,
}

impl Model for Links {
    ghost Value = { specs.linked.Links };
    ghost Links = { λ previous next. record { previous = previous; next = next } };
}

unsafe impl Send for Links {}
unsafe impl Sync for Links {}

/// A contract sees a list of addresses and values. It never frees a block when it is dropped.
pub(super) struct Blocks<T>(PhantomData<T>);

unsafe impl<T> Owns for Blocks<T> {
    ghost Value = { List (specs.linked.Entry T) };
    ghost decode = { specs.linked_owning.decode T-decode };
    ghost agrees = { true };
    ghost definition = { specs.linked_owning.definition T-name };
}

unsafe impl<T: Sync> Sync for Blocks<T> {}

/// Nodes whose links can only be read, and whose values can be changed. A contract sees each value as a `&mut`.
pub(super) struct Lent<'a, L, T>(PhantomData<(&'a L, &'a mut Node<L, T>)>);

unsafe impl<'a, L, T> Owns for Lent<'a, L, T> {
    ghost Value = { List (specs.linked.Entry (specs.linked.Node L (specs.MutValue T))) };
    ghost decode = { specs.linked_owning.decode (specs.linked_owning.decode_lent L-decode T-decode) };
    ghost definition = { specs.linked_owning.lent_definition lifetime-a L-name T-name };
}

unsafe impl<L: Sync, T: Sync> Sync for Lent<'_, L, T> {}

impl<T> Blocks<T> {
    #[inline]
    pub(super) const fn new() -> Blocks<T>
        ensures { result ≡ [] }
    {
        Blocks(PhantomData)
    }

    #[inline]
    pub(super) fn get(&self, index: usize, at: Address) -> &T
        requires { specs.linked.IsAt self.now index at }
        ensures { specs.linked.Has self.now index at result.now }
    {
        unsafe { &*(at as *mut T) }
    }

    #[inline]
    pub(super) fn get_mut(&mut self, index: usize, at: Address) -> &mut T
        requires { specs.linked.IsAt self.old index at }
        ensures value { specs.linked.Has self.old index at result.old }
        ensures writes_back { self.new ≡ specs.vec.set self.old index (specs.linked.entry at result.new) }
    {
        unsafe { &mut *(at as *mut T) }
    }

    /// Takes over `other`'s blocks, from `start` on.
    #[inline]
    pub(super) fn take_from(&mut self, other: &mut Blocks<T>, start: usize)
        ensures gains { self.new ≡ self.old ++ drop start other.old }
        ensures leaves { other.new ≡ take start other.old }
    {
    }
}

impl<#[may_dangle] T> Blocks<T> {
    #[inline]
    pub(super) fn remove(&mut self, index: usize, at: Address) -> T
        requires { specs.linked.IsAt self.old index at }
        ensures value { specs.linked.Has self.old index at result }
        ensures rest { self.new ≡ specs.linked.without self.old index }
    {
        let value = unsafe { intrinsics::load(at as *mut T) };
        unsafe { deallocate_one::<T>(intrinsics::retype(at)) };
        value
    }
}

impl<T> Blocks<Node<Links, T>> {
    #[inline]
    pub(super) fn insert(&mut self, index: usize, node: Node<Links, T>) -> Address
        ensures { self.new ≡ specs.linked.with_one self.old index (specs.linked.entry result node) }
    {
        let block = allocate_one::<Node<Links, T>>();
        unsafe {
            let at: *mut Node<Links, T> = intrinsics::retype(block);
            intrinsics::store(at, node);
            at as Address
        }
    }
}

impl<L, T> Blocks<Node<L, T>> {
    #[inline]
    pub(super) fn lend(&mut self) -> Lent<'_, L, T>
        ensures before { specs.linked.olds result ≡ self.old }
        ensures after { self.new ≡ specs.linked.news result }
    {
        Lent(PhantomData)
    }
}

impl<'a, L, T> Lent<'a, L, T> {
    #[inline]
    pub(super) fn take(&mut self, index: usize, at: Address) -> (&'a L, &'a mut T)
        requires { specs.linked.IsAt self.old index at }
        ensures node { specs.linked.Has self.old index at (record { links = result.0.now; value = result.1 }) }
        ensures rest { self.new ≡ specs.linked.without self.old index }
    {
        let node = at as *mut Node<L, T>;
        unsafe { (&(*node).links, &mut (*node).value) }
    }
}

unsafe impl<#[may_dangle] T> Drop for Blocks<T> {
    #[inline]
    fn drop(&mut self);
}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] L, #[may_dangle] T> Drop<m> for Lent<'a, L, T> {
    ghost dropped = { λ it. Lift {0, m} (specs.linked.news it ≡ specs.linked.olds it) };

    #[inline]
    fn drop(&mut self);
}
