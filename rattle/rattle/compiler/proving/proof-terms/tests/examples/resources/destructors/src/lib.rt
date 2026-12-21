// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Written drops. A contract covers the body and the drops of the fields, so its `self` is the value.

use core::marker::Model;

pub struct Reset<'a> {
    is_armed: bool,
    target: &'a mut u8,
}

impl<'a> Drop for Reset<'a> {
    ghost dropped = { λ it. Lift (it.is_armed ≡ true → it.target.new ≡ 0) };

    fn drop(&mut self) {
        if !self.is_armed {
            return;
        }
        *self.target = 0;
    }
}

pub fn after_reset() -> u8
    ensures { result ≡ 0 }
{
    let mut count = 1;
    {
        let _reset = Reset { is_armed: true, target: &mut count };
    }
    count
}

pub enum Slot<'a> {
    Vacant,
    Owned(Box<u8>),
    Lent(&'a mut u8),
}

impl<'a> Drop for Slot<'a> {
    ghost dropped = { λ it. Lift ((target : _) → it ≡ types.Lent target → target.new ≡ 0) };

    fn drop(&mut self) {
        if let Slot::Lent(target) = self {
            **target = 0;
        }
    }
}

pub enum Either<L, R> {
    Left(L),
    Right(R),
}

impl<L: Drop, R: Drop> Drop for Either<L, R> {
    ghost dropped = { λ it. (left : _) → it ≡ types.Left left → L-Drop.dropped left };

    fn drop(&mut self);
}

pub struct Cursor<'a>(&'a mut u8, Option<&'a mut u8>);

impl Drop for Cursor<'_> {
    fn drop(&mut self) {
        if let Some(next) = self.1.take() {
            self.0 = next;
        }
    }
}

/// The field is dropped as the body left it.
pub struct Counted<T> {
    item: T,
    count: u8,
}

impl<T: Drop> Drop for Counted<T> {
    ghost dropped = { λ it. T-Drop.dropped it.item };

    fn drop(&mut self)
        total_if { T-Drop.drop-total_if this-call self.item }
    {
        self.count = 0;
    }
}

pub struct Quiet(u8);

impl<level l> Drop<l> for Quiet logic l {
    fn drop(&mut self)
        spec { λ run. partial (λ _ _. no_effects) (λ _ _. Unit) run (λ _ _ _. Lift {l, l} (Unit {l})) }
    {
        self.0 = 0;
    }
}

/// The body learns the invariant, and has to keep it.
pub struct Letter {
    page: Box<u8>,
    stamps: u8,
    ghost is_paid: { 0 < stamps },
}

impl Model for Letter {
    ghost Value = { ℕ };
    ghost Letter = { λ page _. page };
}

impl Drop for Letter {
    fn drop(&mut self) {
        *self.page = self.stamps - 1;
        self.stamps = 1;
    }
}

pub struct Watch<'a, 'b>(&'a u8, &'b mut bool);

unsafe impl<#[may_dangle] 'a, 'b> Drop for Watch<'a, 'b> {
    fn drop(&mut self) {
        *self.1 = true;
    }
}

pub fn dangling(is_done: &mut bool) {
    let _watch;
    let watched = 1;
    _watch = Watch(&watched, is_done);
}

// A drop doesn't assume the methods of a bound that mentions what may dangle, so its caller needn't show them.

pub trait Finish {
    fn finish(&self);
}

pub trait Visit<T>: Finish + Drop {
    fn visit(&self, it: &T) -> u8;
}

impl Finish for bool {
    fn finish(&self) {}
}

impl<'a> Visit<&'a u8> for bool {
    fn visit(&self, it: &&'a u8) -> u8 {
        **it
    }
}

pub struct Visited<T, V>(T, V);

unsafe impl<#[may_dangle] T: Drop, V: Visit<T>> Drop for Visited<T, V> {
    fn drop(&mut self) {
        self.1.finish()
    }
}

pub fn dangling_under_a_bound() {
    let _visited;
    let byte = 1u8;
    _visited = Visited(&byte, true);
}

pub struct Node {
    next: Option<Box<Node>>,
}

impl Drop for Node {
    fn drop(&mut self) {
        let mut next = self.next.take();
        while let Some(mut node) = next {
            next = node.next.take();
        }
    }
}
