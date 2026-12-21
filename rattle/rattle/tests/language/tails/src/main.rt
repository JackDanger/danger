// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A crate's own pointer to a type that ends in a `dyn`, and a guard that lends one uniquely.

use core::marker::{PhantomData, Unconditional};
use core::ops::{DerefUnsized, DerefUnsizedMut};
use std::object::{BoxDyn, DynDrop, FromSized, MutDyn, RefDyn, Table};

// ---- What ends in the `dyn`

struct Tag;

#[derive(Drop)]
#[tail_ref_form(RefTagged, Tag)]
struct Tagged<T, K = u8> {
    tag: K,
    value: T,
}

impl<T> Tagged<T> {
    fn new(value: T) -> Tagged<T> {
        Tagged { tag: 7, value }
    }

    fn tag(&self) -> u8 {
        self.tag
    }
}

struct RefTagged<'a, D> {
    tag: u8,
    value: RefDyn<'a, D>,
}

impl<D> Clone for RefTagged<'_, D> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<D> Copy for RefTagged<'_, D> {}

impl<'a, D> RefTagged<'a, D> {
    fn tag(self) -> u8 {
        self.tag
    }

    fn value(self) -> RefDyn<'a, D> {
        self.value
    }
}

impl<'a, T, D> FromSized<&'a Tagged<T>> for RefTagged<'a, D> {
    type Value = T;
    type Bounds = D;

    ghost coerces = { λ _ _ _. ⊤ };

    fn from_sized(source: &'a Tagged<T>, table: Table<T, D>) -> Self {
        RefTagged { tag: source.tag, value: RefDyn::from_sized(&source.value, table) }
    }
}

// ---- The pointer

#[derive(Drop)]
#[tail_form(OwnerTail)]
struct Owner<T>(T);

impl<T> Owner<T> {
    fn new(value: T) -> Owner<T> {
        Owner(value)
    }
}

struct OwnerTail<D, C, O> {
    tag: u8,
    value: BoxDyn<D>,
    holder: PhantomData<(C, O)>,
}

impl<D: DynDrop, C, O> Drop for OwnerTail<D, C, O> {
    fn drop(&mut self);
}

impl<T, D> FromSized<Owner<Tagged<T>>> for OwnerTail<D, Tagged<D>, Tag> {
    type Value = T;
    type Bounds = D;

    ghost coerces = { λ _ _ _. ⊤ };

    fn from_sized(source: Owner<Tagged<T>>, table: Table<T, D>) -> Self {
        let Owner(Tagged { tag, value }) = source;
        OwnerTail { tag, value: BoxDyn::from_sized(Box::new(value), table), holder: PhantomData }
    }
}

impl<'a, D> DerefUnsized<'a> for OwnerTail<D, Tagged<D>, Tag> {
    type Ref = RefTagged<'a, D>;

    fn deref(&'a self) -> RefTagged<'a, D> {
        RefTagged { tag: self.tag, value: self.value.as_ref() }
    }
}

impl<D, C, O> OwnerTail<D, C, O> {
    fn guard(&mut self) -> GuardDyn<'_, D> {
        GuardDyn(&mut self.value)
    }
}

// ---- The guard

#[dyn_form(GuardDyn)]
struct Guard<'a, T>(&'a mut T);

struct GuardDyn<'a, D>(&'a mut BoxDyn<D>);

impl<D> Drop for GuardDyn<'_, D> {
    fn drop(&mut self);
}

impl<'a, 'b: 'a, D> DerefUnsized<'a> for GuardDyn<'b, D> {
    type Ref = RefDyn<'a, D>;

    fn deref(&'a self) -> RefDyn<'a, D> {
        self.0.as_ref()
    }
}

impl<'a, 'b: 'a, D> DerefUnsizedMut<'a> for GuardDyn<'b, D> {
    type Mut = MutDyn<'a, D>;

    fn deref_mut(&'a mut self) -> MutDyn<'a, D> {
        self.0.as_mut()
    }
}

// ---- Using them

trait Register {
    fn get(&self) -> u8;
    fn set(&mut self, value: u8);
}

impl Register for u8 {
    fn get(&self) -> u8 {
        *self
    }

    fn set(&mut self, value: u8) {
        *self = value;
    }
}

fn read(tagged: &Tagged<dyn Register + Drop>) -> u8 {
    tagged.tag() ^ tagged.value().get()
}

fn clear(register: &mut (dyn Register + Drop)) {
    register.set(0);
}

fn shared(guard: Guard<'_, dyn Register + Drop + 'static>) -> u8 {
    guard.get()
}

#[unconfined]
fn main() {
    let mut owner: Owner<Tagged<dyn Register + Drop>> = Owner::new(Tagged::new(1u8));
    println!("{} {} {}", owner.tag(), Tagged::tag(&owner), read(&owner));
    println!("{} {}", read(&*owner), read(&Tagged::new(2u8)));

    owner.guard().set(3);
    println!("{}", shared(owner.guard()));
    let mut guard = owner.guard();
    clear(&mut *guard);
    println!("{}", (*guard).get());

    let mut last = 0;
    let mut callback: Owner<Tagged<dyn FnMut(&u8) -> u8 + Unconditional + Drop>> =
        Owner::new(Tagged::new(move |next: &u8| core::mem::replace(&mut last, next.wrapping_add(1))));
    callback.guard()(&4);
    println!("{}", (*callback.guard())(&0));
}
