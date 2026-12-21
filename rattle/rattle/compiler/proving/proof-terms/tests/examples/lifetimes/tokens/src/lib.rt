// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call shows that each of its type arguments is live, unless its callee marks that one.

fn identity<T>(it: T) -> T {
    it
}

fn twice<T>(it: T) -> T {
    identity(identity(it))
}

fn wrapped<T>(it: T) -> Option<T> {
    identity(Some(it))
}

fn first<T>(pair: &(T, T)) -> &T {
    identity(&pair.0)
}

pub fn at_a_borrow(byte: &u8) -> u8 {
    *twice(byte)
}

pub fn at_a_local() -> u8 {
    let pair = (1u8, 2u8);
    let _kept = wrapped(&pair);
    *first(&pair)
}

// A drop has its type's token, unless it marks that type. Then its helpers have to mark it too.

fn look<T>(_it: *const T) {}

fn ignore<#[may_dangle] T>(_it: *const T) {}

pub struct Looking<T>(*const T);

impl<T> Drop for Looking<T> {
    fn drop(&mut self) {
        look(self.0);
    }
}

pub struct Ignoring<T>(*const T);

impl<#[may_dangle] T> Ignoring<T> {
    fn stop(&mut self) {
        ignore(self.0);
    }
}

unsafe impl<#[may_dangle] T> Drop for Ignoring<T> {
    fn drop(&mut self) {
        self.stop();
    }
}

// A call through a bound gives the token even if the trait marks the type.

pub trait Looker {
    fn see<#[may_dangle] T>(&self, it: *const T) {
        ignore(it);
    }
}

impl Looker for u8 {}

impl Looker for u16 {
    fn see<T>(&self, it: *const T) {
        look(it);
    }
}

fn by_a_looker<L: Looker, T>(looker: &L, it: *const T) {
    looker.see(it);
}

pub fn by_each_looker(it: *const &u8) {
    by_a_looker(&1u8, it);
    by_a_looker(&1u16, it);
}

// `T` is only known to last the call, so a parameter that is reassigned has to end with it.

fn same<T>(it: &T) -> &T {
    it
}

pub fn reassigned<T>(mut it: &T) {
    it = same(it);
    let _kept = it;
}

pub fn on_one_branch<T>(mut it: &T, is_taken: bool) {
    if is_taken {
        it = same(it);
    }
    let _kept = it;
}

pub fn in_a_loop<T>(mut it: &T, repeats: bool) {
    while repeats {
        it = same(it);
    }
}

fn rest<T>(all: &[T]) -> &[T] {
    all
}

fn rest_mut<T>(all: &mut [T]) -> &mut [T] {
    all
}

pub fn two_slices<T>(mut read: &[T], mut written: &mut [T], repeats: bool) {
    while repeats {
        read = rest(read);
        written = rest_mut(written);
    }
}

pub fn by_a_copy<T>(it: &T, repeats: bool) {
    let mut at = it;
    while repeats {
        at = same(at);
    }
}

// A method's own parameter lives for ever if it says so.

fn keep<T: 'static>(it: T) -> T {
    it
}

pub trait Keeper {
    fn kept<T: 'static>(&self, it: T) -> T;
}

impl Keeper for u8 {
    fn kept<T: 'static>(&self, it: T) -> T {
        keep(it)
    }
}

impl Keeper for u16 {
    fn kept<T>(&self, it: T) -> T {
        identity(it)
    }
}

fn by_a_bound<K: Keeper>(keeper: &K) -> bool {
    keeper.kept(true)
}

pub fn by_each_impl() -> bool {
    by_a_bound(&1u8) && by_a_bound(&1u16)
}

// A closure needs the token of what an inner one captures.

fn discard<F: FnOnce() + Unconditional>(work: F) {
    work()
}

pub fn through_two_closures<T>(it: &T) {
    discard(move || {
        discard(move || {
            let _kept = it;
        })
    })
}

// A method of a family's bound is given the tokens of the family's arguments.

pub trait Depth {
    fn depth(&self) -> u8;
}

impl Depth for u8 {
    fn depth(&self) -> u8 {
        0
    }
}

impl<T: Depth> Depth for Option<T> {
    fn depth(&self) -> u8 {
        1
    }
}

pub trait Family {
    type Of<T: Depth>: Depth;
}

impl Family for () {
    type Of<T: Depth> = Option<T>;
}

fn depth_of<F: Family>(it: &F::Of<u8>) -> u8 {
    it.depth()
}

pub fn by_a_family() -> u8 {
    depth_of::<()>(&None)
}

pub struct Written<T>(T);

impl<T: Drop> Drop for Written<T> {
    fn drop(&mut self);
}

pub async fn in_a_future<T: Drop>(it: Written<T>) -> Written<T> {
    it
}

pub async fn awaits_it<T: Drop>(it: Written<T>) -> Written<T> {
    in_a_future(it).await
}

pub fn drops_it(it: &u8) {
    let _future = in_a_future(Written(it));
}

pub fn in_a_closure<T: Drop>(it: Written<T>) -> impl FnOnce() + Drop {
    move || drop(it)
}
