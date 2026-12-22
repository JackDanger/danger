// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A `dyn` with two bounds on one trait. Each has to be met by its own impl.

pub trait G<T> {
    fn get(&self) -> T;
}

pub trait Again {
    fn me(&self) -> &Self;
}

#[derive(Clone, Copy)]
pub struct S<'x>(&'x u16);

static BYTE: u8 = 1;

impl<'x> G<&'static u8> for S<'x> {
    fn get(&self) -> &'static u8 {
        &BYTE
    }
}

impl<'x> G<&'x u16> for S<'x> {
    fn get(&self) -> &'x u16 {
        self.0
    }
}

impl<'x> G<u32> for S<'x> {
    fn get(&self) -> u32 {
        1
    }
}

impl<'x> Again for S<'x> {
    fn me(&self) -> &Self {
        self
    }
}

fn second<T: G<&'static u16>>(it: &T) -> &'static u16 {
    it.get()
}

pub fn bad_last<'r, 'x: 'r>(it: &'r S<'x>) -> &'r (dyn G<&'static u8> + G<&'static u16> + 'r) {
    it
}

pub fn bad_first<'r, 'x: 'r>(it: &'r S<'x>) -> &'r (dyn G<&'static u16> + G<&'static u8> + 'r) {
    it
}

fn read<'r>(it: &'r (dyn Again + G<&'static u8> + G<&'static u16> + 'r)) -> &'static u16 {
    second(it.me())
}

pub fn bad_leak() -> &'static u16 {
    let local = 7u16;
    let holder = S(&local);
    read(&holder)
}

pub fn alike<'r, 'x: 'r>(it: &'r S<'x>) -> &'r (dyn G<&'static u8> + G<&'x u16> + 'r) {
    it
}

pub fn plain_last<'r, 'x: 'r>(it: &'r S<'x>) -> &'r (dyn G<&'x u16> + G<u32> + 'r) {
    it
}

pub fn plain_first<'r, 'x: 'r>(it: &'r S<'x>) -> &'r (dyn G<u32> + G<&'x u16> + Again + 'r) {
    it
}

pub trait Fixed: G<&'static u16> {}

pub trait Named {
    type Name;
}

pub trait Both<'x>: Named + Fixed + G<&'x u16> {}

pub fn bad_part<'r, 'x>(it: &'r (dyn Both<'x> + 'r)) -> &'static u16 {
    it.get()
}

pub fn part<'r, 'x>(it: &'r (dyn Both<'x> + 'r)) -> &'x u16 {
    it.get()
}

// A witness has to be for the hidden type's own `for<..>`.

pub trait Calls {
    fn call(&self);
}

impl Calls for fn(&'static u8) {
    fn call(&self) {}
}

pub fn bad_by_impl(it: &fn(&u8)) -> &dyn Calls {
    it
}

pub fn by_impl<'r>(it: &'r fn(&'static u8)) -> &'r dyn Calls {
    it
}

pub fn bad_by_bound<T: 'static>(it: &mut Box<dyn Fn(&T)>) -> &mut dyn Calls
where
    Box<dyn Fn(&'static T)>: Calls,
{
    it
}

pub fn by_bound<T: 'static>(it: &mut Box<dyn Fn(&T)>) -> &mut dyn Calls
where
    Box<dyn Fn(&T)>: Calls,
{
    it
}
