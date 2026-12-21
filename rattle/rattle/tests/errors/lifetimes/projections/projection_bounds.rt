// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A bound on such a type holds only at the lifetimes that it names.

trait Lends<'a> {
    type Item;

    fn lend(byte: &'a u8) -> Self::Item;
}

trait Mark {}

fn copied<T: for<'a> Lends<'a>>(short: &u8)
where
    <T as Lends<'static>>::Item: Copy,
{
    let item = T::lend(short);
    let (first, second) = (item, item);
}

fn dropped<T: for<'a> Lends<'a>>(short: &u8)
where
    <T as Lends<'static>>::Item: Drop,
{
    T::lend(short);
}

fn send<X: Send + Drop>(sent: X) {}

fn sent<T: for<'a> Lends<'a>>(short: &u8)
where
    for<'a> <T as Lends<'a>>::Item: Drop,
    <T as Lends<'static>>::Item: Send,
{
    send(T::lend(short));
}

fn converted<T: for<'a> Lends<'a>>(short: &u8) -> &'static u8
where
    <T as Lends<'static>>::Item: Into<&'static u8>,
{
    T::lend(short).into()
}

fn called<T, F>(short: &u8, call: &F) -> &'static u8
where
    T: for<'a> Lends<'a>,
    F: Fn(<T as Lends<'static>>::Item) -> &'static u8,
{
    call(T::lend(short))
}

fn marked<T: for<'a> Lends<'a>>()
where
    for<'a> <T as Lends<'a>>::Item: Mark,
{
}

fn forwarded<T: for<'a> Lends<'a>>()
where
    <T as Lends<'static>>::Item: Mark,
{
    marked::<T>();
}

struct Same;

impl<'a> Lends<'a> for Same {
    type Item = &'a u8;

    fn lend(byte: &'a u8) -> &'a u8 {
        byte
    }
}

impl Mark for &'static u8 {}

fn at_an_impl() {
    marked::<Same>();
}

trait Itself {
    type Same;
}

impl<U> Itself for U {
    type Same = U;
}

fn marked_through_impl<T: for<'a> Lends<'a>>()
where
    for<'a> <<T as Lends<'a>>::Item as Itself>::Same: Mark,
{
}

fn through_an_impl() {
    marked_through_impl::<Same>();
}

// The dialect's implicit `Drop` is for every lifetime too.

struct Linear<'a>(&'a u8);

impl Drop for Linear<'static> {
    fn drop(&mut self) {}
}

#[derive(Drop)]
struct Once;

impl<'a> Lends<'a> for Once {
    type Item = Linear<'a>;

    fn lend(byte: &'a u8) -> Linear<'a> {
        Linear(byte)
    }
}

mod dialect {
    #![dialect(Rust)]

    pub fn drops<T: for<'a> super::Lends<'a>>(short: &u8) {
        T::lend(short);
    }
}

fn lost(short: &u8) {
    dialect::drops::<Once>(short);
}
