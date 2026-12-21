// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 2 1 6 2 2 2 1 9 8 2 7 returns 0

fn say(digit: u8) { let _ = std::io::write(1, &[48 + digit, 10]); }

trait Name {
    fn name() -> u8;
}
impl Name for u8 {
    fn name() -> u8 { 1 }
}
impl Name for u16 {
    fn name() -> u8 { 2 }
}
impl Name for i32 {
    fn name() -> u8 { 3 }
}
impl<T: Name> Name for Option<T> {
    fn name() -> u8 { T::name() + 4 }
}
fn show<T: Name>(_: &T) { say(T::name()) }

trait Pick<T> {}
impl<S> Pick<u16> for S {}
impl Pick<u8> for bool {}
fn picked<S: Pick<T>, T: Name>() { say(T::name()) }
fn by_impl<S>() { picked::<S, _>() }
fn by_bound<S: Pick<u8>>() { picked::<S, u8>() }

trait Source {
    type Item: Name;
    type Next: Source;
}
trait Into {
    type Item;
    type It: Source<Item = Self::Item>;
}
impl Source for u8 {
    type Item = u16;
    type Next = Option<u8>;
}
impl<T: Source> Source for Option<T> {
    type Item = Option<T::Item>;
    type Next = T;
}
impl Into for bool {
    type Item = u16;
    type It = u8;
}
fn nested<T: Source>() {
    say(<<T::Next as Source>::Item as Name>::name());
    say(<<<T::Next as Source>::Next as Source>::Item as Name>::name())
}
fn equated<U: Name, T: Into<Item = U>>() { say(<<T::It as Source>::Item as Name>::name()) }

trait Two<A: Name, B: Name>: Get<A> + Get<B> {
    fn both() {
        say(B::name());
        say(A::name());
        say(<Self as Get<B>>::get());
        say(<Self as Get<A>>::get())
    }
}
trait Get<T> {
    fn get() -> u8;
}
impl Get<u8> for () {
    fn get() -> u8 { 8 }
}
impl Get<u16> for () {
    fn get() -> u8 { 9 }
}
impl Two<u8, u16> for () {}

trait Only {}
impl Only for u16 {}
impl Only for bool {}
fn only<T: Only>(_: &T) {}

fn main() -> u8 {
    by_impl::<bool>();
    by_bound::<bool>();
    nested::<u8>();
    equated::<_, bool>();
    <() as Two<_, _>>::both();
    let (a, b) = (1, 1);
    show(&a);
    show(&Some(b));
    only(&a);
    0
}
