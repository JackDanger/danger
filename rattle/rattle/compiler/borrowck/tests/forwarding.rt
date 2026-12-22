// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn by_reference<T, F: FnMut(&T) -> bool>(a: &mut Vec<T>, mut f: F) { a.retain(&mut f) }
fn as_once<T, F: Fn(&T) -> bool>(v: Option<T>, f: F) -> Option<T> { v.filter(f) }
fn of_a_borrow<'t, F: FnMut(&&'t u8) -> bool>(a: &mut Vec<&'t u8>, mut f: F) { a.retain(&mut f) }
fn of_an_item<I: Iterator, F: FnMut(&I::Item) -> bool>(a: &mut Vec<I::Item>, mut f: F) { a.retain(&mut &mut f) }

trait Takes<A> {}
struct Holder<U>(U);
impl<'a, T, U: 'a> Takes<&'a T> for Holder<U> {}
fn wants<T, F: for<'a> Takes<&'a T>>(_t: T, _f: F) {}
fn holds_the_same<T>(t: T, u: T) { wants(t, Holder(u)) }
fn bad_holds_another_type<T, U>(t: T, u: U) { wants(t, Holder(u)) }
fn bad_holds_another_borrow<'t, 'u>(t: *mut &'t u8, u: *mut &'u u8) { wants(t, Holder(u)) }

fn by_key<T, K, F: FnMut(&T) -> K>(_all: &[T], _key: F) {}
fn named_in_argument<'a>(v: &[&'a [u8]]) { by_key(v, |b: &&'a [u8]| -> (&'a [u8], usize) { (b, 1) }); }
fn named_in_let<'a>(v: &&'a u8) -> &'a u8 { let get = |b: &&'a u8| -> &'a u8 { *b }; get(v) }
fn bad_named_is_not_bound<'a>(_v: &'a u8) { let get = |b: &'a u8| *b; let x = 1; get(&x); }
fn bad_elided_is_not_named<'a>(v: &'a u8) -> &'a u8 { let get = |b: &u8| -> &'a u8 { b }; get(v) }

// A witness keeps its range, even where the types that imply it aren't named.

trait Casts<'a, T> { fn cast(t: T) -> &'a u8; }
trait Explains<'a, T, Why>: Casts<'a, T> {}
trait Tells<'a, T> { type Why; }
fn casts<T, X: for<'a> Casts<'a, T>>() {}
fn in_range<'x, T: 'x, X: for<'a> Explains<'a, T, &'a T>>(t: T) -> &'x u8 { X::cast(t) }
fn bad_method<T, X: for<'a> Explains<'a, T, &'a T>>(t: T) -> &'static u8 { X::cast(t) }
fn bad_supertrait<T, X: for<'a> Explains<'a, T, &'a T>>() { casts::<T, X>() }
fn bad_dyn<T, X: for<'a> Tells<'a, T, Why = &'a T>>(x: &X) { let _wider: &dyn for<'a> Tells<'a, T> = x; }

// An impl's header has to be well formed at each use, or in all of a bound's range.

trait Gives<'a, T> { type Given; }
impl<'a, T> Gives<'a, T> for u8 { type Given = &'a T; }
impl<'a, T> Gives<'a, T> for Option<&'a T> { type Given = (); }
trait Keeps { type Kept; }
impl<T> Keeps for Holder<T> { type Kept = &'static T; }
trait Lends { type Item<'a>: 'a where Self: 'a; fn lend(&self) -> Self::Item<'_>; }
fn gives<T, X: Gives<'static, T>>(_t: T) {}
fn keeps<X: Keeps>() {}
fn twice<F: for<'a> Takes<&'a &'a u8>>(_f: F) {}
fn nested<'x, F: for<'a> Fn(&&u8, &'x &'a u8)>(_f: F) {}
fn bad_associated_type(x: &u8) { gives::<_, u8>(x) }
fn bad_self_type(x: &u8) { gives::<_, Option<&&u8>>(x) }
fn bad_with_no_lifetime<T>() { keeps::<Holder<T>>() }
fn bad_outlives_itself<U>(u: U) { twice(Holder(u)) }
fn of_nested_borrows<'x, F: for<'a> Fn(&&u8, &'x &'a u8)>(f: F) { nested(&f); nested(|_, _| {}) }
trait Skips<'a> { fn skip(); fn skip_twice(); }
impl<'a, T> Skips<'a> for &'a [T] { fn skip() {} fn skip_twice() { Self::skip(); Self::skip() } }
struct Items<'a, I: Iterator>(&'a [I::Item]);
fn drops_items<I: Iterator>(_items: Items<I>) {}
fn of_a_supertrait<'x>(v: &'x [u8]) -> Option<&'x u8> { v.iter().rfind(|it| **it > 0) }
fn of_a_lent_item<'x, T: Lends, F: Fn(&T::Item<'x>) -> bool>(t: &'x T, f: F) -> bool { Some(t.lend()).filter(&f).filter(|_| true).is_some() }

// A bound on an open associated type has the range of the bound that it is taken from.

fn count<T>(list: &T) -> usize where for<'a> &'a T: IntoIterator { list.into_iter().count() }
fn of_an_impl<T>(list: &Vec<T>) -> usize { count::<Vec<T>>(list) }
fn in_a_closure<T>(list: &T) -> usize where for<'a> &'a T: IntoIterator { let get = || count::<T>(list); get() }
fn count_lent<T: Lends>(t: &T) -> usize where for<'a> T::Item<'a>: Iterator { t.lend().count() }
fn of_a_family<T: Lends>(t: &T) -> usize where for<'a> T::Item<'a>: Iterator { count_lent(t) }
fn passes_open<T, X: for<'a> Tells<'a, T>>() {}
fn bad_omitted_binding<T, X: for<'a> Tells<'a, T, Why = &'a T>>() { passes_open::<T, X>() }
