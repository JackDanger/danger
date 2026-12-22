// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bounds, closures, generic associated types and picks that have no generated proof.

pub mod families;
pub mod freed;
pub mod keys;
pub mod lasting;
pub mod picks;

pub trait Run {
    fn run(&self);
}

impl Run for u8 {
    #[total]
    fn run(&self) {}
}

// Limit: A closure that needs `'a: 'r` from a parameter `&'r X<'a>` at a fixed `'a`, if it is returned or becomes a `dyn` or a pointer.
// Error: a result that needs a bound between lifetimes
pub mod closure_result {
    pub struct Token<'a>(&'a str);

    pub fn case<'a>() -> impl for<'r> Fn(&'r Token<'a>) -> &'r str {
        |token| token.0
    }
}

// Limit: A method that needs that bound, if its trait has `&'r Self::Item<'a>` there.
// Error: which the caller's trait doesn't have
pub mod called_result {
    pub struct Token<'a>(&'a str);

    impl Token<'_> {
        fn text(&self) -> &str {
            self.0
        }
    }

    pub trait Read {
        type Item<'a>;

        fn read<'r, 'a>(token: &'r Self::Item<'a>) -> &'r str;
    }

    impl Read for u8 {
        type Item<'a> = Token<'a>;

        fn read<'r, 'a>(token: &'r Token<'a>) -> &'r str {
            token.text()
        }
    }
}

// Limit: An `async` block that outlives a type parameter, even if it doesn't use it.
// Error: a call that needs a bound between lifetimes
pub mod unused_type {
    pub fn case<T>() -> std::pin::Pin<Box<dyn Future<Output = u8> + Drop>> {
        Box::pin(async { 1 })
    }
}

// Limit: Keeping a bound for longer than its type is declared to live, as `spawn(|| T::run())` does.
// Error: passing on a bound that may be kept
pub mod kept_bound {
    pub trait Run {
        fn run();
    }

    pub fn case<T: Run>() {
        std::thread::spawn(|| T::run()).join();
    }
}

// Limit: Passing an impl for a type that isn't `'static`, if a method that a `dyn` can call by `&self` says `where Self: 'static`.
// Error: passing on a bound that may be kept
pub mod static_by_reference {
    pub trait Source {
        fn keep(&self)
        where
            Self: 'static,
        {}
    }

    impl<P: Source> Source for Option<P> {}

    fn take<P: Source>(_: &P) {}

    pub fn case<P: Source>(source: &Option<P>) {
        take(source)
    }
}

// Limit: Calling a method that says `where Self: 'static`, on a `dyn` or a type that is `'static` only by another lifetime.
// Error: a bound that lacks it
pub mod static_by_a_lifetime {
    pub trait Source {
        fn keep(self)
        where
            Self: 'static;
    }

    pub fn case<'a: 'static, P: Source + 'a>(source: P) {
        source.keep()
    }
}

// Limit: Calling a method that says `where Self: 'static`, on a `dyn` or a type that is `'static` only by another lifetime.
// Error: a bound that lacks it
pub mod static_in_a_dyn {
    pub trait Source: Drop {
        fn keep(self)
        where
            Self: 'static;
    }

    pub fn case(source: Box<dyn Source>) {
        source.keep()
    }
}

// Limit: The same for one in a struct's field, as in an `AssertUnwindSafe`, even with that bound.
// Error: passing something that may have a `requires` as `Unconditional`
pub mod unconditional_in_field {
    use core::marker::Unconditional;
    use std::panic::AssertUnwindSafe;

    fn apply<F: FnOnce() + Unconditional>(work: F) {
        work()
    }

    pub fn case<F: FnOnce() + Unconditional>(work: F) {
        apply(AssertUnwindSafe(work))
    }
}

// Limit: A closure for `map` or `filter` that needs a fact about the items.
// Error: so its goals have to hold at any argument
pub mod mapped {
    fn half(n: u8) -> u8
        requires { 0 < n }
    {
        (n - 1) / 2
    }

    pub fn case() -> Option<u8> {
        (1..9u8).map(|n| half(n)).next()
    }
}

// Limit: Passing a parameter's closure as `Unconditional`, unless it has that bound too.
// Error: passing on a closure as `Unconditional`
pub mod unconditional {
    fn apply<F: Fn() + Unconditional>(_: &F) {}

    pub fn case<F: Fn()>(work: &F) {
        apply(work)
    }
}

// Limit: Using an impl for a bound or a `dyn`, if a method's lifetimes differ from its trait's.
// Error: a method whose lifetimes differ
pub mod generic_elided {
    pub trait Visit<'a> {
        fn visit<V>(text: &'a str, visitor: &V);
    }

    impl<'a> Visit<'a> for u8 {
        fn visit<V>(_: &str, _: &V) {}
    }

    fn apply<'a, T: Visit<'a>>(_: &'a T) {}

    pub fn case() {
        apply(&0u8)
    }
}

// Limit: Using an impl for a bound or a `dyn`, if a method's lifetimes differ from its trait's.
// Error: a method whose lifetimes differ
pub mod fewer_lifetimes {
    pub trait Meet {
        fn meet(&self, other: &u8);
    }

    impl Meet for u8 {
        fn meet<'a>(&'a self, _: &'a u8) {}
    }

    pub fn case(it: &u8) -> &dyn Meet {
        it
    }
}

// Limit: Two traits whose generic methods call each other through their bounds.
// Error: a generic method that needs one of its own bound's
pub mod leads_back {
    pub trait Serialize {
        fn serialize<S: Sink>(&self, sink: &S);
    }

    pub trait Sink {
        fn put<T: Serialize>(&self, it: &T);
    }

    impl Sink for u8 {
        fn put<T: Serialize>(&self, it: &T) {
            it.serialize(self)
        }
    }
}

// Limit: An `Any` bound on `char` or on a type with arguments, such as `Option<u8>`.
// Error: `Any` for a type
pub mod any_option {
    fn apply<T: std::any::Any>() {}

    pub fn case() {
        apply::<Option<u8>>()
    }
}

// Limit: An `Any` bound on `char` or on a type with arguments, such as `Option<u8>`.
// Error: `Any` for a type
pub mod any_char {
    fn apply<T: std::any::Any>() {}

    pub fn case() {
        apply::<char>()
    }
}

// Limit: In a trait's method, giving a bound like `T: Lasting`, where `trait Lasting: 'static`, a type that only a `where` or an associated type bounds.
// Error: may be kept for longer than its type is known to live
pub mod lasting_by_a_where {
    pub trait Lasting: 'static {}

    pub trait Counter {
        fn count<T: Lasting>(&self, it: &T) -> u8;
    }

    pub trait Case {
        fn case<C: Counter>(&self, counter: &C) -> u8
        where
            Self: Lasting,
        {
            counter.count(self)
        }
    }
}

// Limit: A total recursive call that is given an impl other than the caller's own bounds.
// Error: a total recursive call that is given an impl
pub mod another_impl {
    #[total]
    pub fn case<T: crate::Run>(again: bool) {
        if again {
            case::<u8>(false);
        }
    }
}

// Limit: A total generic method that passes on its own impl.
// Error: a generic member that needs an impl which calls back
pub mod own_impl {
    pub trait Run {
        fn run<T>(&self);
    }

    #[total]
    fn help<R: Run>(_it: &R) {}

    impl Run for u8 {
        #[total]
        fn run<T>(&self) {
            help(self)
        }
    }
}

// Limit: A total method and its trait's total default body that call each other.
// Error: an inherited default that need each other
pub mod total_default {
    pub trait Walk {
        fn step(&self, again: bool);

        #[total]
        fn finish(&self) {
            self.step(false)
        }
    }

    impl Walk for u8 {
        #[total]
        fn step(&self, again: bool) {
            if again {
                self.finish();
            }
        }
    }
}

// Limit: In a total function, giving a bound's generic method a bound that has a generic method too.
// Error: of a generic method that is given another
pub mod total_generic {
    pub trait Sink {
        fn put<T>(&self, it: &T);
    }

    pub trait Serialize {
        fn serialize<S: Sink>(&self, sink: &S);
    }

    #[total]
    pub fn case<T: Serialize, S: Sink>(it: &T, sink: &S) {
        it.serialize(sink)
    }
}

// Limit: In a total function, giving a bound's generic method a bound that has a generic method too.
// Error: of a generic method that is given another
pub mod total_own_trait {
    pub trait Parser {
        fn or<P: Parser>(&self, other: &P);
    }

    #[total]
    pub fn case<P: Parser>(one: &P, other: &P) {
        one.or(other)
    }
}

// Limit: Passing `X<T>`'s impl of an `unsafe trait` with ghost members, unless `T` has such a bound too.
// Error: an impl of an `unsafe trait`
pub mod unsafe_trait {
    pub unsafe trait Pool {
        ghost heap: { specs.Model → specs.Model } = { λ it. it };

        fn clear(&self);
    }

    pub struct Over<T>(T);

    unsafe impl<T> Pool for Over<T> {
        fn clear(&self) {}
    }

    fn apply<P: Pool>() {}

    pub fn case<T>() {
        apply::<Over<T>>()
    }
}

// Limit: Meeting a bound like `for<'a> &'a T: Hash` by an impl, if its trait has a generic method.
// Error: meeting a `for<'a>` bound by an impl
pub mod for_all_method {
    pub trait Visit {
        fn visit<V>(&self, visitor: &V);
    }

    impl<'a> Visit for &'a u8 {
        fn visit<V>(&self, _: &V) {}
    }

    fn needs<T>()
    where
        for<'a> &'a T: Visit,
    {}

    pub fn case() {
        needs::<u8>()
    }
}

// Limit: Passing a `for<'a, 'b>` bound with an associated type for one that fixes just one of them.
// Error: for one that fixes just one of them
pub mod partly_fixed {
    pub trait Join<'a, 'b> {
        type Joined;
    }

    fn needs<'b, T: for<'a> Join<'a, 'b>>(_: &'b u8) {}

    pub fn case<T: for<'a, 'b> Join<'a, 'b>>(right: &u8) {
        needs::<T>(right)
    }
}

// Limit: Passing on a closure whose captures can be dropped or cloned only at some lifetimes.
// Error: can be dropped or cloned only at some lifetimes
pub mod limited_drop {
    pub struct Lent<'a>(&'a u8);

    impl Drop for Lent<'static> {
        fn drop(&mut self) {}
    }

    fn read(lent: &Lent<'_>) -> u8 {
        *lent.0
    }

    pub fn case(lent: Lent<'static>) {
        drop(move || read(&lent))
    }
}

// Limit: Copying a type with a lifetime by a bound like `Pair<'a, T>: Copy`, unless an impl gives the same.
// Error: where that lifetime may differ
pub mod marker_at_lifetime {
    #[derive(Clone, Copy)]
    pub struct Pair<'a, T>(T, &'a u8);

    pub fn case<'a, T>(it: Pair<'a, T>) -> (Pair<'a, T>, Pair<'a, T>)
    where
        Pair<'a, T>: Copy,
    {
        (it, it)
    }
}

// Limit: Giving a bound like `K: Borrow<Q>` to a function that writes `K: 'a`, if `Q` ends before `'a`.
// Error: a bound between lifetimes which the function's trait doesn't have
pub mod ends_before_a_written_lifetime {
    pub trait Like<Q> {
        fn like(&self, other: Q);
    }

    impl Like<&u8> for u8 {
        fn like(&self, _: &u8) {}
    }

    fn find<'a, K: Like<Q> + 'a, Q>(key: &K, wanted: Q, found: &'a u8) -> &'a u8 {
        key.like(wanted);
        found
    }

    pub fn case(found: &u8) -> &u8 {
        let wanted = 1u8;
        find(&2u8, &wanted, found)
    }
}

// Limit: A call that needs `T: 'a`, where the caller has `I: Iterator<Item = T>` and the callee only `I: Iterator`.
// Error: a bound between lifetimes which the function's trait doesn't have
pub mod fixed_by_the_caller {
    fn same<I: Iterator>(items: &I) -> &I {
        items
    }

    pub fn case<I: Iterator<Item = T>, T>(items: &I) -> &I {
        same(items)
    }
}

// Limit: Keeping an associated type for `'a` only because several arguments of its trait outlive that.
// Error: a bound between lifetimes which the function's trait doesn't have
pub mod outlives_by_several {
    use core::ops::Add;

    fn kept<'a, T: Clone + 'a>(_it: &T, owner: &'a u8) -> &'a u8 {
        owner
    }

    pub fn case<'a, A: Add<B> + 'a, B: 'a>(sum: &A::Output, owner: &'a u8) -> &'a u8
    where
        A::Output: Clone,
    {
        kept(sum, owner)
    }
}

// Limit: Giving a bound like `F: Fn(&T) -> &u8` to a trait's generic method.
// Error: a bound between lifetimes which the function's trait doesn't have
pub mod lends_in_a_generic_method {
    use core::marker::Unconditional;

    pub trait Sorts {
        fn by<T, F: Fn(&T) -> &u8>(key: &F);
    }

    pub fn case<S: Sorts, T, F: Unconditional + Fn(&T) -> &u8>(key: &F) {
        S::by(key)
    }
}

// Limit: A trait's method that needs `T: 'a`, where both are its own and one of its bounds names `'a`.
// Error: a bound between lifetimes which the function's trait doesn't have
pub mod outlives_a_picked_lifetime {
    pub trait Named<'a> {
        fn name(&self) -> &u8;
    }

    pub trait Pass {
        fn case<'a, T: Named<'a>>(it: &'a T) -> &'a u8 {
            it.name()
        }
    }
}

// Limit: Passing on such a bound at a fixed lifetime.
// Error: bound at a fixed lifetime
pub mod ranked_at_fixed {
    pub trait Pick<'a> {
        fn pick<X>(&self, item: &X);
    }

    fn fixed<'a, T: Pick<'a>>(_: &T, _: &'a u8) {}

    pub fn case<T: for<'a> Pick<'a>>(it: &T, number: &u8) {
        fixed(it, number)
    }
}
