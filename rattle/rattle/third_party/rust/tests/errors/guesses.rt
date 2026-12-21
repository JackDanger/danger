// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

// Choosing a type or a method here would take a guess from a bound, or solving without limit.

trait Accepts<U> {}

impl<T, U> Accepts<U> for T {}

fn give<T: Accepts<U>, U: Drop>(value: U) {}

// The bound suggests that this number is a `u16`.
fn by_guess<T: Accepts<u16>>() {
    give::<T, _>(1);
}

// This one is fine.
fn by_argument<T: Accepts<u16>>() {
    give::<T, _>(1u16);
}

trait Endless {
    fn name(&self) {}
}

impl<T> Endless for T where (T, T): Endless {}

// Giving up on the first method mustn't choose a later one.
fn by_giving_up(flag: &bool) {
    flag.name();
}

trait Source {
    type Item;
}

impl Source for u8 {
    type Item = bool;
}

trait Holds<U> {}

impl<T: Source> Holds<T::Item> for Option<T> {}

fn holds_bool<T: Holds<bool>>() {}

// This one is fine too.
fn by_projection_in_header() {
    holds_bool::<Option<u8>>();
}

trait Near {
    fn pick(&self) {}
}

trait Far {
    fn pick(&self) {}
}

impl<P: core::ops::Deref> Near for Option<P> {}

impl<T> Far for &Option<T> {}

// This would call `Near`'s method if references were `Deref`.
fn by_missing_impl(maybe: &Option<&u8>) {
    maybe.pick();
}

trait Takes<U> {}

fn take<'a, T: Takes<&'a U>, U: 'a>() {}

// `&_` could be read to fit both bounds.
fn by_rival<'a, T: Takes<&'a u8> + Takes<&'a [u8]>>() {
    take::<T, _>();
}

#[derive(Clone, Copy)]
struct Lent<'a, T>(&'a T);

fn unpinned<T: Unpin + Drop>(value: T) {}

// Through the field, the bound suggests that this number is a `u64`.
fn by_field<'a>() where &'a u64: Unpin {
    unpinned(Lent(&0));
}

trait Declares {
    type Inner: Accepts<u16>;
}

trait Offers<U> {
    fn offer(&self, value: &U) {}
}

impl<T: Accepts<U>, U> Offers<U> for (T,) {}

// A bound on an associated type invites a guess too.
fn by_declared_bound<T: Declares>(single: &(T::Inner,)) {
    single.offer(&true);
}

fn ignore<T, U: Drop>(value: U) {}

// A guess at a goal in a callee's header might make the second number a `u16`.
fn by_default<T: Accepts<u16>>() {
    ignore::<bool, _>(1);
    ignore::<T, _>(2);
}

trait Make<A> {
    fn make(from: A) -> Self;
}

trait Become<B> {
    fn convert(self) -> B;
}

impl<T> Make<T> for T {
    fn make(from: T) -> T {
        from
    }
}

impl<A, B: Make<A>> Become<B> for A {
    fn convert(self) -> B {
        B::make(self)
    }
}

// This one is fine, since the result's type leads to the bound.
fn by_result<T: Make<u8>>(byte: u8) -> T {
    byte.convert()
}

trait Indexed {
    fn index(self, flag: bool) -> bool;
}

impl Indexed for &[u8] {
    fn index(self, flag: bool) -> bool {
        flag
    }
}

// So is this: core's own `index` is private.
fn by_own_index(bytes: &[u8]) -> bool {
    bytes.index(true)
}

// Indexing an array is built in, but the bound still suggests that the element is a `u8`.
fn by_element<const N: usize>() where [u8; N]: core::ops::Index<usize, Output = u8> {
    let _ = [1; N][0];
}
