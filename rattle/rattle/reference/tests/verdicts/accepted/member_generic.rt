// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= valid

trait N {}
trait A<P> {
    type X;
    fn f<T: N, F: Fn(P) -> Self::X>(&self, t: &T, f: &F, p: &P);
}
impl<U, V> A<Option<V>> for (U, V) {
    type X = U;
    fn f<Q: N, G: Fn(Option<V>) -> U>(&self, t: &Q, f: &G, p: &Option<V>) {}
}
fn main() -> u8 { 0 }
