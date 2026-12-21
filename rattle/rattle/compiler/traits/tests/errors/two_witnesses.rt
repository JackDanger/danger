// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The two bounds give two witnesses of `Base`, so the impl of `Near` is for another type.
// Only a witness differs, so lookup mustn't go on to `Far`.

trait Base {
    type Item;
}

trait Left: Base {}
trait Right: Base {}

struct Holder<A: Base>(A);

trait Near {
    fn pick(&self) {}
}

trait Far {
    fn pick(&self) {}
}

impl<A: Left> Near for Holder<A> {}

impl<T> Far for &T {}

fn both<A: Right + Left>(holder: &Holder<A>) {
    holder.pick();
}

fn right<A: Right>(_: &Holder<A>) {}

fn base_first<A: Base + Right>(_: &Holder<A>) {}

fn passes_on<A: Left + Right>(holder: &Holder<A>) {
    base_first(holder);
    right(holder);
}
