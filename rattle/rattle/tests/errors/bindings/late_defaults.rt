// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A default that needs a bound is resolved once all the parameters are in scope.

struct Later<I: Iterator, A = (I::Item, B), B = u8>(I, A, B);

struct Unbounded<I, A = <I as Iterator>::Item>(I, A);

trait Source {
    type Item;
}

impl Source for u8 as Wide {
    type Item = u64;
}

struct Peeked<S: Source, I = S::Item>(S, I);

type Named = Peeked<Wide>;
