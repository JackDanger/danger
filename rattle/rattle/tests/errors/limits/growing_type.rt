// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Family {
    type Member;
}

struct Holder<T: Family>(T::Member);
struct Grows<T>(Holder<Next<T>>);
struct Next<T>(T);

impl<T> Family for Next<T> {
    type Member = Grows<Next<T>>;
}

struct Start(Grows<u8>);

fn pass(start: Start) -> Start {
    start
}
