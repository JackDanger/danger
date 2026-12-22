// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A field first assumes that one of the crate's types has a marker, and then resolves again.

trait Job {
    type Out;
}

struct Task<T>(T);

impl<T: Send> Job for Task<T> {
    type Out = u8;
}

struct Pool<J: Job>(J);

struct Local(*mut u8);

struct Unsent(Pool<Task<(u8, Local)>>);

struct Holder<T>(T);

struct Held(Pool<Task<Holder<Local>>>);

struct Projected(<Task<Local> as Job>::Out);
