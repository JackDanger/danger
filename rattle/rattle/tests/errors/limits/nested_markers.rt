// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each level asks two things of the next, and the last fails.

struct Shared<T>(*mut T);

unsafe impl<T: Send + Sync> Send for Shared<T> {}
unsafe impl<T: Send + Sync> Sync for Shared<T> {}

struct S<T>(Shared<T>);

type Six<T> = S<S<S<S<S<S<T>>>>>>;

fn send<T: Send>() {}

fn deep() {
    send::<Six<Six<Six<Six<Six<Six<*mut u8>>>>>>>();
}
