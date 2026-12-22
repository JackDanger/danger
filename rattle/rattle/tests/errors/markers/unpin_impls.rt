// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl of `Unpin` needs each `pin` field to be `Unpin`.

struct Fixed;

impl !Unpin for Fixed {}

struct Any<T>(pin T);

impl<T> Unpin for Any<T> {}

enum Later {
    Loose(Fixed),
    Held(u8, pin Fixed),
}

impl Unpin for Later {}

// These two are accepted.

struct Mixed<A, B>(pin A, B);

impl<A: Unpin, B> Unpin for Mixed<A, B> {}

struct Loose(Fixed);

impl Unpin for Loose {}
