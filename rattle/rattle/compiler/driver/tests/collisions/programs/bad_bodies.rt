// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each function below `send` has an error.

#![dialect(Rust)]

// id: 256
// id: app::absent
// id: app::absent!
// id: app::Choice::Absent
// id: app::Raw::impl-Copy
// id: app::Raw::impl-Send
// id: app::Speak::absent
// id: low::Unshared::impl-Send

mod inner {
    fn private() {}

    pub fn public() {}
}

enum Choice {
    Present,
}

struct Raw(*const u8);

struct Plain(u8);

trait Speak {
    fn loud(&self) {}
}

impl Speak for Plain {}

macro_rules! present {
    () => {};
}

fn send<T: Send>(_: T) {}

fn forges_send(it: Raw) {
    send(it)
}

fn forges_foreign_send(it: low::Unshared) {
    send(it)
}

fn forges_copy(it: Raw) -> (Raw, Raw) {
    (it, it)
}

fn forges_impl(it: Raw) {
    it.loud()
}

fn calls_private() {
    inner::private()
}

fn calls_private_method(it: low::Square) -> u8 {
    it.secret()
}

fn calls_absent() {
    absent()
}

fn calls_absent_method<T: Speak>(it: T) {
    it.absent()
}

fn calls_absent_macro() {
    absent!();
}

fn names_absent_variant() -> Choice {
    Choice::Absent
}
