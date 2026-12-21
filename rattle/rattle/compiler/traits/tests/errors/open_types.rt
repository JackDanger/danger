// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// In each of these, a type that isn't known yet would choose which code runs.

#![dialect(Rust)]

struct Wrap<X>(X);

impl TryFrom<u8> for Wrap<()> {
    type Error = ();

    fn try_from(_: u8) -> Result<Self, ()> {
        Err(())
    }
}

impl From<i32> for Wrap<()> {
    fn from(_: i32) -> Self {
        Wrap(())
    }
}

fn by_sole_conversion() {
    let _ = Wrap::<()>::try_from(1);
}

fn by_open_cast(twice: &&u8) {
    let cast = twice as _;
    let same = cast;
}

fn unchanged<T>(value: T) -> T {
    value
}

fn by_later_pattern(twice: &&u8) {
    let mut slot = None;
    slot = Some(match slot {
        None => unchanged(twice),
        Some::<&u8>(once) => once,
    });
}
