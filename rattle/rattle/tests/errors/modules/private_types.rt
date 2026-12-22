// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

mod door {
    #[derive(Clone, Copy)]
    struct Key(u8);

    #[derive(Clone, Copy)]
    pub struct Lock {
        pub pins: u8,
        pub key: Key,
    }

    pub fn key() -> Option<Key> {
        None
    }

    pub fn spare() -> impl Copy {
        Key(1)
    }
}

fn returned() -> bool {
    door::key().is_some()
}

fn in_a_field(lock: door::Lock) {
    let key = lock.key;
}

fn in_a_pattern(lock: door::Lock) {
    let door::Lock { pins, key: _ } = lock;
}

// These are fine.

fn around_the_field(lock: door::Lock) -> door::Lock {
    let door::Lock { pins, .. } = lock;
    door::Lock { pins, ..lock }
}

fn behind_impl_trait() {
    let spare = door::spare();
}

mod frame {
    struct Size;

    trait Fits<T> {}

    pub trait Sealed: Fits<Size> {}
}

fn in_a_supertrait(sealed: &dyn frame::Sealed) {
    let same = sealed;
}
