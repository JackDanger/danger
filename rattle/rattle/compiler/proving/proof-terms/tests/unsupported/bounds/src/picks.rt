// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call's ghosts, and a trait's members at `Brand`.

pub trait Key {
    ghost key: { ℕ };
}

impl Key for std::marker::Brand {
    ghost key = { 0 };
}

fn keyed<K: Key>(value: u8)
    requires { value ≡ K-Key.key }
{
}

fn exactly(value: u8)
    ghost picked: { ℕ }
    requires { value ≡ picked }
{
}

// Limit: A pick at `Brand` that reads an argument whose type has a lifetime or a parameter.
// Error: its tactic doesn't prove
pub mod borrowed {
    pub fn case(value: &u8) {
        super::keyed::<std::marker::Brand>(*value)
    }
}

// Limit: A pick that reads an argument of an `async fn`.
// Error: its tactic doesn't prove
pub mod in_async {
    pub async fn case(value: u8) {
        super::exactly(value)
    }
}

// Limit: Two different picks for one trait at `Brand`, in one function.
// Error: its tactic doesn't prove
pub mod two_picks {
    use super::keyed;
    use std::marker::Brand;

    pub fn case() {
        keyed::<Brand>(1);
        keyed::<Brand>(2)
    }
}

// Limit: Holding a value that is keyed by `Brand`, in the function that picks its members.
// Error: a value that is keyed by `Brand`
pub mod held {
    use super::Key;
    use std::marker::{Brand, PhantomData};

    #[keyed_by(Key)]
    #[derive(Drop)]
    pub struct Keyed<K: Key> {
        key: u8,
        mark: PhantomData<K>,
        ghost is_key: { key ≡ K-Key.key },
    }

    fn make<K: Key>() -> Option<Keyed<K>> {
        None
    }

    pub fn case() {
        let _it = make::<Brand>();
    }
}
