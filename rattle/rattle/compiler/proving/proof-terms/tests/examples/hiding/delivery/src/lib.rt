// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! It knows `shelves` only by what `shopping` passes on.

use shopping::{Pile, Shelf, Ticket};

pub struct Van<T>(Pile<T>, Shelf, Ticket<T>);

fn share<T: Sync>(_value: &T) {}

fn load(van: &mut Van<u8>) {
    share(&van.0);
    share(&*van);
    van.1.count = 1;
}
