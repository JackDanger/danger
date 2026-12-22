// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A thread local's drop has to end, and a derived one does if its fields' do.

#![dialect(Rust)]

use std::cell::RefCell;

#[derive(Default)]
struct Table {
    names: Names,
    last: Option<(Names, u8)>,
}

#[derive(Default)]
struct Names(Vec<String>);

thread_local! {
    static TABLE: RefCell<Table> = RefCell::default();
}

// These three stay partial, and so have no goals.
enum List {
    End,
    More(Box<List>),
}

struct Handler(Box<dyn Fn()>);

struct HoldsHandler(Handler);

fn main() {
    assert!(TABLE.with_borrow(|it| it.names.0.is_empty() && it.last.is_none()));
}
