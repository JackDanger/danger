// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::Halved;
use pool::Pool;
use std::sync::Arc;

fn new_table() -> Arc<Vec<Halved>> {
    let mut table = Vec::new();
    for whole in 0..2000 {
        table.push(Halved::new(whole));
    }
    Arc::new(table)
}

fn halves(table: &[Halved]) -> Vec<&u32> {
    let mut found = Vec::new();
    for entry in table {
        found.push(entry.half());
    }
    found
}

#[partial]
fn check(found: &[&u32])
    panics_only_if { ⊤ }
{
    for index in 0..found.len() {
        assert!(*found[index] as usize == index / 2);
    }
}

#[partial]
fn race(pool: &Pool, table: &[Halved]) {
    for found in &pool.map(
        &[0u8; 8],
        |_|
            panics_only_if { ⊥ }
        { halves(table) },
    ) {
        check(found);
    }
}

#[test]
#[partial]
fn keeps_its_value() {
    let halved = Halved::new(14);
    assert!(halved.half.get().is_none());
    assert!(*halved.half() == 7);
    assert!(halved.half.get().is_some());
}

#[test]
#[partial]
fn racing_threads_get_the_value() {
    let pool = Pool::new(8);
    for _round in 0..200 {
        race(&pool, new_table().as_slice());
    }
}
