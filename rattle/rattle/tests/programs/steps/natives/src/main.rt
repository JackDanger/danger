// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls through an `Rc` and an `Arc` of a `dyn` that are proved not to panic.

use std::rc::Rc;
use std::sync::Arc;

trait Native {
    fn call(&self) -> u8;
}

#[derive(Drop)]
#[total]
struct Constant(u8);

impl Native for Constant {
    #[total]
    fn call(&self) -> u8 {
        self.0
    }
}

#[derive(Drop)]
struct Table {
    near: Rc<dyn Native + Drop>,
    far: Arc<dyn Native + Drop>,
    ghost calm: { CallsNeverPanic near × CallsNeverPanic far },
}

#[total]
fn install() -> Table {
    Table { near: Rc::new(Constant(3)), far: Arc::new(Constant(4)) }
}

#[never_panics]
fn copy(table: &Table) -> Table {
    Table { near: table.near.clone(), far: table.far.clone() }
}

#[never_panics]
fn sum(table: &Table) -> u8 {
    table.near.call().wrapping_add(table.far.call())
}

fn main() -> u8 {
    sum(&copy(&install()))
}
