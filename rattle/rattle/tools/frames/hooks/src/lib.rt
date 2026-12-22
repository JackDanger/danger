// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Takes the place of `compiler/backend/hooks`, and prints a record of each function's inlined frames.
//!
//! It only reads what it is shown, so the compiler writes the same code with it.

#![targets("x86_64-linux")]
#![dialect(Rust)]

mod generating;
mod index;
pub mod listing;
pub mod matching;
mod optimizing;
mod read;

use base::{ItemId, Name};
use generating::Generating;
use ids::Label;
use mir::{BodyBuf, Function, PackedFunction, Statement};
use o3_graph::Graph;
use optimizing::Optimizing;
use std::cell::RefCell;
use std::io::{self, Write};
use std::sync::Mutex;
use x64_assemble::places::Places;

thread_local! {
    static OPTIMIZING: RefCell<Optimizing> = RefCell::new(Optimizing::new());
    /// `None` for a function that the MIR optimizer left alone.
    static GENERATING: RefCell<Option<Generating>> = RefCell::new(None);
}

static PRINTING: Mutex<()> = Mutex::new(());

pub fn optimizing() {
    OPTIMIZING.set(Optimizing::new());
}

pub fn inlining() {
    OPTIMIZING.with_borrow_mut(|it| it.expect_inlining());
}

pub fn rewritten(old: &BodyBuf, new: &BodyBuf) {
    OPTIMIZING.with_borrow_mut(|it| it.follow_pass(old.as_body(), new.as_body()));
}

pub fn optimized(id: &ItemId, name: &Name, function: &PackedFunction) {
    OPTIMIZING
        .replace(Optimizing::new())
        .finish(*id, name, function.get().body.clone());
}

pub fn lowering(id: &ItemId, function: &Function<'_>) {
    GENERATING.set(Generating::new(*id, function.body.clone()));
}

pub fn statement(statement: &Statement<'_>, graph: &Graph, open: &Option<Label>, pending: usize) {
    with_generating(|it| it.lower(statement, graph, *open, pending));
}

pub fn lowered(graph: &Graph) {
    with_generating(|it| it.start_mid(graph));
}

pub fn mid(function: &mid::Func) {
    with_generating(|it| it.follow_mid(function));
}

pub fn selected(function: &wide_x64_low::Func) {
    with_generating(|it| it.follow_selection(function));
}

pub fn assembled(
    function: &wide_x64_low::Func,
    items: &x64_asm::Code,
    places: &Places,
    code: &object::Code,
) {
    if let Some(generating) = GENERATING.take() {
        let bytes = generating
            .finish(function, &items.items[..items.nitems], places, code)
            .to_bytes();
        let _held = PRINTING.lock();
        io::stdout()
            .write_all(&bytes)
            .and_then(|_| io::stdout().flush())
            .expect("can't print a record");
    }
}

fn with_generating(action: impl FnOnce(&mut Generating)) {
    GENERATING.with_borrow_mut(|state| {
        if let Some(generating) = state {
            action(generating);
        }
    });
}
