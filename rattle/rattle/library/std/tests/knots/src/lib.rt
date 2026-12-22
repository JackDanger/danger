// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type with a model may hold itself through a cell, a lock or a weak pointer.

use core::marker::Model;
use std::cell::{Cell, OnceCell, RefCell};
use std::rc::{Rc, Weak};
use std::sync::{Arc, Mutex, RwLock};

#[derive(Drop)]
pub struct Shared {
    key: u32,
    next: Option<Rc<RefCell<Shared>>>,
}

impl Model for Shared {
    ghost Value = { ℕ };
    ghost Shared = { λ key _. key };
    ghost any = { 0 };
}

#[derive(Drop)]
pub struct Child {
    key: u32,
    next: Weak<Child>,
}

impl Model for Child {
    ghost Value = { ℕ };
    ghost Child = { λ key _. key };
    ghost any = { 0 };
}

#[derive(Drop)]
pub struct Locked {
    key: u32,
    next: Option<Arc<Mutex<Locked>>>,
}

impl Model for Locked {
    ghost Value = { ℕ };
    ghost Locked = { λ key _. key };
    ghost any = { 0 };
}

#[derive(Drop)]
pub struct Swapped {
    key: u32,
    next: Cell<Option<Box<Swapped>>>,
}

impl Model for Swapped {
    ghost Value = { ℕ };
    ghost Swapped = { λ key _. key };
    ghost any = { 0 };
}

#[derive(Drop)]
pub struct Late {
    key: u32,
    next: OnceCell<Box<Late>>,
}

impl Model for Late {
    ghost Value = { ℕ };
    ghost Late = { λ key _. key };
    ghost any = { 0 };
}

#[derive(Drop)]
pub struct Watched {
    key: u32,
    next: std::sync::Weak<RwLock<Watched>>,
}

impl Model for Watched {
    ghost Value = { ℕ };
    ghost Watched = { λ key _. key };
    ghost any = { 0 };
}

pub fn key(node: &Shared) -> u32
    ensures { result ≡ node.now }
{
    node.key
}
