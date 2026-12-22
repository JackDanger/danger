// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opening a `dyn` in a function that does IO, takes locks or has starred clauses.

use std::sync::{Leveled, Mutex};

pub trait Shape: Clone + Drop {
    fn is_round(&self) -> bool;
}

// IO

#[total]
fn quietly()
    ensures io { io.new ≡ io.old }
{}

fn quietly_with<T: Shape>(shape: &T)
    ensures io { io.new ≡ io.old }
{
    shape.is_round();
}

pub fn around_io(shape: &dyn Shape, other: &dyn Shape) -> bool
    ensures io { io.new ≡ io.old }
{
    quietly();
    {
        let twin = shape.clone();
        while twin.is_round() {
            let inner = other.clone();
            quietly_with(&inner);
            if inner.is_round() {
                return true;
            }
        }
    }
    quietly();
    false
}

// Locks

pub fn before_locking(mutex: &Mutex<bool, Leveled>, shape: &dyn Shape) {
    let twin = shape.clone();
    let is_round = twin.is_round();
    let mut guard = mutex.lock();
    *guard = is_round;
    guard.unlock();
}

pub fn between_locks(mutex: &Mutex<bool, Leveled>, shape: &dyn Shape, is_asked: bool) {
    mutex.lock().unlock();
    if is_asked {
        shape.clone().is_round();
    }
    mutex.lock().unlock();
}

pub fn while_free(shape: &dyn Shape)
    spec {
        λ run. partial_triple (λ _ _ _. any_effects) (λ account _ _. account.owes ≡ []) run
          λ account _ _ _ account_after. account ≡ account_after
    }
{
    shape.clone().is_round();
}

// Starred clauses

#[total]
fn make()
    ensures* { specs.ticket }
{}

#[total]
fn spend()
    requires* { specs.ticket }
{}

pub fn spend_inside(shape: &dyn Shape) {
    make();
    let twin = shape.clone();
    spend();
    twin.is_round();
}

pub fn pass_through(shape: &dyn Shape)
    requires* { specs.ticket }
    ensures* { specs.ticket }
{
    shape.clone().is_round();
}
