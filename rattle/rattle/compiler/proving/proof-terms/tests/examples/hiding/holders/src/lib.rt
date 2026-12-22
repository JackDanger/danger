// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Specs and clauses can name a type that holds one with a model.

use core::marker::Model;

#[derive(Clone, Copy)]
pub struct Weight {
    grams: u8,
}

impl Model for Weight {
    ghost Value = { specs.Mass };
    ghost Weight = { λ grams. specs.mass grams };
}

#[derive(Drop)]
pub struct Wrapped<T> {
    inner: T,
}

impl<T> Model for Wrapped<T> {
    ghost Value = { T };
    ghost Wrapped = { λ inner. inner };
}

#[derive(Clone, Copy)]
pub enum Task {
    Carry(Weight),
    Rest,
}

#[derive(Drop)]
pub struct Labeled<T> {
    pub label: Wrapped<T>,
    pub task: Task,
}

#[derive(Drop)]
pub enum Plan {
    Done,
    Then(Task, Box<Plan>),
}

pub fn rest() -> Task
    ensures { result ≡ types.Rest }
{
    Task::Rest
}

pub fn carry(grams: u8) -> Task
    ensures { specs.effort result ≡ grams }
{
    Task::Carry(Weight { grams })
}

pub fn label<T>(inner: T, task: Task) -> Labeled<T>
    ensures { specs.label_of result ≡ inner }
{
    let label = Wrapped { inner };
    Labeled { label, task }
}

/// Its signature has no type that a level could be inferred from.
pub fn no_effort() -> u8
    ensures { result ≡ specs.effort types.Rest }
{
    0
}

pub fn nothing() -> Plan
    ensures { specs.total result ≡ 0 }
{
    Plan::Done
}

/// Its name is that of a model's own member.
#[derive(Clone, Copy)]
pub struct Value {
    number: u8,
}

impl Model for Value {
    ghost Value = { ℕ };
    ghost make_Value = { λ number. number };
}

pub fn seven() -> Value
    ensures { result ≡ 7 }
{
    Value { number: 7 }
}
