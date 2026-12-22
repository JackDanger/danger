// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The state of a compound statement while its bodies are lowered.

use super::dispatch::Choice;
use crate::loans::Loan;
use crate::shared::wrapper::Chain;
use ids::Label;
use mir::{Arm, Body, List, Operand};

/// What a statement still has to do when its current body ends.
#[derive(Drop)]
pub(super) enum Scope<'a> {
    Storage {
        outer: Option<Chain>,
        in_shadow: bool,
    },
    Block { done: Label, after: Vec<Loan> },
    Loop { start: Label, after: Vec<Loan> },
    OnTrue {
        otherwise: Label,
        before: Vec<Loan>,
        after: Vec<Loan>,
        on_false: Body<'a>,
    },
    OnFalse { done: Label, after: Vec<Loan> },
    Arm {
        switch: Switch,
        before: Vec<Loan>,
        arms: List<'a, Arm<'a>>,
        otherwise: Body<'a>,
    },
    LastArm {
        switch: Switch,
        before: Vec<Loan>,
        label: Label,
    },
}

/// Its arms are written first, and then the code at `start` that picks one.
#[derive(Drop)]
pub(super) struct Switch {
    pub(super) value: Operand,
    pub(super) start: Label,
    pub(super) done: Label,
    pub(super) after: Vec<Loan>,
    pub(super) cases: Vec<Choice>,
    /// How many numbers the value seems to be among, or 0.
    pub(super) count: u32,

    ghost apart: { ¬ (start.id ≡ done.id) },
}

/// The body to enter, unless the statement is finished.
pub(super) type Next<'a> = Option<(Scope<'a>, Body<'a>)>;
