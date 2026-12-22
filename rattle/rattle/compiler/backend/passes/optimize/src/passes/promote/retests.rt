// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the switches that test a variable's variant again, as its drop does after a `?`. An arm that
//! lends the variable may then be one that never runs. The check finds out, and each wrong guess
//! costs it another walk.

use mir::{Arm, Body, List, Local, Operand, Preorder, Rvalue, Statement};
use std::collections::HashMap;

/// How many switches may be taken for such a test only because the variant was read before.
const MOST_GUESSES: u32 = 32;

#[derive(Drop)]
pub struct Retests {
    /// The variables that have been tested, and whether one arm alone went on from a test.
    tested: HashMap<Local, bool>,
    guesses: u32,
    /// The statement before this one read a variant: its local, and the pointer.
    read: Option<(Local, Local)>,
    pointer: Local,
    /// How many statements are left of the switch on that pointer's variable.
    left: u32,
}

impl Retests {
    pub fn new() -> Self {
        Retests {
            tested: HashMap::new(),
            read: None,
            guesses: 0,
            pointer: 0,
            left: 0,
        }
    }

    /// It sees each statement, before those inside it.
    pub fn note(&mut self, statement: &Statement<'_>) {
        self.left = self.left.saturating_sub(1);
        let read = self.read.take();
        match (statement, read) {
            (Statement::Assign(tag, Rvalue::VariantAt(place)), _) => {
                if let Operand::Copy(pointer) = place.pointer {
                    self.read = Some((*tag, pointer));
                }
            }
            (Statement::Switch(Operand::Copy(test), arms, last), Some((tag, pointer)))
                if *test == tag => {
                self.test_again(pointer, statement);
                let was_settled = matches!(self.tested.get(&pointer), Some(true));
                let is_settled = was_settled || has_one_way_on(arms.clone(), last.clone());
                self.tested.insert(pointer, is_settled);
            }
            _ => {}
        }
    }

    fn test_again(&mut self, pointer: Local, switch: &Statement<'_>) {
        let Some(is_settled) = self.tested.get(&pointer).copied() else {
            return;
        };
        if self.left == 0 && (is_settled || self.guesses < MOST_GUESSES) {
            self.guesses = self.guesses.saturating_add(!is_settled as u32);
            self.pointer = pointer;
            self.left = size_inside(switch).saturating_add(1);
        }
    }

    pub fn covers(&self, pointer: Operand) -> bool {
        self.left > 0 && matches!(pointer, Operand::Copy(it) if it == self.pointer)
    }
}

fn has_one_way_on<'b>(mut arms: List<'b, Arm<'b>>, last: Body<'b>) -> bool {
    let mut ways = goes_on(last) as u32;
    while let Some(arm) = arms.next() {
        ways = ways.saturating_add(goes_on(arm.body) as u32);
    }
    ways == 1
}

/// An exit from the nearest block is how an arm of a `match` goes on.
fn goes_on(mut body: Body<'_>) -> bool {
    while let Some(statement) = body.next() {
        match statement {
            Statement::Exit(depth) => return depth == 0,
            Statement::Return(_) | Statement::Abort(_) | Statement::Unreachable => return false,
            _ => {}
        }
    }
    true
}

fn size_inside(statement: &Statement<'_>) -> u32 {
    let mut size = 0u32;
    let mut walk = Preorder::new(Body::empty(), ());
    walk.enter(statement, ());
    while let Some(inner) = &walk.next_untagged() {
        size = size.saturating_add(1);
        walk.enter(inner, ());
    }
    size
}
