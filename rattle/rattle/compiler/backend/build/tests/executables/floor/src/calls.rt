// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Counts the calls in MIR.

use mir::{Body, FunctionRef, Statement};

#[derive(Clone, Copy)]
pub struct Calls {
    pub all: u64,
    /// Of shared generic code.
    pub shared: u64,
}

impl Calls {
    pub fn add(&mut self, body: Body<'_>) {
        for statement in body {
            match statement {
                Statement::Call(_, callee, _) => {
                    self.all += 1;
                    self.shared += is_shared(&callee) as u64;
                }
                Statement::Block(inner)
                | Statement::Loop(inner)
                | Statement::WithStorage(_, _, inner)
                | Statement::WithWitness(_, _, _, _, inner) => self.add(inner),
                Statement::Cond(_, on_true, on_false) => {
                    self.add(on_true);
                    self.add(on_false);
                }
                Statement::Switch(_, arms, otherwise) => {
                    for arm in arms {
                        self.add(arm.body.clone());
                    }
                    self.add(otherwise);
                }
                _ => {}
            }
        }
    }
}

fn is_shared(callee: &FunctionRef<'_>) -> bool {
    match callee {
        FunctionRef::Function(_, arguments) => arguments.len() > 0,
        FunctionRef::Method(..) => true,
        _ => false,
    }
}
