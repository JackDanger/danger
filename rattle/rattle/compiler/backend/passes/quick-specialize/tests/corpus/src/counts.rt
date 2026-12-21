// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Counts the statements of MIR.

use base::ItemId;
use mir::{Body, FunctionRef, Rvalue, Statement};

#[derive(Clone, Copy, Debug)]
pub struct Counts {
    pub calls: u64,
    /// Of shared generic code.
    pub shared_calls: u64,
    /// Those among them that name a generic function. The others go through a witness or a `dyn`.
    pub generic_calls: u64,
    pub branches: u64,
    pub loads: u64,
}

impl Counts {
    pub const NONE: Counts = Counts {
        calls: 0,
        shared_calls: 0,
        generic_calls: 0,
        branches: 0,
        loads: 0,
    };

    /// Also lists the functions that are called by name.
    pub fn add(&mut self, body: Body<'_>, callees: &mut Vec<ItemId>) {
        for statement in body {
            match statement {
                Statement::Call(_, callee, _) => self.add_call(&callee, callees),
                Statement::Assign(_, Rvalue::Load(..) | Rvalue::VariantAt(..)) => self.loads += 1,
                Statement::Block(inner)
                | Statement::Loop(inner)
                | Statement::WithStorage(_, _, inner)
                | Statement::WithWitness(_, _, _, _, inner) => self.add(inner, callees),
                Statement::Cond(_, on_true, on_false) => {
                    self.branches += 1;
                    self.add(on_true, callees);
                    self.add(on_false, callees);
                }
                Statement::Switch(_, arms, otherwise) => {
                    self.branches += 1;
                    for arm in arms {
                        self.add(arm.body.clone(), callees);
                    }
                    self.add(otherwise, callees);
                }
                _ => {}
            }
        }
    }

    fn add_call(&mut self, callee: &FunctionRef<'_>, callees: &mut Vec<ItemId>) {
        self.calls += 1;
        match callee {
            FunctionRef::Function(id, arguments) => {
                self.shared_calls += (arguments.len() > 0) as u64;
                self.generic_calls += (arguments.len() > 0) as u64;
                callees.push(*id);
            }
            FunctionRef::Method(..) => self.shared_calls += 1,
            _ => {}
        }
    }
}
