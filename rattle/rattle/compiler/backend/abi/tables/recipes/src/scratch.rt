// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Buffers that are reused from one recipe to the next. Each is emptied where its use begins.

use crate::data::{Data, Operand};
use crate::graph::{Graph, Value};
use crate::plan::{Plan, Work};
use crate::sections::Sections;

#[derive(Drop)]
pub struct Scratch {
    pub(crate) graph: Graph,
    pub(crate) sections: Sections,
    pub(crate) planning: Planning,
}

/// For one list of steps.
#[derive(Drop)]
pub(crate) struct Planning {
    pub(crate) plan: Plan,
    pub(crate) work: Work,
    pub(crate) values: Vec<Value>,
    pub(crate) roots: Vec<Value>,
    pub(crate) slots: Vec<Operand>,
    pub(crate) operands: Vec<Operand>,
    pub(crate) data: Data,
}

impl Scratch {
    pub fn new() -> Scratch {
        Scratch {
            graph: Graph::new(),
            sections: Sections::new(),
            planning: Planning {
                plan: Plan::new(),
                work: Work::new(),
                values: Vec::new(),
                roots: Vec::new(),
                slots: Vec::new(),
                operands: Vec::new(),
                data: Data::new(),
            },
        }
    }
}
