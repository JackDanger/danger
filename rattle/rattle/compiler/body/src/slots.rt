// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding a variable in a coroutine's frame without a search.

ghost { from Rattle.body.specs.Internal.Slots use Adds, Finds, slot_in };

use crate::Variable;
use types::Ty;

/// Each field is a slot, and the shared slots follow them.
#[derive(Drop)]
pub struct Slots {
    /// By variable, the first slot that has it.
    first: Vec<Option<usize>>,
}

impl Slots {
    pub fn new(fields: &[Variable], shared: &[(Ty, Vec<Variable>)]) -> Self
        ensures { Finds result fields.now shared.now }
    {
        let mut slots = Slots { first: Vec::new() };
        for index in 0..fields.len() {
            slots.add(fields[index], index);
        }
        for slot in 0..shared.len() {
            slots.add_all(&shared[slot].1, fields.len() + slot);
        }
        slots
    }

    pub fn of(&self, variable: Variable) -> Option<usize>
        ensures { result ≡ slot_in self.now variable }
    {
        let index = variable.0 as usize;
        if index < self.first.len() {
            self.first[index]
        } else {
            None
        }
    }

    /// Gives the variable this slot, unless it has one.
    pub(crate) fn add(&mut self, variable: Variable, slot: usize)
        ensures { Adds self.old self.new [ variable ] slot }
    {
        let index = variable.0 as usize;
        while self.first.len() <= index {
            self.first.push(None);
        }
        if self.first[index].is_none() {
            self.first[index] = Some(slot);
        }
    }

    fn add_all(&mut self, variables: &[Variable], slot: usize)
        ensures { Adds self.old self.new variables.now slot }
    {
        for &variable in variables {
            self.add(variable, slot);
        }
    }
}
