// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The first poll empties the field of each parameter that no `await` keeps. Residents of the same
//! type can then use it, as when a future that was passed in is awaited.

use crate::frame::Member;
use body::Variable;
use std::collections::HashMap;
use std::mem::replace;
use types::Ty;

#[derive(Drop)]
pub(crate) struct ParameterFields {
    /// By type.
    vacant: HashMap<Ty, Vec<Variable>>,
    /// Each has a parameter, and then the residents that use its field.
    reused: Vec<Vec<Variable>>,
}

impl ParameterFields {
    pub fn new() -> Self {
        ParameterFields {
            vacant: HashMap::new(),
            reused: Vec::new(),
        }
    }

    pub fn add_vacant(&mut self, parameter: Member) {
        if let Some(others) = self.vacant.get_mut(&parameter.ty) {
            others.push(parameter.variable);
        } else {
            self.vacant.insert(parameter.ty, vec![parameter.variable]);
        }
    }

    /// Gives those of a slot's members that find no field. A field serves only one slot.
    pub fn take_in(&mut self, slot: &[Member]) -> Vec<Member> {
        let (mut fields, mut others) = (HashMap::new(), Vec::new());
        for &member in slot {
            if self.place(member, &mut fields).is_none() {
                others.push(member);
            }
        }
        others
    }

    pub fn finish(mut self) -> Vec<Vec<Variable>> {
        replace(&mut self.reused, Vec::new())
    }

    /// `fields` has those that its slot uses so far, by type.
    fn place(&mut self, member: Member, fields: &mut HashMap<Ty, usize>) -> Option<()> {
        if let Some(&field) = fields.get(&member.ty) {
            self.reused.get_mut(field)?.push(member.variable);
        } else {
            let parameter = self.vacant.get_mut(&member.ty)?.pop()?;
            fields.insert(member.ty, self.reused.len());
            self.reused.push(vec![parameter, member.variable]);
        }
        Some(())
    }
}
