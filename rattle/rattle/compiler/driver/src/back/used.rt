// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for what code may read of other crates.

use crate::Session;
use crate::back::foreign::ForeignHeaders;
use crate::back::mentions::{add_of_declaration, add_terms};
use crate::outputs::{Errors, ill_formed};
use crate::passes::IllFormed;
use base::ItemId;
use std::collections::HashSet;
use types::Tested;

/// What compiling a crate may read of other crates.
#[derive(Drop)]
pub struct Used {
    pub(crate) declarations: Vec<ItemId>,
    pub(crate) generic_functions: Vec<ItemId>,
    /// All that the search met.
    pub(crate) reached: HashSet<ItemId>,
}

impl Used {
    /// It starts from the batches' outside mentions, and stops at what an earlier search has met.
    pub fn of(
        session: &Session,
        foreign: &ForeignHeaders,
        mut pending: Vec<ItemId>,
        earlier: &HashSet<ItemId>,
    ) -> Result<Self, Errors> {
        let mut used = Used {
            declarations: Vec::new(),
            generic_functions: Vec::new(),
            reached: HashSet::new(),
        };
        let tested = &mut session.passes.marks.new_tested(session.items());
        while let Some(id) = pending.pop() {
            if !earlier.contains(&id)
                && used.reached.insert(id)
                && used
                    .add(session, foreign, tested, id, &mut pending)
                    .is_err()
            {
                return Err(ill_formed(session));
            }
        }
        Ok(used)
    }

    fn add(
        &mut self,
        session: &Session,
        foreign: &ForeignHeaders,
        tested: &mut Tested<'_>,
        id: ItemId,
        pending: &mut Vec<ItemId>,
    ) -> Result<(), IllFormed> {
        let imported = &session.imported;
        if let Some(declaration) = imported.declaration(id) {
            self.declarations.push(id);
            add_of_declaration(&declaration.item().get(), pending);
        } else if let Some(header) = foreign.get(&session.passes, tested, imported, id)? {
            self.generic_functions.push(id);
            add_terms(header.item().get().generics.terms.clone(), pending);
        }
        Ok(())
    }
}
