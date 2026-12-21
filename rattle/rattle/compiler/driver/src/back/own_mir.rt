// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds an item in the crate's own MIR, outside any query.

use crate::back::MadeUp;
use crate::checked::Checked;
use crate::passes::{IllFormed, checked_header};
use crate::{Key, Session};
use base::ItemId;
use codegen::Named;
use mir::{PackedDeclaration, PackedFunction};
use std::sync::Arc;
use types::Tested;

#[derive(Drop)]
pub struct OwnMir<'a> {
    pub(crate) session: &'a Session,
    made_up: Arc<MadeUp>,
}

impl<'a> OwnMir<'a> {
    pub fn new(session: &'a Session, made_up: Arc<MadeUp>) -> Self {
        OwnMir { session, made_up }
    }

    /// The batch of one of the crate's items, if it has been checked. A codegen interface checks no
    /// ordinary body.
    pub fn batch_with(&self, id: ItemId) -> Option<&Checked> {
        let session = self.session;
        let batch = session.passes.batch_with(id)?;
        Some(session.find(Key::Mir(batch))?.mir())
    }

    /// The batch that has a made-up part.
    pub fn generator_of(&self, id: ItemId) -> Option<&Checked> {
        Some(self.made_up.get(&id)?)
    }

    /// The same as `checked_header`, but it doesn't repeat what the item's batch has done.
    pub(crate) fn declared_header(
        &self,
        tested: &mut Tested<'_>,
        id: ItemId,
        scratch: &mut lower::Scratch,
    ) -> Result<Option<PackedFunction>, IllFormed> {
        if let Some(batch) = self.batch_with(id)
            && let Some(header) = batch.declared_header(id)
        {
            return Ok(Some(header.clone()));
        }
        checked_header(tested, id, scratch)
    }

    pub fn declaration(&self, id: ItemId) -> Option<&Named<PackedDeclaration>> {
        match self.generator_of(id) {
            Some(batch) => batch.declaration(id),
            None => self.batch_with(id)?.declaration(id),
        }
    }

    /// The crate's own, or else a dependency's.
    pub fn any_declaration(&self, id: ItemId) -> Option<&Named<PackedDeclaration>> {
        match self.declaration(id) {
            Some(own) => Some(own),
            None => self.session.imported.declaration(id),
        }
    }
}
