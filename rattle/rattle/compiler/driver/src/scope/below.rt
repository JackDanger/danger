// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What differs between two versions of the dependencies' codegen interfaces.

use crate::imports::Imported;
use base::ItemId;
use mir_library::Label;
use resolve::Definitions;

impl Imported {
    /// The ids whose items or names may differ. It is `None` if that takes reading a file.
    pub fn differences(&self, other: &Imported) -> Option<Vec<ItemId>> {
        if self.interfaces().len() != other.interfaces().len() {
            return None;
        }
        let mut ids = Vec::new();
        for (old, new) in self.interfaces().iter().zip(other.interfaces().iter()) {
            if !old.is_shared_with(new) {
                old.add_differences(new, &mut ids)?;
            }
        }
        Some(ids)
    }

    /// Like [`Self::has_distinct_ids`], if all but these ids are known to be.
    pub fn are_distinct(&self, definitions: &Definitions, ids: &[ItemId]) -> bool {
        ids.iter().all(|&id| {
            let mut first = definitions.path_of(id).map(Label::InFile);
            for interface in self.interfaces() {
                for name in interface.names_of(id) {
                    if let (Some(name), Some(first)) = (&name, &first)
                        && name.as_bytes() != first.as_bytes()
                    {
                        return false;
                    }
                    first = first.or(name);
                }
            }
            true
        })
    }
}
