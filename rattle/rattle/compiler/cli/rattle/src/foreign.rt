// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Foreign functions, for the steps that can't call them.

use base::Name;
use cli::messages;
use codegen::{BuildError, Unit};
use std::collections::HashSet;

/// Refuses an item that has a foreign function's id, since a call of that function would run it.
#[never_panics]
pub fn check_ids(unit: &Unit, foreign: &[Name]) -> Result<(), String> {
    if foreign.is_empty() {
        return Ok(());
    }

    let mut ids = HashSet::new();
    'functions: for function in unit.functions() {
        ids.insert(function.id());
    }
    'declarations: for declaration in unit.declarations() {
        ids.insert(declaration.id());
    }

    'names: for name in foreign {
        let id = object::foreign_id(name.as_str());
        if ids.contains(&id) {
            return Err(format!(
                "error: {}",
                messages::build_error(&BuildError::SameId(id), "main")
            ));
        }
    }
    Ok(())
}
