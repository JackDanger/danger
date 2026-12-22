// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds two items that would get one name in antt, as a recursive `f`'s size and the function `f::size` do.

use crate::Error;
use antt::{Location, Module};
use std::collections::BTreeMap;

/// antt would refuse these too, but it points at only one of the two. After an error, the module is cut short.
#[never_panics]
pub fn check_names(generated: &mut Module) -> Result<(), Vec<Error>> {
    let mut taken = BTreeMap::<String, Location>::new();
    for definition in generated.take_definitions() {
        let (name, location) = (definition.name.clone(), definition.location);
        if let Some(second) = location
            && let Some(first) = taken.insert(String::from(name.as_str()), second)
            && first != second
        {
            return Err(vec![
                Error::SameName(first, name.clone()),
                Error::SameName(second, name),
            ]);
        }
        generated.add(definition);
    }
    Ok(())
}
