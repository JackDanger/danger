// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The harness is another crate, so each test is public, and has a second name in its crate's root.
//! That name also says which harness calls it.

use crate::attributes::has_io_clause;
use crate::names::{Binding, Names, Namespace, Target};
use crate::{Error, Interface};
use base::{ItemId, Name};
use expansion::TestBelow;
use syntax::Item;
use types::Visibility;

pub(super) fn export(names: &mut Names, test: ItemId, item: Item<'_>) -> Result<(), Error> {
    // Nothing can call a crate's `main`.
    if test == names.root().child("main") {
        return Err(Error::MisplacedAttribute);
    }

    let binding = Binding {
        parent: names.root(),
        name: exported_name(test, has_io_clause(item)),
        namespace: Namespace::Values,
        target: Target::Item(test),
        visibility: Visibility::Public,
    };

    if names.bind(binding) {
        Ok(())
    } else {
        Err(Error::DuplicateName)
    }
}

const PREFIX: &str = "__test_";

fn exported_name(test: ItemId, has_io: bool) -> Name {
    let kind = if has_io { "io_" } else { "" };
    Name::from_string(format!("{PREFIX}{kind}{}", test.to_bits()))
}

/// It is in the root, whichever file has the test.
pub(crate) fn is_second_name(root: ItemId, binding: &Binding) -> bool {
    let id = binding.target.id();
    binding.parent == root
        && binding.name.as_str().starts_with(PREFIX)
        && (binding.name == exported_name(id, true) || binding.name == exported_name(id, false))
}

impl Interface {
    /// There are none unless its crate was built with its tests.
    pub fn add_tests(&self, tests: &mut Vec<TestBelow>) {
        let root = ItemId::root(self.krate());
        for binding in self.bindings() {
            if binding.parent != root || !binding.name.as_str().starts_with(PREFIX) {
                continue;
            }
            let id = binding.target.id();
            let has_io = binding.name == exported_name(id, true);
            if has_io || binding.name == exported_name(id, false) {
                tests.push(TestBelow {
                    id,
                    krate: Name::new(self.krate()),
                    name: binding.name.clone(),
                    has_io,
                });
            }
        }
    }
}
