// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order of a generated constructor's fields is checked by its name, so no file that a snippet can
//! reach may pass it on under another.

use std::collections::BTreeSet;
use std::ops::Range;

use antt_elab::layout::layout;
use antt_elab::parse::parse;
use antt_elab::token::lex;
use antt_terms::StackBudget;

use crate::library::Library;
use crate::module::Definition;
use crate::outline::unescaped;
use crate::project::JOINER;
use crate::report::Error;

/// An error for each `pub use` that renames an item with the name of such a constructor.
pub(crate) fn renamed_constructors(libraries: &[Library], stack: StackBudget) -> Vec<Error> {
    let modules = || libraries.iter().flat_map(|it| it.generated().into_values());
    let definitions = modules().flat_map(|it| &it.definitions);
    let ordered = definitions.flat_map(Definition::constructors_of_several_fields);
    let ordered = BTreeSet::from_iter(ordered);
    if ordered.is_empty() {
        return Vec::new();
    }

    let used = modules().flat_map(|it| &it.used);
    let used = BTreeSet::from_iter(used.map(|it| it.names().join(JOINER) + JOINER));
    let in_reach = libraries.iter().filter(|library| {
        // A module that was split off is a library below its root.
        let name = format!("{}{JOINER}", library.name);
        used.iter().any(|it| name.starts_with(it))
    });

    let mut errors = Vec::new();
    for (_, file) in in_reach.flat_map(Library::files) {
        let renames = renames_in(&file.text, stack).unwrap_or_default();
        for (item, range) in renames {
            if ordered.contains(&item) {
                let message = "a constructor can be passed on only under its declared name";
                errors.push(Error::in_file(file.location_id, range, message));
            }
        }
    }
    errors
}

/// Each item that the file passes on under another name, with the place of that name. A file that
/// doesn't parse has none, and checking it says why.
fn renames_in(text: &str, stack: StackBudget) -> Option<Vec<(String, Range<u32>)>> {
    let tokens = layout(text, lex(text).ok()?).ok()?;
    let file = parse(text, &tokens, stack).ok()?;

    let mut found = Vec::new();
    for leaf in file.uses().into_iter().chain(file.uses_in_the_body()) {
        // With no braces it names a module.
        let passes_on_an_item = leaf.public && !leaf.groups.is_empty();
        let Some(alias) = leaf.alias.filter(|_| passes_on_an_item) else {
            continue;
        };
        let whole = unescaped(&leaf.whole(text, &tokens));
        let item = whole.rsplit('.').next().unwrap_or_default();
        if item != unescaped(tokens.text(text, alias)) {
            let span = tokens.toks.get(alias.0 as usize)?.span;
            found.push((item.to_string(), span.start..span.end));
        }
    }
    Some(found)
}
