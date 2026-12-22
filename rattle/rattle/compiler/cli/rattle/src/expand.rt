// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shows what a crate's macros write outside its bodies.

use cli::arguments::Arguments;
use cli::steps::{check_layouts, open_lazily};
use cli::{disk, render};
use pool::Pool;

#[never_panics]
#[unconfined]
pub fn run(arguments: &Arguments<'_>, pool: &Pool) -> Result<(), String> {
    let mut session = open_lazily(arguments, arguments.tests, pool)?;
    let outcome = session.check_declarations(pool);
    check_layouts(arguments, &session)?;
    outcome.map_err(|errors| render::errors(&session, &errors))?;

    let mut text = String::new();
    for expansion in session.expansions() {
        for module in session.modules() {
            if module.id() == expansion.parent {
                let line = module.source().line(0, expansion.span);
                text.push_str(&format!("// {}:{line}\n", module.path()));
            }
        }
        text.push_str(&expansion.origins.print(expansion.file.file().input()));
        text.push_str("\n\n");
    }
    disk::write(arguments.output, text.as_bytes())
}
