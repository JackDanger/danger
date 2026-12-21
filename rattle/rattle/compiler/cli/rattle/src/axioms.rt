// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The axioms of a program: one contract for each import of foreign code, and those of the logic that its
//! build accepts.

use cli::render::printable;
use prover::Import;

const HEADING: &str =
    "this verdict is conditional: the program's MIR keeps `main`'s contract if these axioms hold";

const TRUSTED: &str =
    "Each also says that what it gives is valid at its type, and that it doesn't exit unless it is unconfined.\nNo theorem covers the executable. It also trusts the backend, the link, libc and all other code in the image.\n";

const LOGIC_HEADING: &str = "this verdict is conditional: its proofs may use these axioms";

/// One of the paths has to allow each import.
#[never_panics]
pub fn check(paths: &[&str], imports: &[Import]) -> Result<(), String> {
    let mut errors = String::new();
    for import in imports {
        let name = name_of(import);
        if !paths.iter().any(|path| allows(path, name)) {
            errors.push_str(&format!(
                "error: the program takes the contract of `{name}` as an axiom, and no `--axiom` allows that\n"
            ));
        }
    }

    if errors.is_empty() {
        return Ok(());
    }
    Err(String::from(errors.trim_end()))
}

#[never_panics]
fn name_of(import: &Import) -> &str {
    import.function().name().as_str()
}

/// A function and a module can share a name, so a module's path ends in `::*`.
#[never_panics]
fn allows(path: &str, name: &str) -> bool {
    let parent = match path.strip_suffix("::*") {
        Some(module) => module,
        None if path.contains("::") => return name == path,
        None => path,
    };
    matches!(name.strip_prefix(parent), Some(rest) if rest.starts_with("::"))
}

#[never_panics]
pub fn list(imports: &[Import], of_logic: &[String]) -> String {
    let mut text = format!("{HEADING}\n\n");
    for import in imports {
        describe(import, &mut text);
    }
    text.push_str(TRUSTED);
    if !of_logic.is_empty() {
        text.push('\n');
        text.push_str(&list_of_logic(of_logic));
    }
    text
}

#[never_panics]
pub fn list_of_logic(descriptions: &[String]) -> String {
    let mut text = format!("{LOGIC_HEADING}\n");
    for description in descriptions {
        text.push('\n');
        text.push_str(description.as_str());
    }
    text
}

#[never_panics]
fn describe(import: &Import, text: &mut String) {
    let (name, symbol) = (name_of(import), printable(import.symbol().as_str()));
    text.push_str(&format!("axiom {name}, of the symbol `{symbol}`\n"));
    for line in import.text().lines() {
        text.push_str(&format!("    {}\n", printable(line)));
    }
    text.push('\n');
}
