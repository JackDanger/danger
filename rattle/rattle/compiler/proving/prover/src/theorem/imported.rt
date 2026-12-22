// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The modules of `proofs/` that the invariants import.
//!
//! Each one, with the files below it, becomes a library that keeps its path and comes before the invariants.
//! So it can't cite a goal, and what is stated never depends on an answer.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::Error;
use crate::generated::answers::module_of;
use antt::{File, Location, Project};
use base::{ItemPath, Name};
use goals::Library;

/// Each comes after those that it imports, and none is below another.
#[derive(Drop)]
pub(super) struct Imported {
    modules: Vec<ItemPath>,
}

#[derive(Drop)]
struct Import {
    module: ItemPath,
    /// Of the file that names it.
    location: Location,
}

/// A module, with what its file and those below it import.
#[derive(Drop)]
struct Reached {
    import: Import,
    imports: Vec<ItemPath>,
}

impl Imported {
    pub(super) fn by(krate: &str, invariants: &[File], proofs: &[File]) -> Result<Self, Vec<Error>>
        panics_only_if { AnttMayPanic }
    {
        let mut pending = Vec::new();
        for file in invariants {
            let later = [Library::Goals, Library::Needs];
            pending.append(&mut imports_of(krate, file, &later, proofs)?);
        }

        let mut reached: Vec<Reached> = Vec::new();
        while let Some(import) = pending.pop() {
            if !is_reached(&import.module, &reached) {
                reached.retain(|it| !is_within(&it.import.module, &import.module));
                reached.push(follow(krate, import, proofs, &mut pending)?);
            }
        }
        let modules = in_order(reached)?;
        Ok(Imported { modules })
    }

    /// Takes their files out of `proofs`.
    #[never_panics]
    pub(super) fn move_to(&self, project: &mut Project, krate: &str, proofs: &mut Vec<File>) {
        for module in &self.modules {
            let mut files = Vec::new();
            for file in std::mem::replace(proofs, Vec::new()) {
                let own = module_of(krate, file.path());
                if is_within(&own, module) {
                    files.push(file.at(&path_below(&own, module)));
                } else {
                    proofs.push(file);
                }
            }
            project.add_files(module.clone(), files);
        }
    }
}

fn follow(
    krate: &str,
    import: Import,
    proofs: &[File],
    pending: &mut Vec<Import>,
) -> Result<Reached, Vec<Error>>
    panics_only_if { AnttMayPanic }
{
    let later = [Library::Invariants, Library::Goals, Library::Needs];
    let mut imports = Vec::new();
    for file in proofs {
        if is_within(&module_of(krate, file.path()), &import.module) {
            for it in imports_of(krate, file, &later, proofs)? {
                if !is_within(&it.module, &import.module) {
                    imports.push(it.module.clone());
                    pending.push(it);
                }
            }
        }
    }
    Ok(Reached { import, imports })
}

/// The modules of `proofs` that a file names. It may name none of the `later` libraries.
fn imports_of(
    krate: &str,
    file: &File,
    later: &[Library],
    proofs: &[File],
) -> Result<Vec<Import>, Vec<Error>>
    panics_only_if { AnttMayPanic }
{
    let (root, location, mut imports) = (Library::Proofs.path(krate), file.location(), Vec::new());
    for written in &file.named_paths() {
        let path = parse(written);
        for library in later {
            if is_within(&path, &library.path(krate)) {
                let text = format!(
                    "this file can't use `{written}`, since the invariants need it or a module above it; put what they need in a module that cites no goal or invariant"
                );
                return Err(vec![Error::NoRule(location, text)]);
            }
        }

        if is_within(&path, &root) {
            let module = innermost_module(krate, &path, proofs);
            if module == root {
                let text = format!(
                    "the invariants need this file, so it can use only the modules below proofs/Lib.antt, and `{written}` is in none of them"
                );
                return Err(vec![Error::NoRule(location, text)]);
            }
            imports.push(Import { module, location });
        }
    }
    Ok(imports)
}

#[never_panics]
fn in_order(mut left: Vec<Reached>) -> Result<Vec<ItemPath>, Vec<Error>> {
    let mut modules = Vec::new();
    while let Some(first) = left.first() {
        let Some(ready) = first_ready(&left) else {
            let text = String::from(
                "this file's imports lead to modules that import each other; the invariants take each module together with the files below it",
            );
            return Err(vec![Error::NoRule(first.import.location, text)]);
        };
        left.retain(|it| it.import.module != ready);
        modules.push(ready);
    }
    Ok(modules)
}

/// One that imports none of the others.
#[never_panics]
fn first_ready(left: &[Reached]) -> Option<ItemPath> {
    for it in left {
        if !it.imports.iter().any(|module| is_reached(module, left)) {
            return Some(it.import.module.clone());
        }
    }
    None
}

#[never_panics]
fn is_reached(module: &ItemPath, reached: &[Reached]) -> bool {
    reached
        .iter()
        .any(|it| is_within(module, &it.import.module))
}

#[never_panics]
fn innermost_module(krate: &str, path: &ItemPath, proofs: &[File]) -> ItemPath {
    let mut found = Library::Proofs.path(krate);
    for file in proofs {
        let module = module_of(krate, file.path());
        if is_within(path, &module) && is_within(&module, &found) {
            found = module;
        }
    }
    found
}

#[never_panics]
fn is_within(path: &ItemPath, module: &ItemPath) -> bool {
    path.names().starts_with(module.names())
}

#[never_panics]
fn parse(dotted: &str) -> ItemPath {
    let mut names = Vec::new();
    for name in dotted.split('.') {
        names.push(Name::new(name));
    }
    ItemPath::new(names)
}

/// A module's file, in the library of one above it.
#[never_panics]
fn path_below(module: &ItemPath, library: &ItemPath) -> String {
    let mut path = String::new();
    for name in module.names().iter().skip(library.names().len()) {
        path.push_str(name.as_str());
        path.push_str("/");
    }
    path.push_str("Lib.antt");
    path
}
