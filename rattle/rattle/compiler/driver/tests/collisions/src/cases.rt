// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds one renaming of a program, and says how that compares with the original.

use crate::build::{Built, add_paths, open};
use crate::paths::{add_missing, colliding, id_of, pieces, rename, with_prefixes};
use crate::program::Program;
use driver::Session;
use engine::Mode;
use mir_library::Bodies;
use object::Rope;
use pool::Pool;
use std::collections::HashSet;

/// The names that a program can't change, apart from those in the library's paths.
const RESERVED: &str = "const crate extern main use";

#[derive(Drop)]
pub struct Cases {
    library: Built,
    exports: Vec<Bodies>,
    original: Program,
    /// What the original compiles to, and why it doesn't compile or link.
    compiled: Result<Vec<u8>, String>,
    errors: Option<String>,
    contents: Vec<u8>,
    /// These are edited to each renaming and back.
    sessions: Vec<Session>,
    paths: Vec<String>,
    /// The names that the program chose, and so can change.
    free: HashSet<String>,
}

impl Cases {
    pub fn new(library_folder: &str, original: Program, pool: &Pool) -> Cases {
        let (mut fixed, mut exports) = (vec![String::from(RESERVED)], Vec::new());
        let library = Built::library(library_folder, &mut fixed, &mut exports, pool);

        let original = without_collision(&library, original, pool);
        let mut sessions = open(&original, Mode::Incremental);
        let built = library.program(&original, &mut sessions, pool);
        let (compiled, errors) = (
            bytes_of(&built),
            link(&library, &original, &built, pool).err(),
        );
        let contents = match &built {
            Ok(own) => own.contents(),
            Err(_) => Vec::new(),
        };

        let mut paths = original.listed_paths();
        for session in sessions.iter_mut() {
            add_paths(session, &mut paths, pool);
        }
        if errors.is_none()
            && let Ok(mut own) = built
        {
            let outcome = own.specialize(&original, &mut sessions, &mut exports, pool);
            outcome.expect("the original has a dev build");
            add_missing(own.data_ids(), &mut paths);
        }
        let free = free_names(&original, &paths, &fixed);
        Cases {
            library,
            exports,
            original,
            compiled,
            errors,
            contents,
            sessions,
            paths: with_prefixes(&paths),
            free,
        }
    }

    /// All that the library and the original compile to.
    pub fn outputs(&self) -> Vec<Vec<u8>> {
        let errors = self.errors.clone().unwrap_or(String::new());
        vec![
            self.library.contents(),
            self.contents.clone(),
            errors.into_bytes(),
        ]
    }

    /// A program with errors leaves out the pairs that are wholly in its dependencies.
    pub fn pairs(&self) -> Vec<(String, String)> {
        let mut pairs = Vec::new();
        for (index, one) in self.paths.iter().enumerate() {
            for other in self.paths.iter().take(index) {
                if self.errors.is_none() || !is_below(one) || !is_below(other) {
                    pairs.push((one.clone(), other.clone()));
                }
            }
        }
        pairs
    }

    /// Gives the two paths one id, if either has a name to change.
    pub fn collide(&mut self, case: usize, one: &str, other: &str, pool: &Pool) {
        let mut found = colliding(one, other, &self.free);
        if found.is_none() {
            found = colliding(other, one, &self.free);
        }
        let Some((old, new)) = found else {
            return;
        };

        let (one, other) = (rename(one, &old, &new), rename(other, &old, &new));
        println!("case {case} {one} {other}");
        assert!(id_of(&one) == id_of(&other), "the hash has changed");
        self.check(case, &self.original.renamed(&old, &new), pool);
    }

    /// Changes every name but the crates'.
    pub fn scatter(&mut self, case: usize, pool: &Pool) {
        let mut program = self.original.clone();
        for name in self.free.iter() {
            if !self.original.crates.contains(name) {
                program = program.renamed(name, &format!("{name}_{case}"));
            }
        }
        println!("case {case}");
        self.check(case, &program, pool);
    }

    fn check(&mut self, case: usize, program: &Program, pool: &Pool) {
        let mut sessions = open(program, Mode::OneShot);
        let clean = self.library.program(program, &mut sessions, pool);
        if program.crates == self.original.crates {
            let edited = bytes_of(&self.library.program(program, &mut self.sessions, pool));
            let undone = bytes_of(
                &self
                    .library
                    .program(&self.original, &mut self.sessions, pool),
            );
            assert!(
                undone == self.compiled,
                "undoing the edit gave {:?}",
                undone.err()
            );

            if edited != bytes_of(&clean) && !(is_refusal(&edited) && is_refusal(&clean)) {
                return println!(
                    "differs after an edit: {:?}, not {:?}",
                    edited.err(),
                    clean.err()
                );
            }
        }

        let linked = link(&self.library, program, &clean, pool);
        self.judge(&format!("{case}"), &linked);

        // The specializer drops what it doesn't reach, so the link may no longer see a collision.
        if self.errors.is_none()
            && let Ok(mut own) = clean
        {
            let linked = match own.specialize(program, &mut sessions, &mut self.exports, pool) {
                Ok(()) => self.library.link(program, &own, pool),
                Err(error) => Err(error),
            };
            self.judge(&format!("{case}-fuel"), &linked);
        }
    }

    fn judge(&self, file: &str, linked: &Result<Vec<u8>, String>) {
        match (linked, &self.errors) {
            _ if is_refusal(linked) => println!("refused"),
            (Ok(executable), None) => {
                let bytes = Rope::from_vec(executable.clone());
                assert!(cli::disk::write_executable(file, &bytes).is_ok());
                println!("built {file}");
            }
            (Err(found), Some(wanted)) if summary(found) == summary(wanted) => println!("same"),
            _ => println!("differs {file} {:?}", linked.as_ref().err()),
        }
    }
}

/// When ids are cut short, the program may have one as it is written.
fn without_collision(library: &Built, mut program: Program, pool: &Pool) -> Program {
    while is_refusal(&library.program(&program, &mut open(&program, Mode::OneShot), pool)) {
        for name in &program.crates.clone() {
            program = program.renamed(name, &format!("{name}_"));
        }
    }
    program
}

fn free_names(program: &Program, paths: &[String], fixed: &[String]) -> HashSet<String> {
    let (words, mut free) = (program.words(), HashSet::new());
    for path in paths {
        for name in path.split("::").map(|it| it.replace("!", "")) {
            if words.contains(&name) {
                free.insert(name);
            }
        }
    }
    for path in fixed {
        for name in &pieces(path) {
            free.remove(name);
        }
    }
    free
}

fn is_below(path: &str) -> bool {
    path.starts_with("low") || path.starts_with("side")
}

fn bytes_of(built: &Result<Built, String>) -> Result<Vec<u8>, String> {
    match built {
        Ok(own) => Ok(own.to_bytes()),
        Err(errors) => Err(errors.clone()),
    }
}

fn link(
    library: &Built,
    program: &Program,
    built: &Result<Built, String>,
    pool: &Pool,
) -> Result<Vec<u8>, String> {
    match built {
        Ok(own) => library.link(program, own, pool),
        Err(errors) => Err(errors.clone()),
    }
}

fn is_refusal<T>(outcome: &Result<T, String>) -> bool {
    match outcome {
        Ok(_) => false,
        Err(errors) => errors.contains("the same hash") || errors.contains("two items have the id"),
    }
}

/// The errors' messages and line numbers, without the names in them.
fn summary(errors: &str) -> String {
    let mut summary = String::new();
    for line in errors.lines() {
        if let Some((number, _)) = line.split_once('|') {
            summary.push_str(number);
        } else if !line.contains("-->") {
            for outside in line.split("`").step_by(2) {
                summary.push_str(outside);
            }
        }
    }
    summary
}
