// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Edits three crates at random, and checks each rebuild's interfaces, code and errors against a clean
//! build's. No test runs it: give it `library`, the root that `tests/generate` writes, a seed and a
//! number of steps.

#![targets("x86_64-linux")]
#![total(derives)]

mod crates;
mod edits;

use crates::Build;
use driver::{Key, Session};
use engine::Mode;
use files::{Disk, Memory};
use limits::{CompilationConfig, EffortConfig};
use pool::Pool;
use std::process::ExitCode;

#[unconfined]
fn main() -> ExitCode {
    let words: Vec<String> = std::env::args().collect();
    let [_, folder, root, seed, steps] = words.as_slice() else {
        eprintln!("usage: random_edits LIBRARY_FOLDER PROGRAM_ROOT SEED STEPS");
        return ExitCode::FAILURE;
    };

    let pool = Pool::new(1);
    let library = Build::of_library(folder.as_str(), &pool);

    let mut random = Random {
        state: seed.parse::<u64>().expect("SEED is a number"),
    };
    run(
        &library,
        root.as_str(),
        &mut random,
        steps.parse::<usize>().expect("STEPS is a number"),
        &pool,
    );
    ExitCode::SUCCESS
}

/// A crate, one of its files, and one of that file's edits.
type Edit = (usize, usize, usize);

#[unconfined]
fn run(library: &Build, root: &str, random: &mut Random, steps: usize, pool: &Pool) {
    let paths = paths_of(root, pool);
    let mut files = Vec::new();
    for level in 0..crates::NAMES.len() {
        files.push(crates::files_of(level, &paths));
    }

    let mut sessions = crates::open(Mode::Incremental);
    let first = Build::new(library, &mut sessions, &files, root, pool);
    assert!(first.errors.is_empty(), "{}", first.errors);

    // The edits since the program last compiled.
    let mut suspects: Vec<Edit> = Vec::new();
    let (mut compiled, mut rechecked) = (0usize, 0usize);

    for step in 0..steps {
        edit_or_undo(&mut files, &paths, &mut suspects, random);

        let rebuilt = Build::new(library, &mut sessions, &files, root, pool);
        let clean = Build::new(
            library,
            &mut crates::open(Mode::OneShot),
            &files,
            root,
            pool,
        );
        assert!(
            rebuilt.errors == clean.errors && rebuilt.bytes == clean.bytes,
            "step {step}, after {suspects:?}\nrebuilt: {}\nclean: {}",
            rebuilt.errors,
            clean.errors
        );

        if clean.errors.is_empty() {
            suspects.clear();
            compiled = compiled.wrapping_add(1);
        }
        rechecked = rechecked.wrapping_add(checked_batches(&sessions));
    }
    println!(
        "{steps} builds agree, {compiled} of them with no errors; {rechecked} batches were checked again"
    );
}

#[unconfined]
fn paths_of(root: &str, pool: &Pool) -> Vec<String> {
    let mut session = Session::new(
        Mode::OneShot,
        "app",
        CompilationConfig::default(),
        EffortConfig::default(),
        Vec::new(),
        &[],
    );
    assert!(session.load(&Disk, root, pool).is_ok());
    session
        .modules()
        .iter()
        .map(|it| String::from(it.path()))
        .collect()
}

fn checked_batches(sessions: &[Session]) -> usize {
    let mut count = 0usize;
    for session in sessions {
        count = count.wrapping_add(
            session
                .executed()
                .iter()
                .filter(|key| matches!(key, Key::Mir(_)))
                .count(),
        );
    }
    count
}

fn edit_or_undo(
    files: &mut [Memory],
    paths: &[String],
    suspects: &mut Vec<Edit>,
    random: &mut Random,
) {
    if !suspects.is_empty() && random.below(4) > 0 {
        return toggle(files, paths, suspects.pop().expect("there is a suspect"));
    }

    for _ in 0..=random.below(4) / 3 {
        let level = random
            .below(crates::NAMES.len().wrapping_add(1))
            .saturating_sub(1);
        let file = random.below(paths.len());
        let edit = (level, file, random.below(edits_of(file).len()));
        toggle(files, paths, edit);
        suspects.push(edit);
    }
}

fn edits_of(file: usize) -> &'static [(&'static str, &'static str)] {
    if file == 0 {
        &edits::ROOT
    } else {
        &edits::MODULE
    }
}

/// Makes the edit, or undoes it if it has been made.
fn toggle(files: &mut [Memory], paths: &[String], (level, file, edit): Edit) {
    let files = files.get_mut(level).expect("the crate is in range");
    let path = paths.get(file).expect("the file is the program's").as_str();
    let (old, new) = *edits_of(file).get(edit).expect("the edit is in range");

    let text = crates::read(files, path);
    let edited = if text.contains(new) {
        text.replace(new, old)
    } else {
        text.replace(old, new)
    };
    files.insert(path, edited.into_bytes());
}

#[derive(Clone, Copy)]
struct Random {
    state: u64,
}

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.state = self
            .state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.state >> 33) as usize)
            .checked_rem(bound)
            .expect("the bound isn't 0")
    }
}
