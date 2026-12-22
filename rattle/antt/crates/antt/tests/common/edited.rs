// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small projects in which ONE file is edited, and what a check over the old cache must then tell.
//!
//! Each case is a small project. It is checked into a cache. One file is edited. Then it is checked three ways: over that cache, with
//! `--no-cache`, and into a new, empty cache. The three must tell the same (the exit status, the counts, the errors), and each module's
//! checked file must hold the same bytes in the old cache as in the new one. A note on an accepted declaration shows in the bytes alone.

use super::num_before;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

pub struct Case {
    pub name: &'static str,
    /// each module with its text, in pieces. A module of the library `t` by its path under `src`; a name that begins with `@` is a path
    /// from the project's root, for the second library's files. `src/Lib.antt` is made of the names that have no `/`
    pub files: &'static [(&'static str, &'static [&'static str])],
    /// the file that is edited (a module, named as in `files`; `Lib`; or `@antt-project.json`), the text that goes (it stands there
    /// once) and the text that comes
    pub edit: (
        &'static str,
        &'static [&'static str],
        &'static [&'static str],
    ),
    /// the project has a library `dep` too, on which `t` depends
    pub two_libraries: bool,
}

/// What a case is run under, beside its texts.
pub struct Under {
    /// the project file, where it is not one of the two that `Case::two_libraries` chooses between
    pub project: Option<&'static str>,
    /// flags of every `antt check` of the case
    pub flags: &'static [&'static str],
}

impl Under {
    pub const PLAIN: Under = Under {
        project: None,
        flags: &[],
    };
}

/// What a run tells: its exit status; how many modules, and declarations admitted and not; its errors, sorted.
type Told = (Option<i32>, [Option<usize>; 3], Vec<String>);

/// `antt check` of the project in `dir`: over the cache `cache`, or with `--no-cache`.
fn check(dir: &Path, cache: Option<&Path>, flags: &[&str]) -> Told {
    let mut antt = Command::new(super::antt_program());
    antt.current_dir(dir)
        .env_remove("ANTT_CACHE_DEBUG")
        .arg("check")
        .args(flags);
    match cache {
        Some(cache) => antt.env("ANTT_CACHE_DIR", cache),
        None => antt.arg("--no-cache"),
    };
    let out = antt.arg(".").output().expect("antt runs");
    let said =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    let summary = said.rsplit("checked together:").next().unwrap_or_default();
    let counts =
        [" module(s)", " declaration(s) admitted", " not"].map(|what| num_before(summary, what));
    // (`FILE:LINE:COLUMN: KIND: …`, but for the notes)
    let is_an_error = |line: &&str| {
        let mut parts = line.splitn(4, ':');
        let (_, at, column, rest) = (parts.next(), parts.next(), parts.next(), parts.next());
        let number = |n: Option<&str>| {
            n.is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        };
        number(at) && number(column) && rest.is_some_and(|rest| !rest.starts_with(" note"))
    };
    let mut errors: Vec<String> = said
        .lines()
        .filter(is_an_error)
        .map(str::to_string)
        .collect();
    errors.sort();
    (out.status.code(), counts, errors)
}

/// The checked files under `cache`, each by its name. (`<module>.decls.oantt` holds a module's saved records, which gather from run to
/// run.)
fn checked_files(cache: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut found = BTreeMap::new();
    let mut folders = vec![cache.to_path_buf()];
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder)
            .expect("a folder of the cache")
            .flatten()
        {
            let (path, name) = (
                entry.path(),
                entry.file_name().to_string_lossy().into_owned(),
            );
            if path.is_dir() {
                folders.push(path);
            } else if name.ends_with(".oantt") && !name.ends_with(".decls.oantt") {
                found.insert(name, std::fs::read(&path).expect("a checked file"));
            }
        }
    }
    found
}

/// Why the case fails, if it does.
fn run(case: &Case, under: &Under, dir: &Path) -> Result<(), String> {
    let at = |file: &str| match (file.strip_prefix('@'), file.ends_with(".json")) {
        (Some(path), true) => dir.join(path),
        (Some(path), false) => dir.join(format!("{path}.antt")),
        (None, _) => dir.join(format!("src/{file}.antt")),
    };
    let project = under.project.unwrap_or(match case.two_libraries {
        true => r#"{"name":"t","mounts":{"dep":"dep"}}"#,
        false => r#"{"name":"t"}"#,
    });
    let write = |path: PathBuf, text: String| {
        std::fs::create_dir_all(path.parent().expect("it is in a folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
    };
    write(dir.join("antt-project.json"), project.to_string());
    // (the projects that the cases mount)
    for (folder, name) in [("dep", "dep"), ("x", "X")] {
        let named = format!(r#"{{"name":"{name}","src":"."}}"#);
        write(dir.join(folder).join("antt-project.json"), named);
    }
    let top = case.files.iter().map(|(module, _)| *module);
    let top = top.filter(|module| !module.contains('/') && !module.starts_with('@'));
    write(
        at("Lib"),
        top.map(|module| format!("pub mod {module}\n")).collect(),
    );
    for (module, text) in case.files {
        write(at(module), text.concat());
    }
    let (old, new) = (dir.join("cache"), dir.join("cache-new"));
    let cold = check(dir, Some(&old), under.flags);
    if cold.0 != Some(0) {
        return Err(format!(
            "the project does not check before the edit: {:?}",
            cold.2
        ));
    }
    let (module, goes, comes) = case.edit;
    let (text, goes) = (
        std::fs::read_to_string(at(module)).expect("its text"),
        goes.concat(),
    );
    if text.matches(&goes).count() != 1 {
        return Err(format!(
            "the text that goes does not stand once in {module}"
        ));
    }
    write(at(module), text.replacen(&goes, &comes.concat(), 1));
    let (warm, scratch, anew) = (
        check(dir, Some(&old), under.flags),
        check(dir, None, under.flags),
        check(dir, Some(&new), under.flags),
    );
    if warm != scratch || anew != scratch {
        return Err(format!(
            "over the cache: {warm:?}\n    with --no-cache: {scratch:?}\n    into a new cache: {anew:?}"
        ));
    }
    let (kept, fresh) = (checked_files(&old), checked_files(&new));
    // (or nothing would be compared: if antt gave its checked files another suffix, say)
    if fresh.is_empty() && anew.1[1].is_some_and(|admitted| admitted > 0) {
        return Err(
            "antt admitted declarations into a new cache, but no `.oantt` file stands in it, so no bytes were compared: has antt changed what it calls its checked files?"
                .to_string(),
        );
    }
    let other: Vec<&String> = (fresh.iter())
        .filter(|(name, bytes)| kept.get(*name) != Some(*bytes))
        .map(|(name, _)| name)
        .collect();
    match other.is_empty() {
        true => Ok(()),
        false => Err(format!(
            "the old cache's file is not the new cache's: {other:?}"
        )),
    }
}

/// Runs the cases, each in a folder of its own under one that `tag` names, and fails with the list of those that fail. The
/// environment variable that `only` names, where it is set, picks the cases whose names hold its words.
pub fn all_tell_the_same<'c>(
    tag: &str,
    only: &str,
    cases: impl Iterator<Item = (&'c Case, &'c Under)>,
) {
    let root = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-test-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let words = std::env::var(only).unwrap_or_default();
    let cases: Vec<(usize, (&Case, &Under))> = (cases.enumerate())
        .filter(|(_, (case, _))| case.name.contains(&words))
        .collect();
    assert!(!cases.is_empty(), "no case's name holds {words:?}");
    let failed: Vec<String> = (cases.iter())
        .filter_map(|(n, (case, under))| {
            let why = run(case, under, &root.join(n.to_string())).err()?;
            Some(format!("{}:\n    {why}", case.name))
        })
        .collect();
    assert!(
        failed.is_empty(),
        "{} of {} cases:\n{}",
        failed.len(),
        cases.len(),
        failed.join("\n")
    );
    let _ = std::fs::remove_dir_all(&root);
}
