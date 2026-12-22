// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an edit leaves alone in antt's cache.

use std::collections::BTreeMap;
use std::path::PathBuf;

use antt_facade::Fields;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Report;
use antt_facade::Term;

/// Enough definitions for the module to be divided.
const COUNT: u32 = 256;

fn path(names: &[&str]) -> Path {
    let mut path = Path::default();
    names.iter().for_each(|name| path.push(name));
    path
}

/// Defines `n7 : ℕ = 7` and so on, after `first`. Location ids count up, as a host's do.
fn check(first: &[(&str, &str)], cache: &std::path::Path) -> Report {
    let mut module = Module::default();
    let numbers = (0..COUNT).map(|it| (format!("n{it}"), it.to_string()));
    let first = first.iter().map(|it| (it.0.to_string(), it.1.to_string()));
    for (index, (name, text)) in (0..).zip(first.chain(numbers)) {
        let natural = Term::global(path(&["Prim", "Native", "Nat"]), "ℕ");
        let body = Term::snippet(&text, 0, 2 * index, "");
        module.withhold(2 * index, "hidden");
        module.define(&name, natural, body, false, 2 * index + 1);
    }

    let mut project = Project::default();
    project.add_module(&path(&["Own"]), module);
    antt_facade::check(project, cache.to_str().unwrap(), 4)
}

fn cache(test: &str) -> PathBuf {
    std::env::temp_dir().join(format!("antt-facade-{}-{test}", std::process::id()))
}

fn pieces_in(cache: &std::path::Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let files = std::fs::read_dir(cache).unwrap();
    let paths = files.map(|it| it.unwrap().path());
    let pieces = paths.filter(|it| it.to_str().unwrap().contains("Own.piece'"));
    BTreeMap::from_iter(pieces.map(|it| (it.clone(), std::fs::read(it).unwrap())))
}

#[test]
fn a_new_definition_changes_only_its_own_piece() {
    let cache = cache("new");
    assert!(check(&[], &cache).is_accepted());
    let before = pieces_in(&cache);
    assert!(check(&[("new", "0")], &cache).is_accepted());
    let after = pieces_in(&cache);

    assert!(before.len() > 1);
    let changed = after.iter().filter(|it| before.get(it.0) != Some(it.1));
    assert_eq!(changed.count(), 1);
}

#[test]
fn an_error_has_the_location_id_of_this_check() {
    let cache = cache("moved");
    let report = check(&[("wrong", "Type 0")], &cache);
    assert_eq!(report.error(0).location_id(), 0);
    let report = check(&[("new", "0"), ("wrong", "Type 0")], &cache);
    assert_eq!(report.error(0).location_id(), 2);
}

/// Defines a function whose variable is named `later`, before the libraries at `paths`.
fn check_before(paths: &[&[&str]], cache: &std::path::Path) -> Report {
    let natural = || Term::global(path(&["Prim", "Native", "Nat"]), "ℕ");
    let mut fields = Fields::default();
    fields.push("n", natural());
    let ty = Term::pi("it", Term::RecordType(fields), natural());

    let mut module = Module::default();
    module.define("get", ty, Term::snippet("λ later. later.n", 0, 0, ""), false, 1);
    let mut project = Project::default();
    project.add_module(&path(&["Own"]), module);
    for names in paths {
        project.add_module(&path(names), Module::default());
    }
    antt_facade::check(project, cache.to_str().unwrap(), 4)
}

#[test]
fn a_new_library_can_refuse_an_unchanged_snippet() {
    let cache = cache("library");
    assert!(check_before(&[], &cache).is_accepted());
    let report = check_before(&[&["later", "n"]], &cache);
    assert!(report.error(0).message().contains("begins a library's path"));
}

/// Checks a module over a file that is mended meanwhile. Returns whether antt checked the first text, which fails.
fn check_while_mending(cache: &std::path::Path) -> bool {
    let (folder, pipe) = (cache.with_extension("folder"), cache.join("Base.Gate.oantt"));
    let file = folder.join("Lib.antt");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::create_dir_all(cache).unwrap();
    std::fs::write(&file, "pub mod Gate\nfrom Base.Gate use gate\n").unwrap();
    std::fs::write(folder.join("Gate.antt"), "pub gate : Type 1\ngate = Type 0\n").unwrap();

    // Only that text names `Gate`, so antt has read it when it waits at this pipe. The file is mended then.
    assert!(std::process::Command::new("mkfifo").arg(&pipe).status().unwrap().success());
    std::thread::spawn(move || {
        let _open = std::fs::OpenOptions::new().write(true).open(&pipe).unwrap();
        let mended = file.with_extension("new");
        std::fs::write(&mended, "from Prim.Native.Nat use ℕ\npub zero : ℕ\nzero = 0\n").unwrap();
        std::fs::rename(mended, file).unwrap();
        std::fs::remove_file(pipe).unwrap();
    });

    let (mut project, mut module) = (Project::default(), Module::default());
    let natural = Term::global(path(&["Prim", "Native", "Nat"]), "ℕ");
    module.define("it", natural, Term::global(path(&["Base"]), "zero"), false, 0);
    project.add_folder("Base", folder.to_str().unwrap());
    project.add_module(&path(&["Own"]), module);
    assert!(antt_facade::check(project, cache.to_str().unwrap(), 4).is_accepted());
    cache.join("Base.Gate.oantt").is_file()
}

#[test]
fn what_a_second_attempt_accepts_is_checked_in_a_new_folder() {
    // Rarely, antt only reads ahead in the first text, and checks the mended one. That takes just one attempt.
    let mut caches = (0..20).map(|it| cache(&format!("second-attempt-{it}")));
    let cache = caches.find(|it| check_while_mending(it)).expect("some first attempt fails");
    assert!(cache.join("run-0/Base.oantt").exists() && cache.join("run-0/Own.oantt").exists());
}
