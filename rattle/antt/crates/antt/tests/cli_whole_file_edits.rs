// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Edits of whole FILES of a library: a module's file removed or renamed, with its parent's `mod` line or without, a
//! module `M.S` added where `M` declares a type `S`, two files' texts exchanged. After each, `antt check DIR` over the cache as it stood before the edit must say what
//! `antt check --no-cache DIR` says. `incremental_oracle.rs` edits inside one file and never adds or removes one.

mod common;

use common::num_before;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

/// The output that must match with and without the cache.
#[derive(Debug, PartialEq, Eq)]
struct Said {
    exit: Option<i32>,
    /// by module file: declarations admitted, rejected, with holes
    modules: BTreeMap<String, (usize, usize, usize)>,
    /// the library's modules, declarations admitted, declarations not admitted
    library: (usize, usize, usize),
    /// the other unindented lines but notes: the errors
    errors: BTreeSet<String>,
}

/// What `antt check` says of the library in `dir`, and how many modules it loaded from the cache.
fn check(dir: &Path, cache: Option<&Path>) -> (Said, usize) {
    let mut antt = Command::new(common::antt_program());
    antt.current_dir(dir)
        .env_remove("ANTT_CACHE_DEBUG")
        .arg("check");
    match cache {
        Some(c) => antt.env("ANTT_CACHE_DIR", c),
        None => antt.arg("--no-cache"),
    };
    let out = antt.arg(".").output().expect("antt runs");
    let text = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
    let mut said = Said {
        exit: out.status.code(),
        modules: BTreeMap::new(),
        library: (0, 0, 0),
        errors: BTreeSet::new(),
    };
    let mut loaded = 0;
    for line in text.lines() {
        let counted = |what: &str| num_before(line, what).unwrap_or(0);
        if line.contains(": library `") {
            loaded = counted(" unchanged, loaded from the cache");
            said.library = (
                counted(" module(s)"),
                counted(" declaration(s) admitted"),
                counted(" not"),
            );
        } else if let Some((file, rest)) = line.split_once(".antt: ")
            && rest.contains(" declaration(s) admitted")
        {
            // (a cached module prints no rejected or hole count: it has neither)
            let counts = (
                counted(" declaration(s) admitted"),
                counted(" rejected"),
                counted(" with holes"),
            );
            said.modules.insert(file.to_string(), counts);
        } else if line.contains(" checked together: ") {
            // (the run's own line: the one library's counts again, and the seconds)
        } else if !line.starts_with(' ') && !line.contains(": note: ") && !line.is_empty() {
            said.errors.insert(line.to_string());
        }
    }
    (said, loaded)
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("a directory");
    for entry in std::fs::read_dir(from).expect("a directory to read") {
        let entry = entry.expect("an entry");
        let (src, dst) = (entry.path(), to.join(entry.file_name()));
        if src.is_dir() {
            copy_dir(&src, &dst);
        } else {
            std::fs::copy(&src, &dst).expect("a file copied");
        }
    }
}

#[derive(Clone, Debug)]
enum Edit {
    /// the file, and its parent's `mod` line
    Removed(String),
    /// the file, and the name on its parent's `mod` line
    Renamed(String),
    /// the file alone: its parent's `mod` line is left and names no file
    RemovedAlone(String),
    /// the file alone: its parent's `mod` line names no file, and no line names the file
    RenamedAlone(String),
    /// a module `M.S` where module `M` declares a data type or a record `S`
    AddedBeside(String),
    Exchanged(String, String),
}

/// The module files under `src`, relative to it, sorted.
fn modules_of(src: &Path) -> Vec<String> {
    fn walk(dir: &Path, src: &Path, out: &mut Vec<String>) {
        for entry in std::fs::read_dir(dir).expect("a directory to read") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                walk(&path, src, out);
            } else if path.extension().is_some_and(|e| e == "antt") {
                let rel = path.strip_prefix(src).expect("under src");
                out.push(rel.to_str().expect("a name in UTF-8").to_string());
            }
        }
    }
    let mut out = Vec::new();
    walk(src, src, &mut out);
    out.sort();
    out
}

fn edits_of(src: &Path) -> Vec<Edit> {
    let files = modules_of(src);
    let mut edits = Vec::new();
    for f in &files {
        edits.push(Edit::Removed(f.clone()));
        edits.push(Edit::Renamed(f.clone()));
        edits.push(Edit::RemovedAlone(f.clone()));
        edits.push(Edit::RenamedAlone(f.clone()));
        let text = std::fs::read_to_string(src.join(f)).expect("a module's text");
        for line in text.lines() {
            let line = line.strip_prefix("pub ").unwrap_or(line);
            let declared = (line.strip_prefix("data ")).or_else(|| line.strip_prefix("record "));
            if let Some(name) = declared.and_then(|rest| rest.split(' ').next()) {
                let module = f.strip_suffix(".antt").expect("a module file");
                edits.push(Edit::AddedBeside(format!("{module}/{name}.antt")));
            }
        }
    }
    for pair in files.windows(2) {
        edits.push(Edit::Exchanged(pair[0].clone(), pair[1].clone()));
    }
    edits
}

/// Rewrites the `mod` line for the module file `f` in its parent's header: `to` gives the new line from the old one's
/// mark (`""` or `"pub "`) and name, or none. The root has no such line.
fn mod_line(src: &Path, f: &str, to: impl Fn(&str, &str) -> Option<String>) {
    if f == "Lib.antt" {
        return;
    }
    let module = Path::new(f.strip_suffix(".antt").expect("a module file"));
    let name = module.file_name().and_then(|n| n.to_str()).expect("a name");
    let parent = match module.parent().filter(|p| *p != Path::new("")) {
        Some(folder) => src.join(folder).with_extension("antt"),
        None => src.join("Lib.antt"),
    };
    let text = std::fs::read_to_string(&parent).expect("the parent's text");
    let mut found = 0;
    let lines = text.lines().filter_map(|l| {
        let (mark, rest) = l
            .strip_prefix("pub ")
            .map_or(("", l), |rest| ("pub ", rest));
        match rest.strip_prefix("mod ") == Some(name) {
            true => {
                found += 1;
                to(mark, name)
            }
            false => Some(l.to_string()),
        }
    });
    let text: String = lines.map(|l| l + "\n").collect();
    // (or the edit would be the one that leaves the line alone)
    assert_eq!(found, 1, "{f}: the lines `mod {name}` in {parent:?}");
    std::fs::write(parent, text).expect("the parent's header");
}

fn apply(edit: &Edit, src: &Path) {
    let moved = |f: &str| {
        format!(
            "{}Moved.antt",
            f.strip_suffix(".antt").expect("a module file")
        )
    };
    match edit {
        Edit::Removed(f) => {
            std::fs::remove_file(src.join(f)).expect("removed");
            mod_line(src, f, |_, _| None);
        }
        Edit::Renamed(f) => {
            std::fs::rename(src.join(f), src.join(moved(f))).expect("renamed");
            mod_line(src, f, |mark, name| Some(format!("{mark}mod {name}Moved")));
        }
        Edit::RemovedAlone(f) => std::fs::remove_file(src.join(f)).expect("removed"),
        Edit::RenamedAlone(f) => std::fs::rename(src.join(f), src.join(moved(f))).expect("renamed"),
        Edit::AddedBeside(f) => {
            let path = src.join(f);
            std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder made");
            common::write(path, "abbrev fresh : Type 1\nfresh = Type 0\n").expect("written");
        }
        Edit::Exchanged(a, b) => {
            let read = |f: &str| std::fs::read(src.join(f)).expect("read");
            let (ta, tb) = (read(a), read(b));
            common::write(src.join(a), tb).expect("written");
            common::write(src.join(b), ta).expect("written");
        }
    }
}

/// The cache is keyed by file path, so each thread keeps one directory of its own and fills a cache there once.
#[test]
fn a_check_over_the_cache_says_what_a_fresh_one_says_after_a_whole_file_edit() {
    let fixture =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface/libraries/incr");
    let base = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-whole-file-edits-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let edits = edits_of(&fixture.join("src"));
    assert!(
        edits.len() > 100,
        "only {} edits; expected over 100",
        edits.len()
    );
    const THREADS: usize = 8;
    let workers: Vec<_> = (0..THREADS)
        .map(|shard| {
            let (fixture, base, edits) = (fixture.clone(), base.clone(), edits.clone());
            std::thread::spawn(move || {
                let (tree, cold, warm) = (
                    base.join(format!("{shard}/tree")),
                    base.join(format!("{shard}/cold")),
                    base.join(format!("{shard}/warm")),
                );
                copy_dir(&fixture, &tree);
                assert_eq!(
                    check(&tree, Some(&cold)).0.exit,
                    Some(0),
                    "the fixture checks"
                );
                let (mut differ, mut at_stake, mut from_cache) = (Vec::new(), 0, 0);
                for edit in edits.iter().skip(shard).step_by(THREADS) {
                    let _ = std::fs::remove_dir_all(&tree);
                    let _ = std::fs::remove_dir_all(&warm);
                    copy_dir(&fixture, &tree);
                    copy_dir(&cold, &warm);
                    apply(edit, &tree.join("src"));
                    let (fresh, _) = check(&tree, None);
                    let (cached, loaded) = check(&tree, Some(&warm));
                    at_stake += usize::from(fresh.exit != Some(0));
                    from_cache += usize::from(loaded > 0);
                    if fresh != cached {
                        differ.push(format!(
                            "{edit:?}:\n  fresh:  {fresh:?}\n  cached: {cached:?}"
                        ));
                    }
                }
                (differ, at_stake, from_cache)
            })
        })
        .collect();
    let (mut differ, mut at_stake, mut from_cache) = (Vec::new(), 0, 0);
    for w in workers {
        let (d, n, c) = w.join().expect("a thread of this test");
        differ.extend(d);
        at_stake += n;
        from_cache += c;
    }
    let _ = std::fs::remove_dir_all(&base);
    assert!(differ.is_empty(), "{}", differ.join("\n"));
    // (so that the test cannot pass because no edit breaks anything, or because the cache is never used)
    assert!(
        at_stake > 40,
        "only {at_stake} edits leave the library with an error"
    );
    assert!(
        from_cache * 2 > edits.len(),
        "a module was loaded from the cache after only {from_cache} edits"
    );
}
