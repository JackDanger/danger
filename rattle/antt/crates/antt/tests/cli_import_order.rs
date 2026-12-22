// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt check` refuses a `use` line that puts two constructors of one data type under one spelling
//! (`a as t, b as t`), whichever comes first, and a `use` line below a declaration.
//! The rules' cases are unit tests of `antt_elab` (`tests/modules.rs`). This holds what
//! the binary does with each refusal: exit code 1, also over a cache that holds the records of a
//! like text that is accepted.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

const KIT: &str = "pub data Two : Type 0 where\n  a : Two\n  b : Two\n";

/// A module that brings in `Two` and `items`, with `t` in a term and in a pattern.
fn module(items: &str) -> String {
    format!(
        "use probe.Kit\nfrom probe.Kit use Two, {items}\n\n\
         abbrev pub pick : Two\npick = t\n\n\
         abbrev pub g : Two → Two\ng t = Kit.a\ng u = Kit.b\n"
    )
}

fn scratch() -> PathBuf {
    option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-test-import-order-{}", common::unique()))
}

/// The exit code, and all that was printed.
fn check(project: &Path, cache: &Path, text: &str, flags: &[&str]) -> (Option<i32>, String) {
    common::write(project.join("src/M.antt"), text).expect("the module is written");
    let out = Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", cache)
        .env_remove("ANTT_CACHE_DEBUG")
        .arg("check")
        .args(flags)
        .arg(project.join("src/M.antt"))
        .output()
        .expect("antt runs");
    let said =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out.status.code(), said)
}

/// A project with the module `Kit`, and a folder for a cache, both under `dir`.
fn project_and_cache(dir: &Path) -> (PathBuf, PathBuf) {
    let (project, cache) = (dir.join("project"), dir.join("cache"));
    std::fs::create_dir_all(project.join("src")).expect("the project's folder");
    common::write(project.join("antt-project.json"), r#"{ "name": "probe" }"#)
        .expect("the project file");
    common::write(project.join("src/Kit.antt"), KIT).expect("the library");
    (project, cache)
}

#[test]
fn a_use_line_below_a_declaration_is_refused() {
    let dir = scratch();
    let (project, cache) = project_and_cache(&dir);
    let (import, first, second) = (
        "from probe.Kit use Two, a\n",
        "abbrev one : Type 1\none = Type 0\n",
        "abbrev pick : Two\npick = a\n",
    );
    // without a cache; then over one cache that holds the records of the text with its `from` line on top
    for flags in [&["--no-cache"][..], &[]] {
        let (code, said) = check(&project, &cache, &format!("{import}{first}{second}"), flags);
        assert_eq!(code, Some(0), "{said}");
        let (code, said) = check(&project, &cache, &format!("{first}{import}{second}"), flags);
        assert_eq!(code, Some(1), "{said}");
        for s in [
            "a `from` line stands at the top of its file, above every declaration",
            // (the reader of the text refuses it, so nothing of the file is checked)
            "0 declaration(s) admitted, 0 rejected, 0 with holes; stopped before the end of the file",
        ] {
            assert!(said.contains(s), "{s}: {said}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn two_constructors_of_one_type_under_one_name_are_refused_either_way_round() {
    let dir = scratch();
    let (project, cache) = project_and_cache(&dir);
    let apart = module("a as t, b as u");
    let clashing = [
        (module("a as t, b as t, b as u"), "`Kit.a`", "`Kit.b`"),
        (module("b as t, a as t, b as u"), "`Kit.b`", "`Kit.a`"),
    ];
    // without a cache; then over one cache that holds the records of the text that names them apart
    for flags in [&["--no-cache"][..], &[]] {
        let (code, said) = check(&project, &cache, &apart, flags);
        assert_eq!(code, Some(0), "{said}");
        for (text, was, is) in &clashing {
            let (code, said) = check(&project, &cache, text, flags);
            assert_eq!(code, Some(1), "{said}");
            for s in [
                format!("{was} is already brought in as `t`"),
                format!("{is} cannot be brought in as `t` too"),
                "0 declaration(s) admitted".to_string(),
            ] {
                assert!(said.contains(&s), "{s}: {said}");
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}
