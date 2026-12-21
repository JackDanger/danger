// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt check DIR` with DIR the source root of one library of a project: that library's modules are checked, with what they reach of
//! the others, and no more. Through the built binary and the file system.

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A project of two libraries in a fresh folder. `app` uses one module of `base`. The other module of `base`, which `app` does not
/// reach, is ill typed.
fn project(tag: &str) -> PathBuf {
    let root = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-test-one-library-{tag}-{}", common::unique()));
    let write = |file: &str, text: &str| {
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().expect("in a folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
    };
    write(
        "antt-project.json",
        r#"{"name": "app", "src": "app/src", "mounts": {"base": "base"}}"#,
    );
    write("base/antt-project.json", r#"{"name": "base"}"#);
    // (a second project, which mounts one whose sources lie outside its folder)
    write(
        "inner/antt-project.json",
        r#"{"name": "near", "mounts": {"far": "far"}}"#,
    );
    write(
        "inner/far/antt-project.json",
        r#"{"name": "far", "src": "/antt-test-no-such-folder/src"}"#,
    );
    write("inner/src/Lib.antt", "");
    write("inner/notes/readme.txt", "no module\n");
    write("base/src/Lib.antt", "pub mod Used\npub mod Broken\n");
    write(
        "base/src/Used.antt",
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n",
    );
    write(
        "base/src/Broken.antt",
        "from base.Used use N, z\n\npub wrong : N\nwrong = Type 0\n",
    );
    write("app/src/Lib.antt", "pub mod Main\n");
    write(
        "app/src/Main.antt",
        "from base.Used use N, z, s\n\npub one : N\none = s z\n",
    );
    write("app/notes/readme.txt", "no module\n");
    root
}

fn check(dir: &Path) -> (Option<i32>, String) {
    let o: Output = Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", "/nonexistent/antt-cli-one-library")
        .arg("check")
        .arg("--no-cache")
        .arg(dir)
        .output()
        .expect("antt runs");
    let said = format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    (o.status.code(), said)
}

#[test]
fn a_librarys_source_root_means_that_library() {
    let root = project("roots");
    // the whole project: the ill-typed module is met
    let (code, said) = check(&root);
    assert_eq!(code, Some(1), "{said}");
    // (at its fourth line, the ill-typed body: its `use` line is read)
    assert!(said.contains("Broken.antt:4:"), "{said}");
    // `app` alone: its module, and of `base` what that reaches
    let (code, said) = check(&root.join("app/src"));
    assert_eq!(code, Some(0), "{said}");
    assert!(
        said.contains("Main.antt") && !said.contains("Broken"),
        "{said}"
    );
    // `base` alone
    let (code, said) = check(&root.join("base/src"));
    assert_eq!(code, Some(1), "{said}");
    assert!(
        said.contains("Broken.antt") && !said.contains("Main.antt"),
        "{said}"
    );
    // (written with a dot and a slash at its end, it is the same folder)
    let (code, said) = check(&root.join("app/./src/"));
    assert_eq!(code, Some(0), "{said}");
    let _ = std::fs::remove_dir_all(&root);
}

/// A folder below a source root means the modules in it, and the one after which it is named, with what they reach.
#[test]
fn a_folder_below_a_source_root_means_its_modules() {
    let root = project("below");
    let write = |file: &str, text: &str| {
        let at = root.join("base/src").join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    write("Lib.antt", "pub mod Used\npub mod Broken\npub mod Sub\n");
    write("Sub.antt", "mod Kid\n");
    write("Sub/Kid.antt", "from base.Used use N, z\n\nk : N\nk = z\n");
    write("Subway/notes.txt", "no module\n");
    let (code, said) = check(&root.join("base/src/Sub"));
    assert_eq!(code, Some(0), "{said}");
    let met =
        ["Sub.antt", "Kid.antt", "Used.antt", "Broken", "Lib.antt"].map(|it| said.contains(it));
    assert_eq!(met, [true, true, true, false, false], "{said}");
    write("Sub/Stray.antt", "");
    let (code, said) = check(&root.join("base/src/Sub"));
    assert!(code == Some(1) && said.contains("Stray.antt"), "{said}");
    let (code, said) = check(&root.join("base/src/Subway"));
    assert_eq!(code, Some(2), "{said}");
    let _ = std::fs::remove_dir_all(&root);
}

/// A folder that is neither a project's folder nor a library's source root is refused, in one line that names the folders to give. It
/// names no library that could not be given: `far` lies outside the project's folder, with no project file above it. A folder with no
/// project file above it is told that.
#[test]
fn any_other_folder_is_told_what_to_give() {
    let root = project("others");
    for dir in ["app", "app/notes"] {
        let (code, said) = check(&root.join(dir));
        assert_eq!(code, Some(2), "{dir}: {said}");
        assert!(
            said.contains("is neither a project's folder (it holds no antt-project.json) nor the source root of a library")
                && said.contains("`app` (")
                && said.contains("`base` ("),
            "{dir}: {said}"
        );
        assert_eq!(said.lines().count(), 1, "{dir}: {said}");
    }
    let (code, said) = check(&root.join("inner/notes"));
    assert_eq!(code, Some(2), "{said}");
    assert!(
        said.contains("`near` (") && !said.contains("`far`"),
        "{said}"
    );
    let (code, said) = check(Path::new("/"));
    assert_eq!(code, Some(2), "{said}");
    assert!(
        said.contains("/: there is no antt-project.json in this folder or in a folder above it"),
        "{said}"
    );
    let _ = std::fs::remove_dir_all(&root);
}

/// A check of a folder counts a module's goals and does not show them: the library's line says how to see them. It says nothing where no
/// module has a hole.
#[test]
fn a_folders_check_says_how_to_see_a_modules_goals() {
    let root = project("goals");
    let pointer = "; to see the goals: `--goals`, or `antt check --allow-holes` on a module's file";
    let (_, said) = check(&root.join("app/src"));
    assert!(!said.contains(pointer), "{said}");
    std::fs::write(
        root.join("app/src/Main.antt"),
        "from base.Used use N, z, s\n\npub one : N\none = s ?\n",
    )
    .expect("a file");
    let (code, said) = check(&root.join("app/src"));
    assert_eq!(code, Some(1), "{said}");
    let line =
        (said.lines().find(|l| l.contains(": library `app`: "))).expect("the library's line");
    assert!(line.ends_with(pointer), "{said}");
    let _ = std::fs::remove_dir_all(&root);
}
