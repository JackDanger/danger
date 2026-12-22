// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is spelled like a path and is none (a projection from a variable that is spelled like a library, or like `Prim`), through the program
//! `antt`: it ties a file to no native extension, and a check on several threads says what a check on one says.
//! Each text is held to a control, the same text with the variable renamed.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A project's folder, removed on drop.
struct Dir(PathBuf);

impl Dir {
    fn new(tag: &str, files: &[(&str, &str)]) -> Dir {
        let dir = std::env::temp_dir().join(format!("antt-seeming-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let dir = Dir(dir);
        for (file, text) in files {
            dir.write(file, text);
        }
        dir
    }

    fn write(&self, file: &str, text: &str) {
        let path = self.0.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
        std::fs::write(path, text).expect("written");
    }

    /// `antt` run in the folder over the cache `cache`, a folder in it: the exit code, and all that it printed.
    fn antt(&self, cache: &str, args: &[&str]) -> (Option<i32>, String) {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", self.0.join(cache))
            .args(args)
            .current_dir(&self.0)
            .output()
            .expect("antt runs");
        let printed = [&out.stdout, &out.stderr].map(|bytes| String::from_utf8_lossy(bytes));
        (out.status.code(), printed.concat())
    }

    /// The checked files in the cache `cache`, by file name.
    fn checked_files(&self, cache: &str) -> BTreeMap<String, Vec<u8>> {
        fn walk(dir: &Path, out: &mut BTreeMap<String, Vec<u8>>) {
            for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
                let path = entry.path();
                if path.is_dir() {
                    walk(&path, out);
                } else if path.extension().is_some_and(|x| x == "oantt") {
                    let name = path.file_name().expect("a name").to_string_lossy();
                    out.insert(name.into_owned(), std::fs::read(&path).expect("read"));
                }
            }
        }
        let mut out = BTreeMap::new();
        walk(&self.0.join(cache), &mut out);
        out
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The lines of a checked file that begin with `--@ key`.
fn lines(file: &[u8], key: &str) -> Vec<String> {
    (String::from_utf8_lossy(file).lines())
        .filter(|line| line.strip_prefix("--@ ").and_then(|l| l.split(' ').next()) == Some(key))
        .map(str::to_string)
        .collect()
}

/// Under a variable `Prim`, `Prim.Native.Nat` is two projections. The file says nothing of the extension `nat`, and a run without the extension takes
/// it from the cache, as it takes the control.
#[test]
fn a_projection_that_is_spelled_like_an_extensions_module_leans_on_no_extension() {
    let project = |key: &str| format!(r#"{{"name":"lib"{key}}}"#);
    let told = |variable: &str| {
        let text = format!(
            "pub record Inner : Type 1 where\n  pub Nat : Type 0\n\npub record Outer : Type 2 where\n  pub Native : Inner\n\n\
             abbrev pub get : Outer → Type 0\nget {variable} = {variable}.Native.Nat\n"
        );
        let dir = Dir::new(
            &format!("native-{variable}"),
            &[("src/Lib.antt", "pub mod D\n"), ("src/D.antt", &text)],
        );
        dir.write(
            "antt-project.json",
            &project(r#", "native-extensions": ["nat"]"#),
        );
        let mut told = vec![
            dir.antt("cache", &["check", "."]),
            dir.antt("cache", &["check", "."]),
        ];
        let files = dir.checked_files("cache");
        let d = files
            .iter()
            .find(|(name, _)| name.ends_with("D.oantt"))
            .expect("D's file");
        let natives = lines(d.1, "natives");
        dir.write("antt-project.json", &project(""));
        for args in [
            &["check", "."][..],
            &["check", "-j", "2", "."],
            &["check", "src/D.antt"],
            &["check", "--no-cache", "."],
        ] {
            told.push(dir.antt("cache", args));
        }
        (told, natives)
    };
    let control = told("p");
    assert!(
        control.0.iter().all(|(code, _)| *code == Some(0)),
        "{control:#?}"
    );
    assert!(!format!("{control:?}").contains("nat\""), "{control:#?}");
    // (seconds apart)
    let masked = |(told, natives): (Vec<(Option<i32>, String)>, Vec<String>)| {
        let told: Vec<_> = (told.into_iter())
            .map(|(code, said)| {
                let said: String = said.chars().filter(|c| !c.is_ascii_digit()).collect();
                (code, said)
            })
            .collect();
        (told, natives)
    };
    assert_eq!(masked(told("Prim")), masked(control));
}

/// A library with a seeming path, a true path, and modules enough to be walked side by side: a check on four threads leaves the
/// checked files that a check in one leaves, byte for byte, and so does the control.
#[test]
fn several_threads_say_what_one_says_of_seeming_paths() {
    for variable in ["mir", "m"] {
        let shadow = format!(
            "pub record Holder : Type 1 where\n  pub Syntax : Type 0\n\nabbrev pub get : Holder → Type 0\n\
             get {variable} = {variable}.Syntax\n\nabbrev pub sa : Type 1 → Type 1\nsa A = A\n"
        );
        let dir = Dir::new(
            &format!("jobs-{variable}"),
            &[
                (
                    "antt-project.json",
                    r#"{"name": "top", "src": "top/src", "mounts": {"mir": "mir"}}"#,
                ),
                ("mir/antt-project.json", r#"{"name": "mir"}"#),
                ("mir/src/Lib.antt", "pub mod Syntax\npub mod Other\n"),
                (
                    "mir/src/Syntax.antt",
                    "pub data Two : Type 0 where\n  ff tt : Two\n",
                ),
                (
                    "mir/src/Other.antt",
                    "pub data One : Type 0 where\n  one : One\n",
                ),
                (
                    "top/src/Lib.antt",
                    "pub mod Shadow\npub mod True\npub mod Over\npub mod P0\npub mod P1\npub mod Plain\npub mod Cmp\n",
                ),
                ("top/src/Shadow.antt", &shadow),
                (
                    "top/src/True.antt",
                    "abbrev pub t : mir.Other.One\nt = mir.Other.one\n",
                ),
                (
                    "top/src/Over.antt",
                    "from top.Shadow use Holder, get\nfrom top.True use t\n\nabbrev pub over : Holder → Type 0\nover h = get h\n",
                ),
                ("top/src/P0.antt", "abbrev pub p0 : Type 1\np0 = Type 0\n"),
                (
                    "top/src/P1.antt",
                    "from top.P0 use p0\n\nabbrev pub p1 : Type 1\np1 = p0\n",
                ),
                (
                    "top/src/Plain.antt",
                    "from top.P1 use p1\n\nabbrev pub pb : Type 1 → Type 1\npb A = A\n",
                ),
                (
                    "top/src/Cmp.antt",
                    "from top.Shadow use sa\nfrom top.Plain use pb\n\nabbrev pub e : (A : Type 1) → Id (Type 1) (sa A) (pb A)\ne A = Id.refl\n",
                ),
            ],
        );
        let (one, said) = dir.antt("one", &["check", "-j", "1", "."]);
        assert_eq!(one, Some(0), "{variable}: {said}");
        let (four, said) = dir.antt("four", &["check", "-j", "4", "."]);
        assert_eq!(four, Some(0), "{variable}: {said}");
        let (one, four) = (dir.checked_files("one"), dir.checked_files("four"));
        assert!(
            one.keys().any(|name| name.ends_with("Shadow.oantt")),
            "{:?}",
            one.keys()
        );
        let differ: Vec<&String> = (one.keys().chain(four.keys()))
            .filter(|name| one.get(*name) != four.get(*name))
            .collect();
        assert!(differ.is_empty(), "{variable}: {differ:?}");
        let shadow = one
            .iter()
            .find(|(name, _)| name.ends_with("Shadow.oantt"))
            .expect("its file");
        let named: Vec<String> = [
            "imports-written",
            "not-had",
            "asked",
            "reaches",
            "walked",
            "saw",
        ]
        .iter()
        .flat_map(|key| lines(shadow.1, key))
        .collect();
        assert!(
            !format!("{named:?}").contains("mir"),
            "{variable}: {named:?}"
        );
        let a_true_path = one
            .iter()
            .find(|(name, _)| name.ends_with("True.oantt"))
            .expect("its file");
        assert!(
            lines(a_true_path.1, "walked")
                .iter()
                .any(|l| l.contains("mir.Other")),
            "{variable}"
        );
    }
}
