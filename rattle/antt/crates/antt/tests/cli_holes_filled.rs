// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An author works under `--allow-holes`, fills the holes, and runs a check without the flag over the same cache. That run is given checked
//! files of modules that import a module that had a hole. It takes those that are still valid and elaborates
//! the other modules again. Each test holds what it says to what a check into an empty cache says.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const FIRST: (&str, &str) = ("first/antt-project.json", r#"{"name":"first"}"#);
const THREE: &[(&str, &str)] = &[
    FIRST,
    (
        "second/antt-project.json",
        r#"{"name":"second","mounts":{"first":"../first"}}"#,
    ),
    (
        "antt-project.json",
        r#"{"name":"third","src":"third/src","mounts":{"second":"second"}}"#,
    ),
];
const FIRST_AND_THIRD: &[(&str, &str)] = &[
    FIRST,
    (
        "antt-project.json",
        r#"{"name":"third","src":"third/src","mounts":{"first":"first"}}"#,
    ),
];

/// What no test edits. `third.Use` rests on `second.Thm`'s theorem, whose statement is over a type of `first`.
const FIXED: &[(&str, &str)] = &[
    ("first/src/Lib.antt", "pub mod Code\npub mod Proof\n"),
    (
        "first/src/Proof.antt",
        "pub helper {ℓ} : {A : Type ℓ} → A → A\nhelper x = x\n",
    ),
    ("second/src/Lib.antt", "pub mod Spec\npub mod Thm\n"),
    (
        "second/src/Spec.antt",
        "pub from first.Code use Two, a, b\n\npub data Good (t : Two) : Type 0 where\n  good : Good t\n",
    ),
    ("third/src/Lib.antt", "pub mod Use\n"),
    (
        "third/src/Use.antt",
        "from second.Thm use thm\nfrom second.Spec use Good, a\n\npub uses : Good a\nuses = thm a\n",
    ),
];

/// Two modules with a hole each. The hole is a private definition, and `thm`, which rests on it, is abstract like any other: a reader sees only
/// its type. So what a reader records of `thm` does not change when the hole is filled.
const CODE_HOLED: (&str, &str) = (
    "first/src/Code.antt",
    "pub data Two : Type 0 where\n  a : Two\n  b : Two\n\nhole : Two → Two\nhole = ?\n\npub flip : Two → Two\nflip = hole\n",
);
const THM_HOLED: (&str, &str) = (
    "second/src/Thm.antt",
    "from second.Spec use Two, Good\n\nhole : (t : Two) → Good t\nhole = ?\n\npub thm : (t : Two) → Good t\nthm = hole\n",
);

/// The same two modules, finished.
const CODE: (&str, &str) = (
    "first/src/Code.antt",
    "pub data Two : Type 0 where\n  a : Two\n  b : Two\n\npub flip : Two → Two\nflip a = b\nflip b = a\n",
);
const THM: (&str, &str) = (
    "second/src/Thm.antt",
    "from second.Spec use Two, Good, good\nfrom first.Proof use helper\n\npub thm : (t : Two) → Good t\nthm t = helper good\n",
);

/// A project and its cache, in a folder of one test's own that is removed when the test ends.
struct Work(PathBuf);

impl Work {
    fn new(tag: &str, projects: &[(&str, &str)]) -> Work {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .join(format!("antt-holes-filled-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let work = Work(dir);
        work.write(projects);
        work
    }

    fn write(&self, texts: &[(&str, &str)]) {
        for (path, text) in texts {
            let path = self.0.join("project").join(path);
            std::fs::create_dir_all(path.parent().expect("it is in a folder")).expect("a folder");
            std::fs::write(path, text).expect("a file");
        }
    }

    /// `antt` with `args`, over the cache `cache`.
    fn antt(&self, cache: &str, args: &[&str]) -> Output {
        Command::new(common::antt_program())
            .current_dir(self.0.join("project"))
            .env("ANTT_CACHE_DIR", self.0.join(cache))
            .env_remove("ANTT_CACHE_DEBUG")
            .args(args)
            .output()
            .expect("antt runs")
    }

    /// A check of `third`: its exit status, its errors, sorted, and the numbers of its summary line.
    fn check(&self, cache: &str, flags: &[&str]) -> (Option<i32>, Vec<String>, common::LibSummary) {
        let out = self.antt(cache, &[&["check"], flags, &["third/src"]].concat());
        let printed = String::from_utf8_lossy(&out.stdout).into_owned()
            + &String::from_utf8_lossy(&out.stderr);
        // (`FILE.antt:LINE:COLUMN: KIND: …`)
        let is_an_error = |line: &&str| {
            (line.split_once(".antt:"))
                .is_some_and(|(_, rest)| rest.starts_with(|c: char| c.is_ascii_digit()))
        };
        let mut errors: Vec<String> = (printed.lines().filter(is_an_error))
            .map(str::to_string)
            .collect();
        errors.sort();
        let told = common::lib_summary(&printed, "third");
        (out.status.code(), errors, told)
    }

    /// The check without the flag over the cache `kept`, which must say what the same check into the empty cache `fresh` says: the exit
    /// status, the errors, and how many declarations are admitted and rejected. Returns the status and the numbers of the first.
    fn finishing_check(&self) -> (Option<i32>, common::LibSummary) {
        let (kept, fresh) = (self.check("kept", &[]), self.check("fresh", &[]));
        assert_eq!(
            (kept.0, &kept.1, kept.2.admitted, kept.2.rejected),
            (fresh.0, &fresh.1, fresh.2.admitted, fresh.2.rejected),
        );
        (kept.0, kept.2)
    }

    /// What `antt report` says of `third.Use`: the verdict, and the definitions that it lists as assumed.
    fn reported(&self, cache: &str, flags: &[&str]) -> (String, Vec<String>) {
        let out = self.antt(
            cache,
            &[&["report"], flags, &["third/src/Use.antt"]].concat(),
        );
        let doc: serde_json::Value =
            serde_json::from_slice(&out.stdout).expect("one JSON document");
        let assumed = doc["trust"]["assumed"].as_array().expect("a list");
        (
            doc["verdict"].as_str().expect("a verdict").to_string(),
            (assumed.iter())
                .map(|name| name.as_str().expect("a name").to_string())
                .collect(),
        )
    }

    /// The checked files that lie directly in the cache `cache`, each by its name. (The saved records lie in a folder of their own.)
    fn checked_files(&self, cache: &str) -> BTreeMap<String, Vec<u8>> {
        let is_checked_file = |path: &Path| {
            path.is_file() && path.extension().is_some_and(|suffix| suffix == "oantt")
        };
        (std::fs::read_dir(self.0.join(cache))
            .expect("the cache's folder")
            .flatten())
        .filter(|entry| is_checked_file(&entry.path()))
        .map(|entry| {
            (
                entry.file_name().to_string_lossy().into_owned(),
                std::fs::read(entry.path()).expect("a checked file"),
            )
        })
        .collect()
    }
}

impl Drop for Work {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The project with its two holes, checked under the flag into the cache `kept`.
fn begun(tag: &str, thm_holed: (&str, &str)) -> Work {
    let work = Work::new(tag, THREE);
    work.write(FIXED);
    work.write(&[CODE_HOLED, thm_holed]);
    assert_eq!(work.check("kept", &["--allow-holes"]).0, Some(0));
    work
}

/// Both of `third`'s modules come from the cache. Of the four that it reaches, the two that were edited are elaborated, and so is
/// `first.Proof`, which nothing reached while `second.Thm` had its hole.
const THIRD_TAKEN: common::LibSummary = common::LibSummary {
    modules: 2,
    loaded: 2,
    admitted: 1,
    rejected: 0,
    deps: 4,
    deps_loaded: 1,
};

#[test]
fn after_the_holes_are_filled_a_plain_check_takes_the_files_above_them() {
    let work = begun("taken", THM_HOLED);
    assert_eq!(
        work.reported("kept", &["--allow-holes"]),
        (
            "accepted:with-holes".to_string(),
            vec!["first.Code.hole".to_string(), "second.Thm.hole".to_string()]
        )
    );
    work.write(&[CODE, THM]);
    assert_eq!(work.finishing_check(), (Some(0), THIRD_TAKEN));
    assert_eq!(
        work.reported("kept", &[]),
        ("accepted".to_string(), Vec::new())
    );
    let (kept, fresh) = (work.checked_files("kept"), work.checked_files("fresh"));
    assert_eq!(fresh.len(), 6, "{:?}", fresh.keys());
    assert_eq!(kept, fresh);
}

/// `thm = ?` is the common shape of unfinished work. Such a theorem is no abstract definition, so what `third.Use` recorded of it differs
/// from the finished theorem.
#[test]
fn a_module_above_a_theorem_that_was_itself_a_hole_is_elaborated_again() {
    let bare = (
        "second/src/Thm.antt",
        "from second.Spec use Two, Good\n\npub thm : (t : Two) → Good t\nthm = ?\n",
    );
    let work = begun("bare", bare);
    work.write(&[CODE, THM]);
    let one_taken = common::LibSummary {
        loaded: 1,
        ..THIRD_TAKEN
    };
    assert_eq!(work.finishing_check(), (Some(0), one_taken));
}

#[test]
fn a_theorem_that_is_finished_at_another_type_is_refused_above() {
    let work = begun("type", THM_HOLED);
    let other = (
        "second/src/Thm.antt",
        "from second.Spec use Two, b, Good, good\nfrom first.Proof use helper\n\npub thm : (t : Two) → Good b\nthm t = helper good\n",
    );
    work.write(&[CODE, other]);
    let (status, told) = work.finishing_check();
    assert_eq!((status, told.admitted, told.rejected), (Some(1), 0, 1));
}

/// The hole lies under a body that `third.Use` can unfold: `k` is `unfoldable`, and its `unfolding` line names `g`. With `g` stuck, `k a` and
/// `k b` differ, so `rw` rewrites one place and `p` fits. Once `g` computes both are `a`, `rw` rewrites both, and `p` does not fit. So `third.Use`
/// passes over the hole and is refused over the finished text.
#[test]
fn a_reader_that_unfolds_the_filling_is_checked_against_it() {
    let work = Work::new("body", FIRST_AND_THIRD);
    let two = "pub data Two : Type 0 where\n  a : Two\n  b : Two\n\n";
    let k = "unfoldable pub k : Two → Two\nunfolding g\nk x = g x\n";
    let holed = format!("{two}pub hole : Two → Two\nhole = ?\n\ng : Two → Two\ng = hole\n\n{k}");
    let finished = format!("{two}g : Two → Two\ng x = a\n\n{k}");
    work.write(&[
        ("first/src/Lib.antt", "pub mod Code\n"),
        ("first/src/Code.antt", &holed),
        ("third/src/Lib.antt", "pub mod Use\n"),
        (
            "third/src/Use.antt",
            "from first.Code use Two, a, b, k\n\npub t : (e : Path Two (k b) b) (P : Two → Two → Type 0) → P b (k a) → P (k b) (k a)\nunfolding k\nt e P p = rw e p\n",
        ),
    ]);
    assert_eq!(work.check("kept", &["--allow-holes"]).0, Some(0));
    work.write(&[("first/src/Code.antt", &finished)]);
    let (status, told) = work.finishing_check();
    assert_eq!((status, told.admitted, told.rejected), (Some(1), 0, 1));
}
