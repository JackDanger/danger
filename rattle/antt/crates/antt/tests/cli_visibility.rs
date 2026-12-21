// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Who can name what, through the real file system, the built binary and the cache (docs/packaging.md §1, §2.2, §4.3a):
//! what the in-process tests (`antt-elab`'s `tests/visibility.rs`) do not reach. A verdict rests on
//! the `mod` lines above the modules that a file names, which are no part of any cached file: they are read in every
//! run.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

/// A project of one library `l` in a fresh folder, with a cache directory of its own beside it.
struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str, files: &[(&str, &str)]) -> Scratch {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .join(format!("antt-cli-visibility-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let it = Scratch(dir);
        it.write("antt-project.json", r#"{"name": "l"}"#);
        for (file, text) in files {
            it.write(&format!("src/{file}"), text);
        }
        it
    }

    fn write(&self, file: &str, text: &str) {
        let path = self.0.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder is made");
        std::fs::write(path, text).expect("a file is written");
    }

    /// `antt <args> <path>`: the exit status, and what it printed on both streams.
    fn antt(&self, args: &[&str], path: &str) -> (Option<i32>, String) {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .args(args)
            .arg(self.0.join(path))
            .output()
            .expect("antt runs");
        let said = [out.stdout, out.stderr].map(|s| String::from_utf8_lossy(&s).into_owned());
        (out.status.code(), said.concat())
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(Path::new(&self.0));
    }
}

const T: &str = "pub data T : Type 0 where\n  t : T\n";

/// A row that denotes a built-in module is read back from the cache.
#[test]
fn a_built_in_module_passed_on_is_read_back() {
    let s = Scratch::new(
        "built-in",
        &[
            ("Lib.antt", "pub mod A\npub mod B\n"),
            ("A.antt", "pub use Prim.Axiom\npub x : Type 1\nx = Type 0\n"),
            (
                "B.antt",
                "from l.A use x, Axiom.Lem\nuse l.A\ny : Type 1\ny = x\nz : Type 1\nz = A.Axiom.Lem {0}\n",
            ),
        ],
    );
    let (code, said) = s.antt(&["check", "-j", "4", "--no-cache"], "");
    assert_eq!(code, Some(0), "{said}");
    for run in ["cold", "warm", "warm again"] {
        let (code, said) = s.antt(&["check"], "");
        assert_eq!(code, Some(0), "{run}: {said}");
        assert_eq!(
            said.contains("3 unchanged, loaded from the cache"),
            run != "cold",
            "{run}: {said}"
        );
    }
}

/// The cache holds nothing about the tree. A `pub mod` line that loses its `pub`, and a `mod` line that goes, are seen by a
/// warm run, though the texts of those who are then refused have not moved.
#[test]
fn a_warm_run_reads_the_tree_anew() {
    let files = [
        ("Lib.antt", "pub mod A\npub mod User\n"),
        ("A.antt", "pub mod In\npub mod Face\n"),
        ("A/In.antt", T),
        ("A/Face.antt", "pub use l.A.In as I\n"),
        (
            "User.antt",
            "from l.A.In use T\nfrom l.A.Face.I use t\nx : T\nx = t\n",
        ),
    ];
    let s = Scratch::new("tree", &files);
    for _ in 0..2 {
        let (code, said) = s.antt(&["check"], "");
        assert_eq!(code, Some(0), "{said}");
    }
    // `In` becomes private to `l.A`: the outsider cannot name it, and the sibling cannot pass it on
    s.write("src/A.antt", "mod In\npub mod Face\n");
    let (code, said) = s.antt(&["check"], "");
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("is private to `l.A` and the modules below it: to be named from `l.User` it wants `pub mod In` in `l.A`"), "{said}");
    assert!(said.contains("module `l.A.In` is private to `l.A` and the modules below it, so `pub use` cannot pass it on"), "{said}");
    // the line goes: the file is no module
    s.write("src/A.antt", "pub mod Face\n");
    let (code, said) = s.antt(&["check"], "");
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("In.antt: no `mod` line names this file, so it is no module: add `mod In` (or `pub mod In`) to the header of module `l.A`"), "{said}");
    // and by itself it is not checked
    let (code, said) = s.antt(&["check"], "src/A/In.antt");
    assert_eq!(code, Some(2), "{said}");
    assert!(said.contains("no `mod` line names this file"), "{said}");
    // all is well again as it was
    s.write("src/A.antt", files[1].1);
    let (code, said) = s.antt(&["check"], "");
    assert_eq!(code, Some(0), "{said}");
}

/// A type that is named like its module is not passed on by the parent. Each refusal on the way says what serves.
#[test]
fn a_type_named_like_a_child_module_is_told_what_serves() {
    let files = [
        ("Lib.antt", "mod A\nmod User\n"),
        ("A.antt", "mod T\npub from T use *\n"),
        ("A/T.antt", T),
        ("User.antt", "from l.A use T\nx : T → T\nx y = y\n"),
    ];
    let s = Scratch::new("namesake", &files);
    for (parent, says) in [
        (files[1].1, "a glob leaves it out. Rename the child"),
        ("mod T\npub from T use T\n", "or rename the child module"),
        ("pub mod T\n", "in the module, `from l.A.T use T`"),
    ] {
        s.write("src/A.antt", parent);
        let (code, said) = s.antt(&["check"], "");
        assert!(code == Some(1) && said.contains(says), "{said}");
    }
    s.write("src/User.antt", "from l.A.T use T\nx : T → T\nx y = y\n");
    assert_eq!(s.antt(&["check"], "").0, Some(0));
    // (a child named like a word that has a hint is told as a module)
    s.write("src/A.antt", "mod arith\nx : Type 1\nx = arith\n");
    s.write("src/A/arith.antt", "");
    let (_, said) = s.antt(&["check"], "src/A.antt");
    assert!(
        said.contains("module") && !said.contains("Nat.Arith"),
        "{said}"
    );
}

/// A private name added to a module makes no outsider stale; a `pub` one does not either unless it is read.
#[test]
fn a_new_private_name_leaves_outsiders_as_they_are() {
    let s = Scratch::new(
        "private-row",
        &[
            ("Lib.antt", "pub mod A\npub mod B\n"),
            ("A.antt", T),
            ("B.antt", "from l.A use T, t\nx : T\nx = t\n"),
        ],
    );
    assert_eq!(s.antt(&["check"], "").0, Some(0));
    s.write("src/A.antt", &format!("{T}\nhelper : T\nhelper = t\n"));
    let (code, said) = s.antt(&["check"], "");
    assert_eq!(code, Some(0), "{said}");
    assert!(said.contains("B.antt: 1 declaration(s) admitted (unchanged since it was last checked, and nothing that it uses has changed; its cached file was not opened"), "{said}");
}

/// The inner `search` finds its proof inside a try that is dropped, and nothing of it is printed. So `M` takes the same steps whether or not a path leads to `h`, and it stands when
/// `A` makes `Hid` public.
#[test]
fn a_dropped_try_does_not_ask_what_it_could_name() {
    let a = "mod Hid\nfrom l.E use B, P, R, r\nfrom l.A.Hid use h\nabbrev pub T : B → Type 0\nT x = P (h x)\npub w : (x : B) → T x → R\nw x y = r\n";
    let s = Scratch::new(
        "dropped-try",
        &[
            ("Lib.antt", "pub mod E\npub mod A\npub mod M\n"),
            (
                "E.antt",
                "pub data B : Type 0 where\n  b : B\npub data P (x : B) : Type 0 where\n  p : P x\npub data Q : Type 0 where\n  q : Q\npub data R : Type 0 where\n  r : R\npub mk : (x : B) → P x\nmk x = p\npub other : Q\nother = q\n",
            ),
            ("A.antt", a),
            ("A/Hid.antt", "from l.E use B\npub h : B → B\nh x = x\n"),
            (
                "M.antt",
                "from l.E use B, Q, mk, other\nfrom l.A use w\nabbrev pub t : B → Q\nt x = first_of (search (w x (search (mk))), search (other))\n",
            ),
        ],
    );
    let steps = || {
        let said = s.antt(&["report", "--no-cache"], "src/M.antt").1;
        let mut all = serde_json::Deserializer::from_str(&said).into_iter::<serde_json::Value>();
        let report = all.next().expect("a report").expect("JSON");
        report["declarations"][0]["steps"]["elaboration"].as_u64()
    };
    assert_eq!(s.antt(&["check"], "").0, Some(0));
    let before = steps();
    s.write("src/A.antt", &format!("pub {a}"));
    assert!(before.is_some() && before == steps());
    let (code, said) = s.antt(&["check"], "");
    assert_eq!(code, Some(0), "{said}");
    let m = said
        .lines()
        .find(|line| line.contains("M.antt: 1 declaration"));
    assert!(m.expect("a line").contains("unchanged"), "{said}");
}

/// Which beginning of a `use` path is the module goes by the `mod` lines.
#[test]
fn a_path_begins_with_the_longest_module_that_the_mod_lines_give() {
    let s = Scratch::new(
        "begins",
        &[
            ("Lib.antt", "pub mod A\npub mod B\n"),
            ("A.antt", &format!("pub mod In\n{T}")),
            ("A/In.antt", T),
            ("B.antt", "from l.A.In use T\n"),
        ],
    );
    // (`In` is a module by its `mod` line, so the path begins with `l.A.In`)
    let (code, said) = s.antt(&["check"], "src/B.antt");
    assert_eq!(code, Some(0), "{said}");
    s.write("src/B.antt", "from l.A.Gone use x\n");
    // (`Gone` is no module, so that path begins with `l.A`: that `l.A` has no such name is the check's to say)
    let (code, said) = s.antt(&["check"], "src/B.antt");
    assert_eq!(code, Some(1), "{said}");
    assert!(
        said.contains("module `l.A` has no `Gone` that can be named from here"),
        "{said}"
    );
}
