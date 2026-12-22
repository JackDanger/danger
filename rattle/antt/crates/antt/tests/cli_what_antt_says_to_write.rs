// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt says to write is read where it is pasted, under the rule for how a path begins: a `use` line that a refusal advises, the path that the refusal
//! of a module at the top names, and what a note or a refusal prints. Through the built binary, over a project of two libraries: `c`, which depends on `store`, and `store`.
//! (The rule itself: tests/cli_how_a_path_begins.rs.)

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

const TOP: (&str, &str) = ("c/src/Top.antt", "pub data T : Type 0 where\n  t : T\n");

/// The project in a fresh folder, with the files `files` beside `store`'s own: each a path below the project's folder, and its text.
fn project_of(tag: &str, files: &[(&str, &str)]) -> PathBuf {
    let root = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!(
            "antt-test-says-to-write-{tag}-{}",
            common::unique()
        ));
    let own = [
        (
            "antt-project.json",
            r#"{"name": "c", "src": "c/src", "mounts": {"store": "store"}}"#,
        ),
        ("store/antt-project.json", r#"{"name": "store"}"#),
        ("store/src/Lib.antt", "pub mod X\n"),
        ("store/src/X.antt", "pub data S : Type 0 where\n  s : S\n"),
    ];
    for (file, text) in own.iter().chain(files) {
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().expect("in a folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
    }
    root
}

/// `antt ARGS PATH` in `root`: the exit code, and all that was printed.
fn antt_at(root: &Path, args: &[&str], path: &str) -> (Option<i32>, String) {
    let o = Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", "/nonexistent/antt-cli-says-to-write")
        .args(args)
        .arg(root.join(path))
        .output()
        .expect("antt runs");
    let said = format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    (o.status.code(), said)
}

/// `antt ARGS c/src/U.antt`.
fn antt(root: &Path, args: &[&str]) -> (Option<i32>, String) {
    antt_at(root, args, "c/src/U.antt")
}

/// `antt check --no-cache` of the library `c`.
fn check_c(root: &Path) -> (Option<i32>, String) {
    antt_at(root, &["check", "--no-cache"], "c/src")
}

/// A `use` line that a refusal advises reads as it is meant where it is pasted: whole, and behind `package.` exactly where the file's own scope covers its first name. Each kind of
/// cover, and the control with none.
#[test]
fn a_line_that_a_refusal_advises_is_read_where_it_is_pasted() {
    for (what, header, below, line) in [
        ("nothing", "from c.Top use T\n", "", "from c.Top use t"),
        (
            "a declaration",
            "from package.c.Top use T\n",
            "\nc : T → T\nc y = y\n",
            "from package.c.Top use t",
        ),
        (
            "a constructor",
            "from package.c.Top use T\n",
            "\ndata D : Type 0 where\n  c : D\n",
            "from package.c.Top use t",
        ),
        (
            "a name that a line brings",
            "from package.c.Top use T\nuse store.X as c\n",
            "",
            "from package.c.Top use t",
        ),
        (
            "a child",
            "mod c\nfrom package.c.Top use T\n",
            "",
            "from package.c.Top use t",
        ),
        (
            "a name that a glob brings",
            "mod kid\nfrom package.c.Top use T\nfrom kid use *\n",
            "",
            "from package.c.Top use t",
        ),
    ] {
        let told = |more: &str| {
            let text = format!("{header}{more}\nx : T\nx = t\n{below}");
            let root = project_of(
                "advice",
                &[
                    ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                    TOP,
                    ("c/src/U.antt", &text[..]),
                    ("c/src/U/c.antt", ""),
                    (
                        "c/src/U/kid.antt",
                        "pub data c : Type 0 where\n  only : c\n",
                    ),
                ],
            );
            let told = antt(&root, &["check", "--no-cache"]);
            let _ = std::fs::remove_dir_all(&root);
            told
        };
        let (code, said) = told("");
        assert_eq!(code, Some(1), "{what}: {said}");
        assert!(said.contains(&format!("add `{line}`")), "{what}: {said}");
        // (the list that is there is named by its path as the file writes it)
        let path = line.trim_start_matches("from ").trim_end_matches(" use t");
        assert!(
            said.contains(&format!("to a list of names from `{path}` that is there")),
            "{what}: {said}"
        );
        let (code, said) = told(&format!("{line}\n"));
        assert_eq!(code, Some(0), "{what}: {said}");
    }
    // (whole also where a line of the file names the module short)
    let told = |more: &str| {
        let pa = format!("pub mod kid\n\nfrom kid use K\n{more}\nx : K\nx = k\n");
        let root = project_of(
            "advice-child",
            &[
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/pa.antt", &pa[..]),
                ("c/src/pa/kid.antt", "pub data K : Type 0 where\n  k : K\n"),
            ],
        );
        let told = check_c(&root);
        let _ = std::fs::remove_dir_all(&root);
        told
    };
    let (code, said) = told("");
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("add `from c.pa.kid use k`"), "{said}");
    assert!(
        said.contains("to a list of names from `kid` that is there"),
        "{said}"
    );
    let (code, said) = told("from c.pa.kid use k\n");
    assert_eq!(code, Some(0), "{said}");
}

/// The refusal of a module at the top says how the module is written from the file: behind `package.` where the file's own scope covers the library's name. Pasted without the
/// word, the path would be refused there, or mean another module: under `mod c`, `c.Top` is `c.U.c.Top`.
#[test]
fn what_the_refusal_of_a_top_module_says_to_write_is_read_where_it_is_pasted() {
    for (what, header, below, path) in [
        ("nothing", "", "", "c.Top"),
        ("a child", "mod c\n", "", "package.c.Top"),
        (
            "a name that a line brings",
            "use store.X as c\n",
            "",
            "package.c.Top",
        ),
        ("a declaration", "", "\nc : T\nc = t\n", "package.c.Top"),
    ] {
        let told = |path: &str| {
            let text = format!("{header}from {path} use T, t\n\nx : T\nx = t\n{below}");
            let root = project_of(
                "top-pasted",
                &[
                    ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                    TOP,
                    ("c/src/U.antt", &text[..]),
                    // (another `Top`, with other names)
                    ("c/src/U/c.antt", "pub mod Top\n"),
                    ("c/src/U/c/Top.antt", ""),
                ],
            );
            let told = antt(&root, &["check", "--no-cache"]);
            let _ = std::fs::remove_dir_all(&root);
            told
        };
        let (code, said) = told("Top");
        assert_eq!(code, Some(1), "{what}: {said}");
        assert!(
            said.contains(&format!("From here it is `{path}`")),
            "{what}: {said}"
        );
        let (code, said) = told(path);
        assert_eq!(code, Some(0), "{what}: {said}");
    }
}

/// Where a variable hides a child, the note says how what it hides is written: by the child's whole path behind `package.`. Pasted, that is read.
#[test]
fn what_a_variable_hides_of_a_child_is_written_by_the_childs_whole_path() {
    let with = |body: &str| {
        let pa = format!("pub mod kid\n\nf : kid.K → kid.K\nf kid = {body}\n");
        let root = project_of(
            "hidden-child",
            &[
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/pa.antt", &pa[..]),
                ("c/src/pa/kid.antt", "pub data K : Type 0 where\n  k : K\n"),
            ],
        );
        let told = check_c(&root);
        let _ = std::fs::remove_dir_all(&root);
        told
    };
    let (code, said) = with("kid.k");
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("is written `package.c.pa.kid.k`"), "{said}");
    let (code, said) = with("package.c.pa.kid.k");
    assert_eq!(code, Some(0), "{said}");
}

/// An `open` line takes the name of a child module or of an import above it too, and what the refusal says to write is admitted.
#[test]
fn a_childs_or_an_imports_name_above_an_open_line() {
    let told = |brings: &str, uses: &str, name: &str| {
        let text = format!(
            "pub mod Top\n{brings}\n\nrecord R : Type 1 where\n  a : Type 0\n\nabbrev r : R\nr = record {{ a = Unit {{0}} }}\n\nabbrev x : Type 0\nx = {uses}\n\nopen r use a as {name}\n"
        );
        let root = project_of("above-open", &[("c/src/Lib.antt", &text[..]), TOP]);
        let told = check_c(&root);
        let _ = std::fs::remove_dir_all(&root);
        told
    };
    let (code, said) = told("", "Top.T", "Top");
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("is written `package.c.Top.T`"), "{said}");
    assert_eq!(told("", "package.c.Top.T", "Top").0, Some(0));
    let (code, said) = told("from store.X use S", "S", "S");
    assert_eq!(code, Some(1), "{said}");
    assert!(
        said.contains("write `S as …` on that line in place of `S`"),
        "{said}"
    );
    assert_eq!(told("from store.X use S as S2", "S2", "S").0, Some(0));
}

/// A tactic of the prelude hides a library of its name, as any name of the prelude does. A goal writes the library's names behind `package.`, and the bare path is told so.
#[test]
fn a_goal_keeps_clear_of_a_tactic_that_hides_a_library() {
    const A: &str = "pub data N : Type 0 where\n  z : N\n\npub y : N\ny = z\n\npub data E (a : N) : Type 0 where\n  r : E a\n\npub l : E y\nl = r\n";
    for library in ["search", "V"] {
        let uses = format!(
            "from {library}.A use N, E, l\n\na : N → N\na y = let h = l in ?\n\nb : N\nb = {library}.A.y\n"
        );
        let project = format!(r#"{{"name": "{library}", "src": "c/src"}}"#);
        let files = [
            ("antt-project.json", &project[..]),
            ("c/src/Lib.antt", "mod A\nmod U\n"),
            ("c/src/A.antt", A),
            ("c/src/U.antt", &uses[..]),
        ];
        let root = project_of("tactic", &files);
        let (_, said) = antt(&root, &["check", "--no-cache"]);
        let _ = std::fs::remove_dir_all(&root);
        let whole = format!("package.{library}.A.y");
        assert!(said.contains(&format!("h ≔ l : E {whole}")), "{said}");
        assert!(said.contains(&format!("is written `{whole}`")), "{said}");
    }
}

/// `antt type` and `antt nf` write such a library's names as a goal does. A library that nothing hides has its names with no word before them.
#[test]
fn a_type_and_a_normal_form_keep_clear_of_a_tactic_that_hides_a_library() {
    const A: &str = "pub data N : Type 0 where\n  z : N\n  s : N\n\npub y : N\ny = z\n\npub data E (a : N) : Type 0 where\n  r : E a\n\npub l : E y\nl = r\n";
    for (library, before) in [("search", "package."), ("V", "package."), ("plain", "")] {
        let whole = format!("package.{library}.A.y");
        let uses = format!(
            "from {library}.A use N, E, l\n\nk : E {whole}\nk = l\n\nabbrev n : N\nn = {whole}\n"
        );
        let project = format!(r#"{{"name": "{library}", "src": "c/src"}}"#);
        let files = [
            ("antt-project.json", &project[..]),
            ("c/src/Lib.antt", "mod A\nmod U\n"),
            ("c/src/A.antt", A),
            ("c/src/U.antt", &uses[..]),
        ];
        let root = project_of("tactic-type", &files);
        let asked = |command: &str, name: &str| {
            let o = Command::new(common::antt_program())
                .args([command, "--no-cache"])
                .arg(root.join("c/src/U.antt"))
                .arg(name)
                .output()
                .expect("antt runs");
            String::from_utf8_lossy(&o.stdout).trim().to_string()
        };
        let (ty, nf) = (asked("type", "k"), asked("nf", "n"));
        let _ = std::fs::remove_dir_all(&root);
        assert_eq!(ty, format!("E {before}{library}.A.y"));
        assert_eq!(nf, format!("{before}{library}.A.z"));
    }
}

/// The line under a goal follows what a module of the header passes on, a native name too, over a cache as in a fresh run. A file that prints nothing is not opened for such an edit.
#[test]
fn the_line_under_a_goal_follows_what_the_header_passes_on() {
    let face = |names: &str| {
        format!(
            "pub from Prim.Native.Nat use {names}\nuse Prim.Native.Nat as N\n\nabbrev pub G : Type 0\nG = N.◌≤◌ 1 2\n"
        )
    };
    let files = [
        ("c/src/Lib.antt", "mod Face\nmod App\nmod Quiet\n"),
        (
            "c/src/App.antt",
            "from c.Face use G\n\nf : G → G\nf g = ?\n",
        ),
        (
            "c/src/Quiet.antt",
            "from c.Face use G\n\nq : G → G\nq g = g\n",
        ),
    ];
    let root = project_of("passed-on", &files);
    for (names, line) in [
        ("ℕ", "from Prim.Native.Nat use ◌≤◌"),
        ("ℕ, ◌≤◌", "from c.Face use ◌≤◌"),
        ("ℕ", "from Prim.Native.Nat use ◌≤◌"),
    ] {
        let is_warm = root.join("cache").exists();
        std::fs::write(root.join("c/src/Face.antt"), face(names)).expect("a file");
        let said = |path: &str| {
            let o = Command::new(common::antt_program())
                .env("ANTT_CACHE_DIR", root.join("cache"))
                .env("ANTT_CACHE_DEBUG", "1")
                .args(["check", "--allow-holes", "--allow-native-ext", "nat"])
                .arg(root.join(path))
                .output()
                .expect("antt runs");
            String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned()
        };
        let (said, goal) = (said("c/src"), said("c/src/App.antt"));
        assert!(goal.contains(line), "{names}: {goal}");
        let made_again = |it: &str| it.contains("c.Quiet") && it.contains("elaborating");
        assert_eq!(said.lines().any(made_again), !is_warm, "{names}: {said}");
    }
    let _ = std::fs::remove_dir_all(&root);
}

/// Projections right behind an operator's last part are told their parentheses, with all the projections after them.
#[test]
fn projections_behind_an_operator_are_told_their_parentheses() {
    let told = |term: &str| {
        let text = format!(
            "⟨◌⟩ : Unit {{0}} → (Unit {{0}} × Unit {{0}}) × Unit {{0}}\n⟨ a ⟩ = ((a, a), a)\n\nx : Unit {{0}}\nx = {term}\n"
        );
        let root = project_of("operator", &[("c/src/Lib.antt", &text[..])]);
        let told = check_c(&root);
        let _ = std::fs::remove_dir_all(&root);
        told
    };
    let said = told("⟨ tt ⟩.0.1").1;
    assert!(said.contains("in parentheses: `(… ⟩).0.1`"), "{said}");
    assert_eq!(told("(⟨ tt ⟩).0.1").0, Some(0));
}

/// Where a child of the module hides a library, antt writes the library's names behind `package.`, so that what it prints reads back. The root's text never writes the type
/// that the refusal prints: `mk` has it from another module. Without the child the same type is printed with no word before it.
#[test]
fn a_print_keeps_clear_of_a_child_that_hides_a_library() {
    const TY: (&str, &str) = (
        "c/src/Ty.antt",
        "from store.X use S, s\n\npub mk : S\nmk = s\n",
    );
    const OWN: (&str, &str) = (
        "c/src/store.antt",
        "pub data Own : Type 0 where\n  own : Own\n",
    );
    let told = |tag: &str, files: &[(&str, &str)]| {
        let root = project_of(tag, files);
        let told = check_c(&root);
        let _ = std::fs::remove_dir_all(&root);
        told
    };
    let wrong = "from Ty use mk\n\nx : Type 0\nx = mk\n";
    let covered = format!("pub mod store\npub mod Ty\n\n{wrong}");
    let (code, said) = told("print", &[("c/src/Lib.antt", &covered[..]), OWN, TY]);
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("from package.store.X use S"), "{said}");
    // (the control)
    let plain = format!("pub mod Ty\n\n{wrong}");
    let (code, said) = told("print-plain", &[("c/src/Lib.antt", &plain[..]), TY]);
    assert_eq!(code, Some(1), "{said}");
    assert!(
        said.contains("from store.X use S") && !said.contains("package."),
        "{said}"
    );
    // what was printed is read where it is pasted
    let pasted = "pub mod store\npub mod Ty\n\nfrom Ty use mk\n\nx : package.store.X.S\nx = mk\n";
    let (code, said) = told("print-pasted", &[("c/src/Lib.antt", pasted), OWN, TY]);
    assert_eq!(code, Some(0), "{said}");
}

/// A name that no line leads to is looked for in the library's dependencies. Each line that is told names the item's module, or else the shortest path that the file can write, and passes where it is pasted.
#[test]
fn a_missing_name_is_told_the_modules_that_have_it() {
    let unit = |mark: &str, name: &str| format!("{mark}{name} : Unit {{0}}\n{name} = tt\n\n");
    let face = format!(
        "mod Deep\nmod Walled\npub from Deep use pick-one\npub use Deep.Shown\n\ninfixl 5 ◌⊕◌\npub ◌⊕◌ : Unit {{0}} → Unit {{0}} → Unit {{0}}\na ⊕ b = a\n\n{}{}",
        unit("", "kept") + &unit("pub ", "many"),
        "pub record R : Type 0 where\n  pub size : Unit {0}\n",
    );
    let deep = format!("pub mod Shown\n\n{}", unit("pub ", "pick-one"));
    let (many, near) = (unit("pub ", "many"), unit("pub ", "mane"));
    let over_x = format!("from store.X use S\n\n{many}abbrev T : Type 0\nT = S\n");
    let files = [
        ("c/src/Lib.antt", "pub mod U\npub mod Beside\n"),
        ("c/src/Beside.antt", &unit("pub ", "beside")),
        ("c/src/U/K.antt", &unit("pub ", "store")),
        (
            "store/src/Lib.antt",
            "pub mod X\npub mod Face\npub mod A\npub mod B\npub mod OverX\npub mod Near\n",
        ),
        ("store/src/Face.antt", &face),
        ("store/src/Face/Deep.antt", &deep),
        ("store/src/Face/Deep/Shown.antt", &unit("pub ", "shown")),
        ("store/src/Face/Walled.antt", &unit("pub ", "walled")),
        ("store/src/A.antt", &many),
        ("store/src/B.antt", &many),
        ("store/src/OverX.antt", &over_x),
        ("store/src/Near.antt", &near),
    ];
    let pick = ["from store.Face use pick-one"];
    let [a, b] = ["from store.A use many", "from store.B use many"];
    let declares = |name: &str| format!("\n{}", unit("", name));
    let rows: &[(&str, &str, &str, &[&str], &str)] = &[
        ("", "pick-one", "", &pick, "pick-one"),
        ("", "pickOne", "", &pick, "pick-one"),
        (
            "",
            "Face.pick_one",
            "",
            &["use store.Face"],
            "Face.pick-one",
        ),
        ("", "tt ⊕ tt", "", &["from store.Face use ◌⊕◌"], "tt ⊕ tt"),
        (
            "",
            "shown",
            "",
            &["from store.Face.Shown use shown"],
            "shown",
        ),
        (
            "mod K\nfrom K use *\n",
            "pick-one",
            "",
            &["from package.store.Face use pick-one"],
            "pick-one",
        ),
        (
            "",
            "pick-one",
            &declares("store"),
            &["from package.store.Face use pick-one"],
            "pick-one",
        ),
        // (three at most; shared imports first; a near name out of scope follows, and one in scope stands alone)
        ("", "many", "", &[a, b, "from store.Face use many"], "many"),
        (
            "use store.X\n",
            "many",
            "",
            &["from store.OverX use many", a, b],
            "many",
        ),
        (
            "use store.Near\n",
            "many",
            "",
            &[a, b, "from store.Face use many", "from store.Near use mane"],
            "",
        ),
        ("from store.Near use mane\n", "many", "", &[], ""),
        // (private, out of reach, a field, of the file's library, one letter, the file's own names, another module's)
        ("", "kept", "", &[], ""),
        ("", "walled", "", &[], ""),
        ("", "size", "", &[], ""),
        ("", "beside", "", &[], ""),
        ("", "s", "", &[], ""),
        (
            "",
            "pick-one",
            "\nf : Unit {0} → Unit {0}\nf pick-one = tt\n",
            &[],
            "",
        ),
        ("", "pickOne", &declares("pick-one"), &[], ""),
        (
            "",
            "many",
            "\nrecord Q : Type 0 where\n  many : Unit {0}\n",
            &[],
            "",
        ),
        ("", "X.pick-one", "", &[], ""),
    ];
    for (header, term, below, lines, mended) in rows {
        let told = |path: &str, line: &str, term: &str| {
            let text = format!("{header}{line}\nx : Unit {{0}}\nx = {term}\n{below}");
            let all = Vec::from_iter(files.iter().copied().chain([("c/src/U.antt", &*text)]));
            let root = project_of("homes", &all);
            let told = antt_at(&root, &["check", "--no-cache"], path);
            let _ = std::fs::remove_dir_all(&root);
            told
        };
        for path in ["c/src/U.antt", "c/src"] {
            let (code, said) = told(path, "", term);
            let refusal = said.split("warning").next().expect("words");
            let told = Vec::from_iter(
                (refusal.split('`')).filter(|it| it.starts_with("use ") || it.starts_with("from ")),
            );
            assert_eq!((code, &told[..]), (Some(1), *lines), "{said}");
            let respelled = !mended.is_empty() && term != mended;
            assert_eq!(said.contains("write that"), respelled, "{said}");
        }
        for line in lines.iter().filter(|_| !mended.is_empty()) {
            let (code, said) = told("c/src/U.antt", line, mended);
            assert_eq!(code, Some(0), "{line}: {said}");
        }
    }
}

/// A tactic that nests too deep in an `abbrev` advises to shut it only in the text's own library.
#[test]
fn another_librarys_abbrev_is_not_to_be_shut() {
    let count = "from Prim.Native.Nat use ℕ, zero, suc\n\nabbrev pub count : ℕ → ℕ\ncount zero = zero\ncount (suc n) = suc (count n)\n";
    for (from, advised) in [("c.Top", true), ("store.X", false)] {
        let text = format!(
            "from Prim.Native.Nat use ℕ, ◌<◌\nfrom Prim.Native.Nat.Arith use arith\nfrom {from} use count\n\nx : (l : ℕ) → count 50000000 < l → 2 < l\nx l h = omega\n"
        );
        let files = [
            ("c/src/Lib.antt", "mod Top\nmod U\n"),
            ("c/src/Top.antt", count),
            ("store/src/X.antt", count),
            ("c/src/U.antt", &*text),
        ];
        let root = project_of("abroad", &files);
        let (_, said) = antt(&root, &["check", "--no-cache", "--allow-native-ext", "nat"]);
        let _ = std::fs::remove_dir_all(&root);
        assert!(said.contains("nests too deep, in `count`"), "{said}");
        assert_eq!(said.contains("take `abbrev` off"), advised, "{said}");
    }
}

/// One check tells every name that a refused declaration misses, each once in a file, and where a name is that a line asks of the wrong module.
#[test]
fn all_the_missing_names_are_told_at_once() {
    let unit = |name: &str| format!("pub {name} : Unit {{0}}\n{name} = tt\n\n");
    let has = unit("one") + &unit("two") + &unit("three");
    let uses = "from store.Has use three\n\npub four : Unit {0}\nfour = three\n";
    let text = "f : (x : Unit {0}) → Id _ one x → Id _ two x\nf x p = rw (← two) at p (λ ⟦◌⟧. {! four !} below ⟦ nowhere ⟧)\n\ng : Id _ three two\ng = refl\n\nbelow : Unit {0}\nbelow = tt\n";
    let told = |text: &str| {
        let files = [
            ("c/src/Lib.antt", text),
            ("store/src/Lib.antt", "pub mod Has\npub mod Uses\n"),
            ("store/src/Has.antt", &*has),
            ("store/src/Uses.antt", uses),
        ];
        let root = project_of("all-missing", &files);
        let said = check_c(&root).1;
        let _ = std::fs::remove_dir_all(&root);
        said
    };
    let said = told(text);
    let missed = said
        .lines()
        .filter_map(|it| it.split_once("` is not in scope"));
    let missed = Vec::from_iter(missed.filter_map(|it| it.0.rsplit('`').next()));
    assert_eq!(missed, ["one", "two", "nowhere", "three"], "{said}");
    for name in ["one", "two", "three"] {
        assert!(
            said.contains(&format!("add `from store.Has use {name}`")),
            "{said}"
        );
    }
    let foreign = told("f : Unit {0}\nf = by exact one\n");
    assert_eq!(foreign.matches("not in scope").count(), 1, "{foreign}");
    let bound = told(
        "f : {AA : Type 0} → AA → AA\nf foo = nope AA (unfold foo in foo)\n\nmutual\n  g : Unit {0}\n  g = nope2\n\n  h : Unit {0}\n  h = nope3\n",
    );
    assert_eq!(bound.matches("not in scope").count(), 2, "{bound}");
    let wrong = told("from store.Uses use three\n");
    assert!(
        wrong.contains("off this line and add `from store.Has use three`"),
        "{wrong}"
    );
}

/// A name of a named block, alone or behind the block's, is told a line that serves.
#[test]
fn a_name_of_a_block_is_told_its_module() {
    let told = |line: &str, name: &str| {
        let text = format!("{line}\nx : Unit {{0}}\nx = {name}\n");
        let has = "pub mod Box where\n  pub one : Unit {0}\n  one = tt\n";
        let files = [
            ("c/src/Lib.antt", &*text),
            ("store/src/Lib.antt", "pub mod Has\npub mod Front\n"),
            ("store/src/Has.antt", has),
            ("store/src/Front.antt", "pub from store.Has.Box use one\n"),
        ];
        let root = project_of("of-a-block", &files);
        let said = check_c(&root);
        let _ = std::fs::remove_dir_all(&root);
        said
    };
    for (name, line) in [
        ("Box.one", "use store.Has.Box"),
        ("one", "from store.Has use Box.one"),
    ] {
        let said = told("", name).1;
        assert!(said.contains(&format!("`{name}`, add `{line}`")), "{said}");
        assert_eq!(told(line, name).0, Some(0));
    }
}

/// The module that declares a name is told before one that passes it on, and for a name that the asked module only brings in for itself.
#[test]
fn the_module_that_declares_a_name_is_told() {
    let unit = |name: &str| format!("pub {name} : Unit {{0}}\n{name} = tt\n\n");
    let keeps = "from store.All use shown, shut\nfrom store.All use shown as other\n\nown : Id _ shown shut → Unit {0}\nown _ = other\n";
    let told = |at: &str, text: &str| {
        let files = [
            ("c/src/Lib.antt", ""),
            (
                "store/src/Lib.antt",
                "pub mod All\npub mod Keeps\npub mod In\n",
            ),
            (
                "store/src/All.antt",
                "pub mod Open\nmod Shut\npub from Open use shown\npub from Shut use shut\n",
            ),
            ("store/src/All/Open.antt", &unit("shown")),
            ("store/src/All/Shut.antt", &unit("shut")),
            ("store/src/Keeps.antt", keeps),
            ("store/src/In.antt", ""),
        ];
        let all = Vec::from_iter(
            files
                .into_iter()
                .filter(|it| it.0 != at)
                .chain([(at, text)]),
        );
        let root = project_of("declares", &all);
        let said = antt_at(&root, &["check", "--no-cache"], at).1;
        let _ = std::fs::remove_dir_all(&root);
        let lines = said
            .split('`')
            .filter(|it| it.starts_with("from store.All"));
        Vec::from_iter(lines.map(str::to_string))
    };
    let (c, within) = ("c/src/Lib.antt", "store/src/In.antt");
    let term = |it: &str| format!("use store.Keeps\n\nx : Unit {{0}}\nx = {it}\n");
    let open = "from store.All.Open use shown";
    for (at, text, lines) in [
        (c, term("shown"), &[open][..]),
        (c, term("shut"), &["from store.All use shut"]),
        (c, term("Keeps.shown"), &[open]),
        (c, term("Keeps.own"), &[]),
        (c, term("(λ (shown : Unit {0}). Keeps.shown) tt"), &[]),
        (within, term("Keeps.other"), &[open]),
        (within, "from store.Keeps use shown\n".into(), &[open]),
        (
            within,
            "from store.Keeps use other\n".into(),
            &["from store.All.Open use shown as other"],
        ),
        (
            c,
            "from store.Keeps use shown as x\n".into(),
            &["from store.All.Open use shown as x"],
        ),
        (
            c,
            "from store.Keeps use shut\n".into(),
            &["from store.All use shut"],
        ),
    ] {
        assert_eq!(told(at, &text), lines, "{text}");
    }
}

#[test]
fn a_built_in_module_that_declares_a_name_is_told() {
    let keeps = "from Prim.Axiom use Lem\n\npub l : Type 1\nl = Lem {0}\n";
    let files = [
        ("c/src/Lib.antt", "from store.X use Lem\n"),
        ("store/src/X.antt", keeps),
    ];
    let root = project_of("built-in", &files);
    let said = check_c(&root).1;
    let _ = std::fs::remove_dir_all(&root);
    assert!(said.contains("add `from Prim.Axiom use Lem`"), "{said}");
}

/// `--no-advice` gives the same refusals at the same places, without what further runs add, and leaves the file's records alone.
#[test]
fn no_advice_drops_words_alone() {
    let text = "from store.X use S, s\n\nf : S → S\nf x = x\n\nt : Id S (f s) s\nt = refl\n\nu : S\nu = tt\n\nv : S\nv = three\n\nw : (P Q : Type 0) → (Q → P) → P\nw P Q h = search\n";
    let has = "pub three : Unit {0}\nthree = tt\n";
    let files = [
        ("c/src/Lib.antt", text),
        ("store/src/Lib.antt", "pub mod X\npub mod Has\n"),
        ("store/src/Has.antt", has),
    ];
    let root = project_of("no-advice", &files);
    let run = |args: &[&str], path: &str| {
        let mut antt = Command::new(common::antt_program());
        antt.env("ANTT_CACHE_DIR", root.join("cache"));
        let o = antt.args(args).arg(root.join(path)).output().expect("runs");
        let said = [o.stdout, o.stderr].concat();
        (o.status.code(), String::from_utf8(said).expect("text"))
    };
    let places = |said: &str| {
        let heads = said
            .lines()
            .filter(|it| !it.contains(": note: ") && !it.contains("cache"));
        let heads = heads.filter_map(|it| Some(it.split_once("Lib.antt:")?.1));
        Vec::from_iter(heads.map(|it| it.splitn(4, ':').take(3).collect::<String>()))
    };
    let advice = ["unfolding f", "store.Has", "These fit the goal"];
    let (code, short) = run(&["check", "--no-advice"], "c/src/Lib.antt");
    let (again, whole) = run(&["check"], "c/src/Lib.antt");
    assert_eq!((code, places(&short)), (again, places(&whole)));
    assert!(advice.iter().all(|it| whole.contains(it)), "{whole}");
    assert!(!advice.iter().any(|it| short.contains(it)), "{short}");
    assert!(!short.contains("No hypothesis fits"), "{short}");
    assert_eq!(run(&["report", "--no-advice"], "c/src/Lib.antt").0, code);
    let words = |said: &str| said.split("declaration(s)").next().map(str::to_string);
    assert_eq!(words(&run(&["check"], "c/src/Lib.antt").1), words(&whole));
    assert_eq!(run(&["check", "--no-advice"], "c/src").0, Some(2));
    let _ = std::fs::remove_dir_all(&root);
}
