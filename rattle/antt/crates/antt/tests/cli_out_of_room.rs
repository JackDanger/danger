// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The verdicts at a limit through the command line (docs/elaborator/s5-metavariables.md §5.7): a refusal at a
//! limit (here the term arena, the stack and the step limit) is no rejection. `antt check` says so in a line of
//! its own and exits 3, and `antt report` gives the verdict (`out-of-memory`, `out-of-stack`, `step-limit`) and
//! names the limit.

mod common;

use std::process::Command;

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";

const UP: &str = "abbrev up : ℕ → ℕ\nup n = suc n\n";

/// A fresh directory, removed on drop.
struct Dir(std::path::PathBuf);

impl Dir {
    fn new(tag: &str) -> Dir {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-out-of-room-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("a directory");
        common::scratch_project(&dir);
        Dir(dir)
    }

    fn antt(&self, args: &[&str]) -> (Option<i32>, String, String) {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .expect("antt runs");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The verdict of `antt report`'s JSON, and the `limit` of each error in it.
fn verdict_and_limits(json: &str) -> (String, Vec<String>) {
    let after = |line: &str| line.split('"').nth(3).unwrap_or_default().to_string();
    let field = |name: &str| {
        let key = format!("\"{name}\":");
        (json.lines().filter(|l| l.trim_start().starts_with(&key)))
            .map(after)
            .collect::<Vec<_>>()
    };
    (field("verdict").pop().unwrap_or_default(), field("limit"))
}

/// A module that only waits on one that could not be checked does not make a directory's check a
/// rejection; beside a module with an error of the user's it is one.
#[test]
fn a_directory_in_which_one_module_waits_on_another_that_could_not_be_checked() {
    let dir = Dir::new("waits");
    std::fs::create_dir_all(dir.0.join("src")).expect("a directory");
    let project = r#"{"name": "l"}"#;
    common::write(dir.0.join("antt-project.json"), project).expect("a file");
    // (deep enough for the elaborator's recursion to meet the stack, not for the parser's)
    let (open, close) = ("up (".repeat(400_000), ")".repeat(400_000));
    let a = format!("{NAT}{UP}abbrev pub big : ℕ\nbig = {open}zero{close}\n");
    common::write(dir.0.join("src/A.antt"), a).expect("a file");
    let b = "from l.A use ℕ, big\n\nabbrev pub uses : ℕ\nuses = big\n";
    common::write(dir.0.join("src/B.antt"), b).expect("a file");
    for jobs in ["1", "2"] {
        let (code, out, err) = dir.antt(&["check", "--no-cache", "-j", jobs, "."]);
        assert_eq!(code, Some(3), "-j {jobs}: {out}\n{err}");
    }
    let (code, out, err) = dir.antt(&["check", "--no-cache", "src/B.antt"]);
    assert_eq!(code, Some(3), "{out}\n{err}");
    common::write(
        dir.0.join("src/C.antt"),
        "abbrev wrong : Type 0\nwrong = Type 0\n",
    )
    .expect("a file");
    let (code, out, err) = dir.antt(&["check", "--no-cache", "-j", "1", "."]);
    assert_eq!(code, Some(1), "{out}\n{err}");
}

/// The same across libraries: in the session of a library that depends on them, a dependency's module that
/// only waits on another that ran out of stack does not make the directory's check a rejection either.
#[test]
fn a_dependencys_module_that_waits_on_another_that_ran_out_of_stack() {
    let dir = Dir::new("deps");
    for sub in ["app", "base"] {
        std::fs::create_dir_all(dir.0.join(sub)).expect("a directory");
    }
    let project = r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#;
    common::lay_project(&dir.0, project);
    let (open, close) = ("up (".repeat(400_000), ")".repeat(400_000));
    let a = format!("{NAT}{UP}abbrev pub big : ℕ\nbig = {open}zero{close}\n");
    common::write(dir.0.join("base/A.antt"), a).expect("a file");
    let b = "from base.A use ℕ, big\n\nabbrev pub uses : ℕ\nuses = big\n\nabbrev pub fine : Type 1\nfine = Type 0\n";
    common::write(dir.0.join("base/B.antt"), b).expect("a file");
    let main = "from base.B use fine\n\nabbrev pub x : Type 1\nx = fine\n";
    common::write(dir.0.join("app/Main.antt"), main).expect("a file");
    let (code, out, err) = dir.antt(&["check", "--no-cache", "-j", "1", "."]);
    assert_eq!(code, Some(3), "{out}\n{err}");
    let (code, out, err) = dir.antt(&["check", "--no-cache", "app/Main.antt"]);
    assert_eq!(code, Some(3), "{out}\n{err}");
}

/// A file whose import the parser stopped for the stack stops at its `use` line, and is not rejected: that error says
/// which limit is behind it. The same for a file that imports that one, and for their folder. An import that does not
/// parse is refused, and so is what imports it.
#[test]
fn a_file_whose_import_met_the_stack_could_not_be_told() {
    let dir = Dir::new("import");
    std::fs::create_dir_all(dir.0.join("src")).expect("a directory");
    let project = r#"{"name": "l"}"#;
    common::write(dir.0.join("antt-project.json"), project).expect("a file");
    let (open, close) = ("suc (".repeat(3_000_000), ")".repeat(3_000_000));
    let a = format!("{NAT}abbrev pub n : ℕ\nn = {open}zero{close}\n");
    common::write(dir.0.join("src/A.antt"), a).expect("a file");
    let b = "from l.A use ℕ\n\nabbrev pub x : Type 1\nx = Type 0\n";
    common::write(dir.0.join("src/B.antt"), b).expect("a file");
    let c = "from l.B use x\n\nabbrev pub y : Type 1\ny = x\n";
    common::write(dir.0.join("src/C.antt"), c).expect("a file");
    let (code, out, err) = dir.antt(&["check", "--no-cache", "src/B.antt"]);
    assert_eq!(code, Some(3), "{out}\n{err}");
    assert!(err.contains("verdict out-of-stack:"), "{err}");
    let told = "src/B.antt:1:6: Scope: module `l.A`: could not be checked, because a limit was met (deep nesting";
    assert!(out.contains(told) || err.contains(told), "{out}\n{err}");
    for file in ["src/B.antt", "src/C.antt"] {
        let (code, out, err) = dir.antt(&["report", "--no-cache", file]);
        assert_eq!(code, Some(3), "{file}: {err}");
        let (verdict, limits) = verdict_and_limits(&out);
        assert_eq!(verdict, "out-of-stack", "{file}: {out}");
        // (the file's own stop, and that of each module beneath it)
        assert!(
            limits.len() >= 2 && limits.iter().all(|l| l == "stack"),
            "{file}: {limits:?}"
        );
    }
    for jobs in ["1", "2"] {
        let (code, out, err) = dir.antt(&["check", "--no-cache", "-j", jobs, "."]);
        assert_eq!(code, Some(3), "-j {jobs}: {out}\n{err}");
    }
    // beside a `use` line that names no module the file is refused, whichever of the two lines comes first
    for (file, lines) in [
        ("src/D.antt", "from l.A use ℕ\nfrom Nope use x\n"),
        ("src/E.antt", "from Nope use x\nfrom l.A use ℕ\n"),
    ] {
        common::write(dir.0.join(file), lines).expect("a file");
        let (code, out, err) = dir.antt(&["check", "--no-cache", file]);
        assert_eq!(code, Some(1), "{file}: {out}\n{err}");
        // (and is told which line is its own to mend)
        assert!(out.contains("module `Nope`: "), "{file}: {out}\n{err}");
        common::remove_file(dir.0.join(file)).expect("removed");
    }
    let unclosed = format!("{NAT}abbrev pub n : ℕ\nn = (((\n");
    common::write(dir.0.join("src/A.antt"), unclosed).expect("a file");
    let (code, out, err) = dir.antt(&["report", "--no-cache", "src/C.antt"]);
    assert_eq!(code, Some(1), "{err}");
    let (verdict, limits) = verdict_and_limits(&out);
    assert_eq!((&*verdict, limits.len()), ("rejected:user", 0), "{out}");
}

/// Likewise a file whose TERM names such a module by its whole path, with no `use` line, and one that so names a module which passes on a name of it. Either text is right: over a
/// module that can be read it is accepted.
#[test]
fn a_file_whose_term_names_by_a_path_a_module_that_met_the_stack_could_not_be_told() {
    let dir = Dir::new("path");
    std::fs::create_dir_all(dir.0.join("src")).expect("a directory");
    let project = r#"{"name": "l"}"#;
    common::write(dir.0.join("antt-project.json"), project).expect("a file");
    let a = |depth: usize| {
        let (open, close) = ("suc (".repeat(depth), ")".repeat(depth));
        format!(
            "{NAT}abbrev pub k : Type 1\nk = Type 0\n\nabbrev pub n : ℕ\nn = {open}zero{close}\n"
        )
    };
    common::write(dir.0.join("src/B.antt"), "pub from l.A use k\n").expect("a file");
    let files = ["src/T.antt", "src/U.antt"];
    for (file, module) in files.iter().zip(["A", "B"]) {
        let text = format!("abbrev pub x : Type 1\nx = l.{module}.k\n");
        common::write(dir.0.join(file), text).expect("a file");
    }
    common::write(dir.0.join("src/A.antt"), a(3)).expect("a file");
    for file in files {
        let (code, out, err) = dir.antt(&["check", "--no-cache", file]);
        assert_eq!(code, Some(0), "{file}: {out}\n{err}");
    }
    common::write(dir.0.join("src/A.antt"), a(3_000_000)).expect("a file");
    for file in files {
        let (code, out, err) = dir.antt(&["check", "--no-cache", file]);
        assert_eq!(code, Some(3), "{file}: {out}\n{err}");
        assert!(err.contains("verdict out-of-stack:"), "{file}: {err}");
        let (code, out, err) = dir.antt(&["report", "--no-cache", file]);
        assert_eq!(code, Some(3), "{file}: {err}");
        let (verdict, limits) = verdict_and_limits(&out);
        assert_eq!(verdict, "out-of-stack", "{file}: {out}");
        assert!(
            !limits.is_empty() && limits.iter().all(|l| l == "stack"),
            "{file}: {limits:?}"
        );
        assert!(out.contains("\"not_had\":"), "{file}: {out}");
    }
}

#[test]
fn at_the_stack_the_arena_and_the_step_limit_antt_could_not_tell() {
    let dir = Dir::new("limits");
    // a numeral nested deeper than the reader's stack follows: the parser stops the file
    let deep = format!(
        "{NAT}abbrev n : ℕ\nn = {}zero{}\n",
        "suc (".repeat(3_000_000),
        ")".repeat(3_000_000)
    );
    common::write(dir.0.join("Deep.antt"), deep).expect("a file");
    // a text that is fine, in an arena too small for its names
    let mut fine = NAT.to_string();
    for d in 0..2_000 {
        fine += &format!(
            "\nabbrev g{d} : ℕ → ℕ → ℕ\ng{d} zero y{d} = y{d}\ng{d} (suc n{d}) z{d} = z{d}\n"
        );
    }
    common::write(dir.0.join("Fine.antt"), fine).expect("a file");
    for (args, limit, named, status) in [
        (&["Deep.antt"][..], "stack", "out-of-stack", 3),
        (
            &["--arena-nodes", "65536", "Fine.antt"],
            "term-arena",
            "out-of-memory",
            3,
        ),
    ] {
        let (code, out, err) = dir.antt(&[&["check", "--no-cache"], args].concat());
        assert_eq!(code, Some(status), "{args:?}: {out}\n{err}");
        assert!(
            err.contains(&format!("verdict {named}:")),
            "{args:?}: {err}"
        );
        let (code, out, err) = dir.antt(&[&["report", "--no-cache"], args].concat());
        assert_eq!(code, Some(status), "{args:?}: {err}");
        let (verdict, limits) = verdict_and_limits(&out);
        assert_eq!(verdict, named, "{args:?}: {out}");
        assert!(
            !limits.is_empty() && limits.iter().all(|l| l == limit),
            "{args:?}: {limits:?}"
        );
    }
    let (code, out, err) = dir.antt(&["check", "--no-cache", "--step-limit", "1", "Fine.antt"]);
    assert_eq!(code, Some(3), "{out}\n{err}");
    assert!(err.contains("verdict step-limit:"), "{err}");
    let (_, out, _) = dir.antt(&["report", "--no-cache", "--step-limit", "1", "Fine.antt"]);
    let (verdict, limits) = verdict_and_limits(&out);
    assert_eq!(verdict, "step-limit", "{out}");
    assert!(limits.iter().all(|l| l == "steps"), "{limits:?}");
}

/// A tactic's look-up whose comparison the kernel cannot finish ends the call: neither the row nor the search takes another term.
#[test]
fn a_limit_that_a_tactics_look_up_meets_ends_the_call() {
    const HEAD: &str = "use Prim.Native.Nat.{suc, zero, ℕ}

data B : Type 0 where
  yes no : B

abbrev El : B → Type 0
El B.yes = Unit {0}
El B.no = ⊥

abbrev spin : ℕ → ℕ
spin zero = zero
spin (suc n) = spin n

abbrev F : Type 0 → Type 0
F A = A → A

record C (A : Type 0) (n : ℕ) : Type 0 where
  c : B

instance abbrev i : {A : Type 0} → C (F A) (spin 6000000)
i = record {c = B.yes}

abbrev w : ⦃k : C (B → B) zero⦄ → B
w ⦃k⦄ = k.c

abbrev n : B
n = B.no

";
    let dir = Dir::new("look-up");
    let project =
        r#"{"name": "s", "src": ".", "axioms": ["s.T.ax"], "native-extensions": ["nat"]}"#;
    common::write(dir.0.join("antt-project.json"), project).expect("a file");
    for pick in [
        "abbrev pick : B\npick = first_of (search (w), search (n))\n",
        "abbrev by : C (B → B) zero → B\nby h = search (w)\n\nabbrev pick : B\npick = by (record {c = B.no})\n",
    ] {
        let text = format!("{HEAD}{pick}\naxiom ax : El pick\n\nboom : ⊥\nboom = ax\n");
        common::write(dir.0.join("T.antt"), text).expect("a file");
        for (steps, status, said) in [
            ("500000", 3, "verdict step-limit:"),
            ("5000000", 1, "TypeMismatch"),
        ] {
            let (code, out, err) =
                dir.antt(&["check", "--no-cache", "--step-limit", steps, "T.antt"]);
            assert_eq!(code, Some(status), "{pick}{steps}: {out}\n{err}");
            assert!((out + &err).contains(said), "{pick}{steps}: {err}");
        }
    }
}
