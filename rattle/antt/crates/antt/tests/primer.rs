// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `docs/primer.md`, with the pages `docs/primer-*.md` that hold its fine print, is true of this antt: its snippets stand in files
//! that antt admits, the output it quotes is what antt prints, the slips it warns of get the errors it names, and the library names
//! it mentions are declared where it says. A change to the language or to a message that fails here
//! is a change to make in the primer too.

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("workspace root")
}

/// The primer, and the pages that it points to for the fine print. A sentence may stand on any of them.
fn primer() -> String {
    let read = |file: &str| std::fs::read_to_string(root().join(file)).expect(file);
    [
        "docs/primer.md",
        "docs/primer-goals.md",
        "docs/primer-language.md",
        "docs/primer-tactics.md",
        "docs/primer-pitfalls.md",
        "docs/primer-cubes.md",
    ]
    .map(read)
    .concat()
}

/// An agent searches the primer and sees one line at a time, so its first screen is short and no line of prose is long.
#[test]
fn the_primer_is_made_to_be_searched() {
    let main = std::fs::read_to_string(root().join("docs/primer.md")).expect("the primer");
    let first_screen = main.split("\n## 1. ").next().expect("a head");
    assert!(
        first_screen.chars().count() <= 3000,
        "the first screen has {} characters",
        first_screen.chars().count()
    );
    let mut fenced = false;
    for line in primer().lines() {
        if line.starts_with("```") {
            fenced = !fenced;
        } else if !fenced {
            assert!(line.len() <= 200, "{} bytes: {line}", line.len());
        }
    }
}

/// The text of a library's file with its long lines unbroken, for the tests that look for a declaration by its line.
fn unbroken(file: &str) -> Option<String> {
    let text = std::fs::read_to_string(root().join(file)).ok()?;
    let laid_out = antt_terms::with_large_stack(move |stack| {
        antt_elab::fmt::format_among(&text, stack, &Default::default(), &[], usize::MAX / 2)
    });
    Some(laid_out.expect("it parses"))
}

fn source(name: &str) -> String {
    std::fs::read_to_string(root().join("docs/primer/src").join(name)).expect("a primer source")
}

/// A copy of `docs/primer` that a test may write to. The copies share one cache, this run's own.
struct Scratch {
    dir: PathBuf,
}

impl Scratch {
    fn new(name: &str) -> Scratch {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .join(format!("antt-primer-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("directories");
        for file in ["Toy.antt", "Holes.antt", "Snippets.antt", "Cubes.antt"] {
            common::write(dir.join("src").join(file), source(file)).expect("a file");
        }
        let std = root().join("lib");
        let project = serde_json::json!({ "name": "toy", "mounts": { "std": std } });
        common::write(dir.join("antt-project.json"), project.to_string()).expect("a file");
        Scratch { dir }
    }

    fn antt(&self, args: &[&str]) -> Output {
        Command::new(common::antt_program())
            .current_dir(&self.dir)
            .env(
                "ANTT_CACHE_DIR",
                self.dir
                    .with_file_name(format!("antt-primer-cache-{}", std::process::id())),
            )
            .args(args)
            .output()
            .expect("antt runs")
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn said(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

/// The fenced blocks of the primer that open with `fence`, without the fences.
fn blocks(fence: &str) -> Vec<String> {
    let mut found = Vec::new();
    // the block being read, and whether it opened with `fence`
    let mut open: Option<(bool, String)> = None;
    for line in primer().lines() {
        match open.take() {
            Some((wanted, block)) if line == "```" => found.extend(wanted.then_some(block)),
            Some((wanted, mut block)) => {
                block.push_str(line);
                block.push('\n');
                open = Some((wanted, block));
            }
            None if line.starts_with("```") => open = Some((line == fence, String::new())),
            None => {}
        }
    }
    found
}

#[test]
fn the_project_the_primer_ships_is_the_copy_s_and_checks() {
    // the project file as shipped differs from a copy's only in how it reaches the library
    let json = |path: PathBuf| -> serde_json::Value {
        serde_json::from_str(&std::fs::read_to_string(path).expect("a project file")).expect("JSON")
    };
    let mut shipped = json(root().join("docs/primer/antt-project.json"));
    assert_eq!(shipped["mounts"]["std"], "../../lib");
    let copied = json(Scratch::new("project").dir.join("antt-project.json"));
    shipped["mounts"] = copied["mounts"].clone();
    assert_eq!(shipped, copied);
    assert!(primer().contains("`src/Toy.antt` (28 declarations, all admitted)"));
    // (file by file: a check of the directory would go through all that it mounts)
    let copy = Scratch::new("checks");
    // (§8 gives Toy.antt's count)
    for (file, counts) in [
        (
            "src/Toy.antt",
            ": 28 declaration(s) admitted, 0 rejected, 0 with holes",
        ),
        ("src/Snippets.antt", " admitted, 0 rejected, 0 with holes"),
        ("src/Cubes.antt", " admitted, 0 rejected, 0 with holes"),
    ] {
        let out = copy.antt(&["check", file]);
        assert_eq!(out.status.code(), Some(0), "{}", said(&out));
        assert!(said(&out).contains(counts), "{file}: {}", said(&out));
    }
    // Holes.antt is unfinished: fine under the flag, not at the finishing line
    assert_eq!(
        copy.antt(&["check", "--allow-holes", "src/Holes.antt"])
            .status
            .code(),
        Some(0)
    );
    assert_eq!(
        copy.antt(&["check", "src/Holes.antt"]).status.code(),
        Some(1)
    );
    let formatted = copy.antt(&[
        "fmt",
        "--check",
        "src/Toy.antt",
        "src/Holes.antt",
        "src/Snippets.antt",
        "src/Cubes.antt",
    ]);
    assert_eq!(formatted.status.code(), Some(0), "{}", said(&formatted));
}

/// §2's filter for a check of a directory, on a small project of two libraries.
#[test]
fn the_directory_filter_keeps_what_is_unfinished_and_the_library_lines() {
    let (unchanged, finished) = ("admitted (unchanged", " 0 rejected, 0 with holes");
    assert!(
        primer().contains(&format!("grep -v -e '{unchanged}' -e '{finished}'")),
        "the primer no longer shows this filter"
    );
    let copy = Scratch::new("filter");
    let write = |path: &str, text: &str| {
        let path = copy.dir.join(path);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("directories");
        common::write(path, text).expect("a file");
    };
    write(
        "two/antt-project.json",
        r#"{"name": "app", "src": "app/src", "mounts": {"base": "base"}}"#,
    );
    write("two/base/antt-project.json", r#"{"name": "base"}"#);
    write(
        "two/base/src/Base.antt",
        "abbrev pub b : Type 1\nb = Type 0\n",
    );
    write(
        "two/app/src/Done.antt",
        "from base.Base use b\n\nabbrev pub d : Type 1\nd = b\n",
    );
    write("two/app/src/Open.antt", "abbrev o : Type 1\no = ?\n");
    // the first run elaborates everything, the second takes what is finished from the cache
    for run in ["first", "second"] {
        let text = said(&copy.antt(&["check", "two"]));
        let kept: Vec<&str> = (text.lines())
            .filter(|l| !l.contains(unchanged) && !l.contains(finished))
            .collect();
        assert!(
            text.contains("Done.antt") && text.contains("Base.antt"),
            "{run}: {text}"
        );
        assert!(
            (kept.iter()).all(|l| {
                // (and the run's own line, the last)
                l.contains("Open.antt")
                    || l.contains(": library `")
                    || l.contains(" checked together: ")
            }),
            "{run}: {kept:#?}"
        );
        assert!(
            kept.iter().any(|l| l.contains("Open.antt")),
            "{run}: {kept:#?}"
        );
        assert_eq!(
            kept.iter().filter(|l| l.contains(": library `")).count(),
            2,
            "{run}: {kept:#?}"
        );
    }
}

#[test]
fn every_antt_snippet_stands_in_a_checked_file() {
    let files = [
        source("Snippets.antt"),
        source("Toy.antt"),
        source("Holes.antt"),
        source("Cubes.antt"),
    ];
    let snippets = blocks("```antt");
    assert!(snippets.len() >= 9, "{}", snippets.len());
    for snippet in snippets {
        assert!(
            files.iter().any(|file| file.contains(&snippet)),
            "in no file under docs/primer/src:\n{snippet}"
        );
    }
}

#[test]
fn every_native_snippet_is_a_file_that_checks() {
    let snippets = blocks("```antt native");
    assert!(!snippets.is_empty());
    let scratch = Scratch::new("native");
    let project = serde_json::json!({
        "name": "toy",
        "mounts": { "std": root().join("lib"), "native": root().join("lib/native") },
        "native-extensions": ["nat"],
    });
    common::write(scratch.dir.join("antt-project.json"), project.to_string()).expect("a file");
    for snippet in snippets {
        common::write(scratch.dir.join("src/Native.antt"), &snippet).expect("a file");
        let out = scratch.antt(&["check", "src/Native.antt"]);
        assert!(out.status.success(), "{snippet}\n{}", said(&out));
        let formatted = scratch.antt(&["fmt", "--check", "src/Native.antt"]);
        assert!(formatted.status.success(), "{}", said(&formatted));
    }
}

#[test]
fn the_goal_block_quoted_is_what_antt_prints() {
    let copy = Scratch::new("goal");
    let printed = said(&copy.antt(&["check", "--allow-holes", "src/Holes.antt"]));
    let quoted = (blocks("```").into_iter())
        .find(|block| block.starts_with("src/Holes.antt:19:49: goal"))
        .expect("the quoted block");
    assert!(
        printed.contains(&quoted),
        "quoted:\n{quoted}\nprinted:\n{printed}"
    );
}

#[test]
fn each_slip_gets_the_error_the_primer_names() {
    const HEAD: &str = "from std.Path use ◌≡◌, refl, sym, ◌∙◌, ap, subst\n\
                        from std.Nat use ℕ, zero, suc, ◌+◌\n\
                        from std.Option use Option, none, some\n";
    let copy = Scratch::new("slips");
    let primer = primer();
    // (what the primer calls it; the text after the imports, or the whole text; what antt must say)
    for (kind, own_imports, text, says) in [
        (
            "TypeMismatch",
            false,
            "abbrev w : (n : ℕ) → n ≡ suc n\nw n = sym (refl {a = n})\n",
            "TypeMismatch: expected type `n ≡ suc n`, but this has type `n ≡ n`",
        ),
        (
            "unsolved ?k",
            false,
            "abbrev n1 : Type 0\nn1 = none ≡ none\n",
            "to decide it, write: ◌≡◌ {A = ▢}",
        ),
        (
            "ImplicitNotDetermined",
            false,
            "abbrev h : {_ : ℕ} → ℕ\nh = zero\n",
            "ImplicitNotDetermined:",
        ),
        (
            "ExpectedFunctionType",
            false,
            "abbrev id' {ℓ} : {A : Type ℓ} → A → A\nid' a = a\n\nabbrev k : ℕ\nk = id' (λ x. x) zero\n",
            "give it as `id' {A = …}`",
        ),
        (
            "helps where the message offers it",
            false,
            "abbrev use' : {A : Type 0} → (A → ℕ) → ℕ\nuse' f = zero\n\nabbrev fp : ℕ\nfp = use' (λ r. r.0)\n",
            "annotate its binder",
        ),
        (
            "not where the λ itself has no function type to meet",
            false,
            "abbrev id' {ℓ} : {A : Type ℓ} → A → A\nid' a = a\n\nabbrev k : ℕ\nk = id' (λ (x : ℕ). x) zero\n",
            "ExpectedFunctionType:",
        ),
        (
            "`CannotInfer`",
            false,
            "abbrev ci : ℕ\nci = (λ x. x) zero\n",
            "CannotInfer:",
        ),
        (
            "Left out, the case is missing (`MissingCases`)",
            false,
            "data Fin : ℕ → Type 0 where\n  fz : {n : ℕ} → Fin (suc n)\n  fs : {n : ℕ} → Fin n → Fin (suc n)\n\nroom : (n : ℕ) → Fin n → ℕ\nroom (suc n) i = n\n",
            "MissingCases: ⋯write the clause `room zero",
        ),
        (
            "the function below is refused (`NotStructural`): `A` is to be declared before `n`",
            false,
            "data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\nvmap : {n : ℕ} {A B : Type 0} → (A → B) → Vec A n → Vec B n\nvmap f nil = nil\nvmap f (cons a v) = cons (f a) (vmap f v)\n",
            "NotStructural: ⋯declare argument 2 (`A`) before argument 1 (`n`)",
        ),
        (
            "and `refl` does not fit (`TypeMismatch`)",
            false,
            "is_zero : (n : ℕ) → Option (n ≡ zero)\nis_zero n = elim n [ zero ↦ some refl | suc m ↦ none ]\n",
            "TypeMismatch: ⋯expected type `n ≡ 0`, but this has type `n ≡ n`⋯With no motive that type stays as it is in every case",
        ),
        (
            "`zero = n` cannot be solved (`IndexEquationNotSolved`)",
            false,
            "data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\nlen : {A : Type 0} {n : ℕ} → Vec A n → ℕ\nlen v = elim v [ nil ↦ zero | cons a (w → h) ↦ suc h ]\n",
            "IndexEquationNotSolved: ⋯cannot solve the index equation `0` = `n`",
        ),
        (
            "a call of the function itself in a case is on no part of a pattern (`NotStructural`)",
            false,
            "count : ℕ → ℕ\ncount = elim [ zero ↦ zero | suc n ↦ suc (count n) ]\n",
            "NotStructural:",
        ),
        (
            "`fold 3 ≡ 9` by `refl` is refused",
            false,
            "fold : ℕ → ℕ\nfold m = let j = m in elim m [ zero ↦ zero | suc (k → hk) ↦ suc (hk + j) ]\n\nnine : fold 3 ≡ 9\nunfolding fold\nnine = refl\n",
            "TypeMismatch:",
        ),
        (
            "`ScrutineeInCase`",
            false,
            "fold : ℕ → ℕ\nfold m = elim m [ zero ↦ zero | suc (k → hk) ↦ suc (hk + m) ]\n",
            "ScrutineeInCase:",
        ),
        (
            "so it cannot be applied to `h` directly",
            false,
            "abbrev pp : (n : ℕ) → ¬ (n ≡ zero) → ℕ\npp n h = elim n [ zero ↦ λ k. absurd (k refl) | suc m ↦ λ k. m ] h\n",
            "CannotInfer:",
        ),
        (
            "One that binds the value does not serve",
            false,
            "abbrev hf : ℕ → ℕ\nhf zero = zero\nhf (suc n) = n\n\nabbrev hp : (n : ℕ) → ¬ (hf n ≡ zero) → ℕ\nhp n h =\n    let x : ℕ = hf n in\n    let e : hf n ≡ x = refl in\n    elim x [ zero ↦ absurd (h e) | suc m ↦ m ]\n",
            "Slip.antt:12:31: TypeMismatch: ⋯computed as far as they go, the two types are `Path ℕ (hf n) 0` (expected) and `Path ℕ (hf n) (hf n)` (found)",
        ),
        (
            "or a projection the type does not have",
            false,
            "abbrev fl : ℕ × ℕ × ℕ → ℕ\nfl t = t.1.0\n",
            "ExpectedRecord:",
        ),
        (
            "`RewriteNoOccurrence`",
            false,
            "abbrev rn : (n m : ℕ) → n ≡ m → zero ≡ zero\nrn n m p = rw p refl\n",
            "RewriteNoOccurrence:",
        ),
        (
            "`BoundaryMismatch`",
            false,
            "abbrev bm : zero ≡ suc zero\nbm = λ i. zero\n",
            "BoundaryMismatch:",
        ),
        // docs/primer-cubes.md
        (
            "there is no `∧`, `∨` or reversal on dimensions",
            false,
            "abbrev mm : (p : zero ≡ zero) → (i j : 𝕀) → ℕ\nmm p i j = p (i ∧ j)\n",
            "a dimension (`0`, `1` or an interval variable) is expected here",
        ),
        (
            "Each tube must start at the cap",
            false,
            "abbrev tb : (p : zero ≡ zero) → zero ≡ zero\ntb p = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. suc zero | i = 1 ↦ k. p k ]\n",
            "BoundaryMismatch: ⋯where `i = 0` this tube starts with",
        ),
        (
            "The family is a binder `(k. A)`, not a λ",
            false,
            "lf : (A : 𝕀 → Type 0) → A 0 → A 1\nlf A a = coe 0 1 (λ k. A k) a\n",
            "expected the line's dimension binder, `(i. A)`",
        ),
        (
            "but at a variable `A` it is not `a`",
            false,
            "abbrev st {ℓ} : {A : Type ℓ} (a : A) → coe 0 1 (_. A) a ≡ a\nst a = refl\n",
            "TypeMismatch:",
        ),
        (
            "at its ends it must compute to the clauses for the points",
            false,
            "data Ring : Type 0 where\n  here : Ring\n  round : (i : 𝕀) → Ring [ i = 0 ↦ here | i = 1 ↦ here ]\n\nabbrev bk : Ring → ℕ\nbk here = zero\nbk (round i) = suc zero\n",
            "BoundaryMismatch: ⋯on the face `i = 0` the case `bk (round i)` gives `1`, where `0` is wanted",
        ),
        (
            "all the dimensions of the path or square, or none (`ExpectedFunctionType`)",
            false,
            "sq : ℕ → (i j : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]\nsq zero i = λ j. zero\nsq (suc n) i = λ j. zero\n",
            "ExpectedFunctionType:",
        ),
        (
            "On the left each clause must itself meet the ends that the type states (`BoundaryMismatch` if not)",
            false,
            "tw : ℕ → zero ≡ zero\ntw zero i = zero\ntw (suc n) i = suc zero\n",
            "BoundaryMismatch: ⋯on the face `i = 0` the case `tw (suc n) i` gives `1`, where `0` is wanted (at type `ℕ`): the result type demands that value there",
        ),
        (
            "`(λ i. …) ≡ (λ i. …)` is refused (`ExpectedFunctionType`)",
            false,
            "abbrev sl : (p : zero ≡ zero) → (λ i. p i) ≡ (λ i. p i)\nsl p = refl\n",
            "ExpectedFunctionType:",
        ),
        (
            "of a data type that has a parameter is not read in this way (`CannotInfer`)",
            false,
            "data Glued (A : Type 0) : Type 0 where\n  at : A → Glued A\n  glued : (x y : A) → (i : 𝕀) → Glued A [ i = 0 ↦ at x | i = 1 ↦ at y ]\n\nabbrev rr : (x y : ℕ) → glued x y ≡ glued x y\nrr x y = refl\n",
            "CannotInfer:",
        ),
        (
            "tubes must agree where their faces overlap",
            false,
            "abbrev ov : (p : zero ≡ suc zero) → (i j : 𝕀) → ℕ\nov p = λ i j. hcom 0 1 zero [ i = 0 ↦ k. p k | j = 0 ↦ _. zero ]\n",
            "BoundaryMismatch:",
        ),
        (
            "voids the whole file",
            false,
            "ok : ℕ\nok = zero\n\np : ℕ × ℕ → ℕ\np t = record {}.0\n",
            "0 declaration(s) admitted, 0 rejected, 0 with holes; stopped before the end of the file",
        ),
        (
            "NotStructural",
            false,
            "abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = f (suc n)\n",
            "NotStructural:",
        ),
        (
            "NotExactSplit",
            false,
            "abbrev c : ℕ → ℕ → ℕ\nc zero = λ m. m\nc (suc n) m = n\n",
            "NotExactSplit:",
        ),
        (
            "MissingCases",
            false,
            "abbrev g : ℕ → ℕ\ng zero = zero\n",
            "MissingCases: ⋯write the clause `g (suc ",
        ),
        (
            "`Scope`",
            true,
            "from std.Nat use ℕ, zero\n\nabbrev pub s : ℕ\ns = suc zero\n",
            "add `from std.Nat use suc`, or add `suc` to a list of names from `std.Nat` that is there",
        ),
        (
            "`ConstructorOfWrongType` on `refl`",
            true,
            "from std.Path use ◌≡◌\nfrom std.Nat use ℕ, zero\n\nabbrev pub r : zero ≡ zero\nr = refl\n",
            "it is a constructor of `Prim.Id`",
        ),
        (
            "with the argument left out the call is refused",
            true,
            "from std.Nat use ℕ, zero, ◌+◌, zero-add\n\nabbrev pub z : (P : ℕ → Type 0) (n : ℕ) → P (zero + n) → P n\nz P n t = rw (← zero-add) t\n",
            "is a bare variable, which every part of the goal fits",
        ),
        (
            "DependsOnUnadmitted",
            false,
            "abbrev a : refl\na = zero\n\nabbrev b : ℕ\nb = a\n",
            "DependsOnUnadmitted: 1 declaration that depends on `a`",
        ),
        (
            "`n+n` is one name",
            false,
            "abbrev o : ℕ → ℕ\no n = n+n\n",
            "`n+n` is not in scope: it was read as one name",
        ),
        (
            "each part is itself a name",
            false,
            "abbrev x◌2 : ℕ\nx◌2 = zero\n",
            "the name `x◌2` has the part `2`, which is a numeral",
        ),
        (
            "places and parts alternate",
            false,
            "abbrev z : ℕ\nz = ◌\n",
            "`◌` is no operator's name",
        ),
        (
            "`_+_`, Agda's name of an operator: write `◌+◌`",
            true,
            "from std.Nat use ℕ, _+_\n\nabbrev z : Type 0\nz = ℕ\n",
            "`_+_`⋯`◌+◌`",
        ),
        (
            "`_+_`, Agda's name of an operator: write `◌+◌`",
            false,
            "infixl 6 _⊕_\n",
            "`_⊕_` is not an operator name: its argument places are written `◌`",
        ),
        (
            "is an error where none is known",
            false,
            "abbrev nn : Type 0\nnn = let x = 3 in ℕ\n",
            "a numeral takes its meaning from the type expected",
        ),
        (
            "whether `t` is a variable or any other term, and also where `G` names `t`",
            false,
            "half : ℕ → ℕ\nhalf zero = zero\nhalf (suc zero) = zero\nhalf (suc (suc n)) = suc (half n)\n\nv : (n : ℕ) → half n ≡ zero → half n ≡ zero\nv n e = elim (half n) [ zero ↦ refl | suc k ↦ e ]\n",
            "TypeMismatch: ⋯expected type `half n ≡ 0`, but this has type `half n ≡ half n`",
        ),
        (
            "`rw e` finds no occurrence",
            false,
            "half : ℕ → ℕ\nhalf zero = zero\nhalf (suc zero) = zero\nhalf (suc (suc n)) = suc (half n)\n\npick : ℕ → ℕ → ℕ\npick n zero = half n\npick n (suc k) = zero\n\npz : (n m : ℕ) → half n ≡ zero → pick n m ≡ zero\nunfolding pick\npz n m e = rw e\n",
            "RewriteNoOccurrence:",
        ),
        (
            "For any other recursion, such as `log2 (suc n) = suc (log2 (half (suc n)))`",
            false,
            "half : ℕ → ℕ\nhalf zero = zero\nhalf (suc zero) = zero\nhalf (suc (suc n)) = suc (half n)\n\nlog2 : ℕ → ℕ\nlog2 zero = zero\nlog2 (suc n) = suc (log2 (half (suc n)))\n",
            "NotStructural:",
        ),
        (
            "`trunc : IsSet T` is refused (`NotASignature`), and so is `trunc : (x y : T) (p q : x ≡ y) → p ≡ q` (`NotStrictlyPositive`)",
            false,
            "data T : Type 0 where\n  c : T\n  trunc : IsSet T\n",
            "NotASignature:",
        ),
        (
            "`trunc : IsSet T` is refused (`NotASignature`), and so is `trunc : (x y : T) (p q : x ≡ y) → p ≡ q` (`NotStrictlyPositive`)",
            false,
            "data T : Type 0 where\n  c : T\n  trunc : (x y : T) (p q : x ≡ y) → p ≡ q\n",
            "NotStrictlyPositive:",
        ),
        (
            "`zero + n` does not",
            false,
            "abbrev z : (n : ℕ) → zero + n ≡ n\nz n = refl\n",
            "TypeMismatch:",
        ),
        (
            "`p ∙ refl` and `subst P refl u` are not",
            false,
            "abbrev z : (a b : ℕ) (p : a ≡ b) → p ∙ refl ≡ p\nz a b p = refl\n",
            "TypeMismatch:",
        ),
        (
            "`p ∙ refl` and `subst P refl u` are not",
            false,
            "abbrev z : (P : ℕ → Type 0) (u : P zero) → subst P refl u ≡ u\nz P u = refl\n",
            "TypeMismatch:",
        ),
        // §1: what an author may bring from Lean, Agda or Rocq
        (
            "`postulate`: write `axiom f : A`",
            false,
            "foo : ℕ\n",
            "is an axiom, `axiom foo : …`",
        ),
        (
            "`sorry`, `admit`: write a hole",
            false,
            "a : ℕ\na = sorry\n",
            "what is not yet written is a hole",
        ),
        (
            "a proof script: there is none",
            false,
            "h : zero ≡ zero\nh = by refl\n",
            "there is no proof script",
        ),
        (
            "`Prop`, `Set`: a universe is `Type 0` or `Type ℓ`",
            false,
            "S : Set\nS = ℕ\n",
            "a universe is written `Type 0`",
        ),
        (
            "`∧`, `∨` on propositions: they join cofibrations",
            false,
            "c1 : Type 0 → Type 0 → Type 0\nc1 A B = A ∧ B\n",
            "a conjunction `A × B`",
        ),
        (
            "`⊤`, `True`: the type with one element is `Unit {0}`",
            false,
            "o : Type 0\no = ⊤\n",
            "the type with one element is `Unit {0}`",
        ),
        (
            "`~ i`, `i ∧ j`, `i ∨ j` on dimensions: there are none",
            false,
            "rv : (a b : ℕ) → a ≡ b → b ≡ a\nrv a b p = λ i. p (~ i)\n",
            "the interval has no reversal and no connections",
        ),
        (
            "`a <- e` in a `do` block: it binds with `←`",
            false,
            "◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n\nda : ℕ\nda = do\n  a <- zero\n  a\n",
            "the arrow is written `←`",
        ),
        (
            "`with`, `match`, `case`: a function matches by its clauses",
            false,
            "e : ℕ → ℕ\ne n = match n with\n",
            "a match inside a term is written",
        ),
        (
            "`with`, `match`, `case`: a function matches by its clauses",
            false,
            "d : ℕ → ℕ\nd n with n\n... | zero = zero\n... | suc m = m\n",
            "there is no `with`",
        ),
        (
            "`fun x => e`, `λ x → e`: write `λ x. e`",
            false,
            "lf : ℕ → ℕ\nlf = fun x => x\n",
            "a function is written `λ x. e`",
        ),
        (
            "`->`, `forall`, `∀ x`: write `→`",
            false,
            "aa : ℕ -> ℕ\naa x = x\n",
            "a function type is written with `→`",
        ),
        (
            "`->`, `forall`, `∀ x`: write `→`",
            false,
            "al : ∀ (n : ℕ) → n ≡ n\nal n = refl\n",
            "`∀` stands only in a cofibration",
        ),
        (
            "there is no type ascription, so write",
            false,
            "c : ℕ\nc = (zero : ℕ)\n",
            "there is no type ascription",
        ),
        (
            "an implicit argument is given by name, `f {x = e}`",
            false,
            "idd : {A : Type 0} → A → A\nidd x = x\n\nb : ℕ\nb = idd {ℕ} zero\n",
            "an implicit argument is given by name",
        ),
        (
            "Copatterns: there are none",
            false,
            "record P : Type 1 where\n  c : Type 0\n\np : P\np .c = ℕ\n",
            "there are no copatterns",
        ),
        (
            "A match on `refl` at a path: there is none",
            false,
            "rm : (a b : ℕ) → a ≡ b → b ≡ a\nrm a b refl = refl\n",
            "only a constructor can be matched",
        ),
        (
            "`import`, `open import`: write",
            true,
            "import std.Bool\n\nz : Type 0\nz = Unit\n",
            "another module's names are brought by a line of the file's header",
        ),
    ] {
        assert!(primer.contains(kind), "the primer no longer says: {kind}");
        let text = if own_imports {
            text.to_string()
        } else {
            format!("{HEAD}{text}")
        };
        common::write(copy.dir.join("src/Slip.antt"), text).expect("a file");
        let out = copy.antt(&["check", "--allow-holes", "src/Slip.antt"]);
        assert_eq!(out.status.code(), Some(1), "{kind}: {}", said(&out));
        // (`⋯` stands where a long error has something between two parts: the declaration's name, what to do, a line's end)
        let said = said(&out);
        assert!(
            says.split('⋯').all(|part| said.contains(part)),
            "{kind}: {said}"
        );
    }
    // what only a hole's filling can decide waits for the hole
    assert!(primer.contains("In `p ∙ ?x ∙ ?y` nothing fixes the point"));
    let between = format!("{HEAD}abbrev m : (a b : ℕ) → a ≡ b → a ≡ b\nm a b p = p ∙ ?x ∙ ?y\n");
    common::write(copy.dir.join("src/Slip.antt"), between).expect("a file");
    let out = copy.antt(&["check", "--allow-holes", "src/Slip.antt"]);
    assert_eq!(out.status.code(), Some(0), "{}", said(&out));
    assert!(
        said(&out).contains("waits for this hole: "),
        "{}",
        said(&out)
    );
    // a hole right under a path's λ shows the ends, one further in does not
    for (body, shows) in [("λ i. ?", true), ("λ i. suc ?", false)] {
        common::write(
            copy.dir.join("src/Slip.antt"),
            format!("{HEAD}abbrev pt : suc zero ≡ suc zero\npt = {body}\n"),
        )
        .expect("a file");
        let text = said(&copy.antt(&["check", "--allow-holes", "src/Slip.antt"]));
        assert_eq!(text.contains("boundary i = 0 ↦"), shows, "{body}: {text}");
    }
    // a refusal at the step limit says which text was being elaborated and where the steps went
    assert!(primer.contains("which text was being elaborated, where the steps went"));
    common::write(
        copy.dir.join("src/Slip.antt"),
        "data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev add : N → N → N\nadd z m = m\nadd (s n) m = s (add n m)\n\n\
         abbrev mul : N → N → N\nmul z m = z\nmul (s n) m = add m (mul n m)\n\nabbrev four : N\nfour = s (s (s (s z)))\n\n\
         abbrev big : Id N (mul (mul four (mul four four)) (mul four (mul four four))) (mul four (mul four (mul four (mul four (mul four four)))))\nbig = refl\n",
    )
    .expect("a file");
    let stopped = said(&copy.antt(&[
        "check",
        "--no-cache",
        "--step-limit",
        "2000",
        "src/Slip.antt",
    ]));
    assert!(
        stopped.contains(": ResourceLimit: ")
            && stopped.contains("in the kernel's check of it (")
            && stopped.contains("it was elaborating the text at ")
            && stopped.contains("(2000 steps a task")
            && stopped.contains(" to comparisons (unification)"),
        "{stopped}"
    );
    // docs/primer-cubes.md: what holes show; how `hcom` prints
    assert!(
        primer
            .contains("it prints the type too, in a `let`: `let x : A = hcom 0 1 cap [ … ] in x`.")
    );
    assert!(primer.contains(
        "with the cap at `k = r` and the EARLIER tubes that meet `φ`; not the later tubes"
    ));
    assert!(primer.contains("In `λ i. (a, λ j. ?)`: the faces of `j` only"));
    assert!(primer.contains("In `λ i. (?, b)`: none."));
    common::write(
        copy.dir.join("src/Slip.antt"),
        format!(
            "{HEAD}abbrev ht : (p q : zero ≡ zero) → zero ≡ zero\nht p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. zero | i = 1 ↦ k. ? ]\n\n\
             abbrev h2 : (p : zero ≡ zero) → (i j : 𝕀) → ℕ\nh2 p = λ i j. hcom 0 1 zero [ i = 0 ↦ k. p k | j = 0 ↦ k. ? ]\n\n\
             abbrev h3 : (p : zero ≡ zero) → (i j : 𝕀) → ℕ\nh3 p = λ i j. hcom 0 1 zero [ j = 0 ↦ k. ? | i = 0 ↦ k. p k ]\n\n\
             abbrev t1 : (p : zero ≡ zero) → ◌≡◌ {{A = ℕ × (zero ≡ zero)}} (zero, p) (zero, p)\nt1 p = λ i. (zero, λ j. ?)\n\n\
             abbrev t2 : (p : zero ≡ zero) → ◌≡◌ {{A = ℕ × (zero ≡ zero)}} (zero, p) (zero, p)\nt2 p = λ i. (?, p)\n\n\
             abbrev hs : (p : zero ≡ zero) → (i j : 𝕀) → ℕ [ i = 0 ↦ p j | i = 1 ↦ p j | j = 0 ↦ zero | j = 1 ↦ zero ]\nhs p = λ i j. ?\n\n\
             abbrev pr : (p q : zero ≡ zero) → p ∙ q ≡ p ∙ q\nunfolding ◌∙◌\npr p q = ?h\n"
        ),
    )
    .expect("a file");
    let cubes =
        said(&copy.antt(&["check", "--allow-holes", "src/Slip.antt"])).replace("std.Nat.", "");
    assert!(
        cubes.contains("0 declaration(s) admitted, 0 rejected, 7 with holes"),
        "{cubes}"
    );
    // (an earlier tube that meets the face is shown, a later one is not)
    let block = |name: &str| {
        let from = (cubes.find(&format!("goal ? in `{name}`"))).expect("the goal");
        let to = cubes[from..].find("  ⊢ ").expect("its type");
        cubes[from..from + to].to_string()
    };
    assert!(
        block("h2").contains("    given j = 0\n    boundary k = 0 ↦ 0 | i = 0 ↦ p k\n"),
        "{cubes}"
    );
    assert!(
        block("h3").ends_with("    given j = 0\n    boundary k = 0 ↦ 0\n"),
        "{cubes}"
    );
    assert!(
        block("t1").contains("    boundary j = 0 ↦ 0 | j = 1 ↦ 0\n"),
        "{cubes}"
    );
    assert!(!block("t2").contains("boundary"), "{cubes}");
    assert!(
        cubes.contains("    given i = 1\n    boundary k = 0 ↦ 0\n  ⊢ ℕ\n"),
        "{cubes}"
    );
    assert!(
        cubes.contains("    boundary i = 0 ↦ p j | i = 1 ↦ p j | j = 0 ↦ 0 | j = 1 ↦ 0\n"),
        "{cubes}"
    );
    assert!(
        cubes.contains("(λ i. hcom 0 1 (p i) [ i = 0 ↦ x. 0 | i = 1 ↦ j. q j ])"),
        "{cubes}"
    );
    // a function stuck on a variable stays a call
    common::write(
        copy.dir.join("src/Slip.antt"),
        format!("{HEAD}abbrev st : (a : ℕ) → zero + a ≡ a\nst a = ?\n"),
    )
    .expect("a file");
    let stuck = said(&copy.antt(&["check", "--allow-holes", "src/Slip.antt"]));
    assert!(
        stuck.contains("⊢ 0 + a ≡ a  (`0 + a` computes no further: `◌+◌` matches on `a`)"),
        "{stuck}"
    );
}

/// §4.10 names laws and sets of `lib/native`. That library is not in these tests' scratch projects, so this reads the module's text;
/// `native_library_gate` (`fixture_gate.rs`) has antt check the module.
#[test]
fn the_names_of_lib_native_that_the_primer_mentions_are_public_there() {
    let primer = primer();
    let module = unbroken("lib/native/src/Numerals.antt").expect("the module");
    assert!(primer.contains("`native.Numerals`"));
    for law in ["add-one", "sub-one"] {
        assert!(
            primer.contains(&format!("`{law}")),
            "the primer no longer names {law}"
        );
        assert!(
            module.contains(&format!("\npub {law} : ")),
            "no public {law}"
        );
    }
    // §6.3 and §6.4, arithmetic.
    let bridge = unbroken("lib/native/src/Bridge.antt").expect("the module");
    assert!(primer.contains("`le_by_compare 9 64 tt : 9 ≤ 64` (`native.Bridge`)"));
    assert!(
        bridge.contains("\npub le_by_compare : (m n : ℕ) → IsLe (compare m n) → m ≤ n\n"),
        "no public le_by_compare of that type"
    );
    let decide = unbroken("lib/native/src/Decide.antt").expect("the module");
    for name in ["dec_le", "dec_lt", "ℕ_discrete"] {
        assert!(
            primer.contains(&format!("`{name}`")),
            "the primer no longer names {name}"
        );
        assert!(
            decide.contains(&format!("pub {name} : ")),
            "no public {name}"
        );
    }
    for module in ["Nat", "Laws"] {
        assert!(primer.contains(&format!("`native.{module}`")));
        assert!(
            root()
                .join(format!("lib/native/src/{module}.antt"))
                .is_file()
        );
    }
    // §6.3's recipes. The two sets are public. Each line that the primer quotes is the body of an example in the module, and the primer
    // names what that example proves. (The module is checked with its library: `project_gate.rs`.)
    for set in ["bound", "order"] {
        assert!(
            primer.contains(&format!("`{set}`")),
            "the primer no longer names {set}"
        );
        assert!(
            module.contains(&format!("\npub ruleset {set} = ")),
            "no public {set}"
        );
    }
    for (statement, recipe) in [
        (
            "(a : ℕ) → a < 100 → a + 1 < 256",
            "grw (bound, le-pred_of_lt h) (le_by_compare _ _ tt)",
        ),
        (
            "(n : ℕ) → 60 ≤ n → 100 < n + 50",
            "grw (bound, ← h) (le_by_compare _ _ tt)",
        ),
        (
            "(a b c d : ℕ) → a ≤ b → b < c → c ≤ d → a < d",
            "search order",
        ),
        ("(i n : ℕ) → i < n → i + 1 ≤ n", "search order"),
        ("(i n : ℕ) → i < n → n - (i + 1) < n - i", "search order"),
        ("(i : ℕ) → i ≤ 3 → i ≢ 3 → i + 1 ≤ 3", "search order"),
        ("(i n : ℕ) → i < n → 0 < n - i", "simp sub-pos_iff_lt h"),
        (
            "(i n : ℕ) → i < n → i ≤ n - 1",
            "simp sub-one (le-pred_of_lt h)",
        ),
        (
            "(i n : ℕ) → i < n → i + i + 2 ≤ n + n",
            "grw (bound, ← add-one-le h, ← add-one-le h) (le_of_eq (simp (add_assoc, add_left_comm 1 i 1)))",
        ),
    ] {
        assert!(
            primer.contains(&format!("`{recipe}`")),
            "the primer no longer has {recipe}"
        );
        let proved = statement.rsplit(" → ").next().expect("a statement");
        assert!(
            primer.contains(&format!("`{proved}`")),
            "the primer no longer says that {proved} is proved"
        );
        let example = module
            .split("\n\n")
            .find(|example| example.contains(&format!(" : {statement}\n")))
            .unwrap_or_else(|| panic!("no example states {statement}"));
        assert!(
            example.trim_end().ends_with(&format!(" = {recipe}")),
            "{statement} is not proved by {recipe}:\n{example}"
        );
    }
    assert!(module.contains("(x y : ℕ) → x < 10 → y < 10 → x + y < 19\n"));
    for set in ["toward_suc", "toward_numerals", "unary_clauses"] {
        assert!(
            primer.contains(&format!("`simp {set} t`")),
            "the primer no longer names {set}"
        );
        assert!(
            module.contains(&format!("\npub ruleset {set} = ")),
            "no public {set}"
        );
    }
}

#[test]
fn the_names_the_primer_mentions_are_declared_where_it_says() {
    let copy = Scratch::new("names");
    let primer = primer();
    // (the primer cut where no name goes on: at spaces, backticks, brackets and punctuation)
    let mentioned: Vec<&str> = primer
        .split(|c: char| c.is_whitespace() || "`(){},;:.".contains(c))
        .collect();
    for (module, names) in [
        (
            "Prim",
            "IsProp IsSet ⊥ absurd ¬◌ Dec yes no Discrete ∥◌∥₁ ∣◌∣₁ squash₁ Unit tt Id J Path",
        ),
        ("Prim.Axiom", "Lem Ac lem ac"),
        (
            "std.Path",
            "refl sym ◌∙◌ ap ap₂ subst subst⁻¹ subst₂ subst₃ transport fun_ext Σ_path fst_path ◌≡⟨◌⟩◌ ◌∎ path_j PathP ∙_refl subst_refl",
        ),
        (
            "std.HLevel",
            "Π_prop ×_prop ×₃_prop Σ_prop Σ_prop_path is_prop→PathP hedberg ⊥_prop ¬_prop Unit-prop",
        ),
        ("std.HProp", "IsProp-prop"),
        ("std.Logic", "∥∥₁_prop ∨₁_prop ∥∥₁_elim ∥∥₁_map ◌∨₁◌ ◌↔◌"),
        ("std.Logic.Iff", "rfl"),
        ("std.Logic.Or", "inl inr"),
        ("std.Nat", "◌+◌ zero-add suc-le-suc_iff"),
        ("std.WellFounded", "fix"),
        ("std.Circle", "S¹"),
        ("std.HubSpoke", "hub_spoke→set set_hub set_spoke prop_spoke"),
        ("std.Quot", "Quot mk sound Quot-set lift ind"),
    ] {
        // (a `use` line that lists a name which cannot be named from here is a scope error)
        let listed = names.replace(' ', ", ");
        common::write(
            copy.dir.join("src/Names.antt"),
            format!("from {module} use {listed}\n"),
        )
        .expect("a file");
        let imported = copy.antt(&["check", "src/Names.antt"]);
        assert_eq!(imported.status.code(), Some(0), "{}", said(&imported));
        // (§3: a module is a file under its library's `src`; §4.8 names the prelude's two)
        let file = match module {
            "Prim" => "crates/antt-elab/prelude/Prim.antt".to_string(),
            "Prim.Axiom" => "crates/antt-elab/prelude/Axiom.antt".to_string(),
            _ => format!(
                "lib/src/{}.antt",
                module.trim_start_matches("std.").replace('.', "/")
            ),
        };
        let mut text = unbroken(&file).expect("the module's file");
        // (§3: or a private module below it, whose names it passes on)
        for below in ["/Base.antt", "/Defs.antt"] {
            text += &unbroken(&file.replace(".antt", below)).unwrap_or_default();
        }
        for name in names.split(' ') {
            // (§3: a declaration begins its line, after its indentation and its marks)
            let heads = [
                format!("{name} :"),
                format!("{name} {{"),
                format!("data {name} "),
                format!("record {name} "),
            ];
            assert!(
                text.lines().any(|l| {
                    let marks = ["unfoldable ", "abbrev ", "axiom ", "pub "];
                    let l = (marks.iter())
                        .fold(l.trim_start(), |l, mark| l.strip_prefix(mark).unwrap_or(l));
                    heads.iter().any(|head| l.starts_with(head))
                }),
                "no line of {file} begins with {name}'s declaration"
            );
            // (by its name, or for an operator in use: `p ∙ q`, `A ↔ B`)
            let part = name
                .split('◌')
                .find(|part| !part.is_empty())
                .expect("a part");
            assert!(
                mentioned.contains(&name) || mentioned.contains(&part),
                "the primer no longer mentions {name}"
            );
        }
    }
}

#[test]
fn info_type_and_nf_answer_as_the_primer_says() {
    let copy = Scratch::new("info");
    // line 10 of Holes.antt is `unit_right₁`'s signature, `… : {u : A} → IsUnit ◌⊓◌ u → …`: asked where `IsUnit` begins
    let holes = source("Holes.antt");
    let line = holes.lines().nth(9).expect("ten lines");
    let before = line.split_once("IsUnit ").expect("it names IsUnit").0;
    assert!(before.contains("unit_right₁ : "), "{line}");
    let place = format!("src/Holes.antt:10:{}", before.chars().count() + 1);
    let info = said(&copy.antt(&["info", &place]));
    assert!(
        info.contains("`IsUnit`") && info.contains("defined at: ") && info.contains("Toy.antt:"),
        "{info}"
    );
    let holed = copy.antt(&["nf", "src/Holes.antt", "unit_right₁"]);
    assert!(
        said(&holed).contains("no admitted definition named")
            && said(&holed).contains("`antt check` says which and why"),
        "{}",
        said(&holed)
    );
    let its_type = copy.antt(&["type", "src/Toy.antt", "IsUnit"]);
    assert_eq!(its_type.status.code(), Some(0), "{}", said(&its_type));
    let at_home = copy.antt(&["nf", "src/Toy.antt", "IsUnit"]);
    assert_eq!(at_home.status.code(), Some(0), "{}", said(&at_home));
    assert!(
        said(&at_home).contains("Path A (◌⊓◌ u a) a"),
        "{}",
        said(&at_home)
    );
}

#[test]
fn the_files_and_the_spelling_that_the_primer_gives_are_there() {
    let primer = primer();
    for prelude in [
        "crates/antt-elab/prelude/Prim.antt",
        "`Axiom.antt` beside it",
    ] {
        assert!(
            primer.contains(prelude),
            "the primer no longer names {prelude}"
        );
    }
    assert!(primer.contains("`Nat.Find` is `port/collections/src/Nat/Find.antt`"));
    assert!(root().join("port/collections/src/Nat/Find.antt").is_file());
    // (a signature begins its line, after its marks, of which `pub` is the last, and the port has a dash for some of Lean's
    // underscores)
    assert!(primer.contains("Lean's `length_drop` is `length-drop`"));
    let nat = unbroken("lib/src/Nat.antt").expect("std.Nat");
    let unmarked = |l| {
        let marks = ["unfoldable ", "abbrev "];
        (marks.iter()).fold(l, |l: &str, mark| l.strip_prefix(mark).unwrap_or(l))
    };
    assert!(
        nat.lines()
            .any(|l| unmarked(l).starts_with("pub le-add_left : "))
    );
}
