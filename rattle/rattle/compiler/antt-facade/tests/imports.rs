// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an author's import may do to a snippet.

use antt_facade::Files;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Term;

const PRELUDE: &str = "pub from Prim.Native.Nat use ℕ, ◌+◌, ◌≤◌

abbrev pub one : ℕ
one = 1
";

const SPECS: &str = "pub from Prim.Native.Nat use ℕ, ◌≤◌

pub data Light : Type 0 where
  red : Light
  green : Light

abbrev pub seven : ℕ
seven = 7

abbrev pub Any : ℕ → Type 0
Any _ = Unit

infix 4 ◌≈◌
abbrev pub ◌≈◌ : ℕ → ℕ → Type 0
◌≈◌ _ _ = Unit

infix 4 ◌≤◌+◌
abbrev pub ◌≤◌+◌ : ℕ → ℕ → ℕ → Type 0
◌≤◌+◌ _ _ _ = Unit

pub record Limit (A : Type 0) : Type 0 where
  pub most : ℕ

abbrev pub Fits : ⦃limit : Limit ℕ⦄ → ℕ → Type 0
Fits ⦃limit⦄ n = n ≈ limit.most

instance pub small : Limit ℕ
small = record { most = 5 }

instance pub large : Limit ℕ
large = record { most = 9 }

instance pub of_pair : {A : Type 0} → Limit (A × A)
of_pair = record { most = 2 }

instance pub at_level {u} : Unit {u}
at_level = tt
";

const LEVELS: &str = "mod Levels {ℓ} where

pub data Boxed : Type ℓ where
  red : Boxed

abbrev pub Has : Type ℓ → Type 0
Has _ = Unit

infix 4 ◌≈◌
abbrev pub ◌≈◌ : Type ℓ → Type ℓ → Type 0
◌≈◌ _ _ = Unit
";

const TERMS: &str = "from Prim.Native.Nat use ℕ, ◌≤◌
mod Terms {ℓ} (A : Type ℓ) (most : ℕ) where

abbrev pub limit : ℕ
limit = most

abbrev pub Given : Type ℓ
Given = A

abbrev pub Holds : A → Type 0
Holds _ = Unit

abbrev pub Within : (n : ℕ) → n ≤ most → Type 0
Within _ _ = Unit

infix 4 ◌≈◌
abbrev pub ◌≈◌ : A → A → Type 0
◌≈◌ _ _ = Unit
";

const SNIPPET: u32 = 7;
const IMPORT: u32 = 8;
const OTHER_SNIPPET: u32 = 9;

fn path(name: &str) -> Path {
    let mut path = Path::default();
    name.split('.').for_each(|part| path.push(part));
    path
}

/// Checks that `text` is a type, given `T x : Type 0`, under a generic that is also called `T`. The name `later` is withheld.
fn check(text: &str, import: impl FnOnce(&mut Module)) -> Result<(), (u32, String)> {
    let mut module = Module::default();
    module.open(path("Prelude"));
    module.use_module(path("Specs"));

    let (mut ty, mut body) = (Term::Universe(0), Term::snippet(text, 4, SNIPPET, ""));
    for name in ["x", "T", "T.1"] {
        ty = Term::pi(name, Term::Universe(0), ty);
        body = Term::lambda(name, body);
    }
    module.define("It", ty, body, false, 0);
    module.withhold(SNIPPET, "later");
    import(&mut module);

    let mut project = Project::default();
    for (id, name, text) in [
        (1, "Prelude", PRELUDE),
        (2, "Specs", SPECS),
        (3, "Levels", LEVELS),
        (4, "Terms", TERMS),
    ] {
        let mut files = Files::default();
        files.add("Lib.antt", text, id);
        project.add_files(&path(name), files);
    }
    project.add_module(&path("Own"), module);

    let (process, thread) = (std::process::id(), std::thread::current().id());
    let cache = std::env::temp_dir().join(format!("antt-imports-{process}-{thread:?}"));
    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    if report.is_accepted() {
        return Ok(());
    }
    let error = report.error(0);
    Err((error.location_id(), error.message().to_string()))
}

fn with_lines(lines: &[&str], text: &str) -> Result<(), (u32, String)> {
    with_generics("", lines, text)
}

fn with_generics(generics: &str, lines: &[&str], text: &str) -> Result<(), (u32, String)> {
    check(text, |module| {
        for (location_id, line) in (IMPORT..).zip(lines) {
            module.import_line(SNIPPET, line, generics, location_id);
        }
    })
}

fn with_items(items: &str, text: &str) -> Result<(), (u32, String)> {
    with_lines(&[&format!("from Specs use {items}")], text)
}

fn with_module(from: &str, name: &str, text: &str) -> Result<(), (u32, String)> {
    with_lines(&[&format!("use {from} as {name}")], text)
}

#[track_caller]
fn assert_refused(result: Result<(), (u32, String)>, at: u32, words: &str) {
    let (location_id, message) = result.unwrap_err();
    assert!(message.contains(words), "{message}");
    assert_eq!(location_id, at, "{message}");
}

#[test]
fn it_brings_items_and_modules() {
    with_items("Any as Fine, red, seven, ◌≈◌, ◌≤◌", "Fine seven × one ≈ 2").unwrap();
    with_module("Prelude", "own", "Specs.Any own.one").unwrap();
    with_items("Any as any?", "any? one").unwrap();
}

#[test]
fn it_brings_an_instance() {
    with_items("Fits, small", "Fits one").unwrap();
    with_items("Fits, at_level, of_pair, small", "Fits one").unwrap();

    assert_refused(with_items("Fits", "Fits one"), SNIPPET, "no instance");
    for items in ["Fits, large, small", "Fits, large, small as x"] {
        assert_refused(with_items(items, "Fits one"), SNIPPET, "two instances");
    }
}

#[test]
fn an_instance_serves_no_other_snippet() {
    let result = check("Fits one", |module| {
        module.import_line(SNIPPET, "from Specs use Fits, small", "", IMPORT);
        let body = Term::snippet("Specs.Fits one", 4, OTHER_SNIPPET, "");
        let body = Term::apply(Term::global(path("Own"), "It"), body);
        module.define("Later", Term::Universe(0), body, false, 0);
    });
    assert_refused(result, OTHER_SNIPPET, "no instance");
}

#[test]
fn it_gives_levels_to_a_module() {
    let items = "from Levels {(0 ⊔ 0) + 1} use Has, ◌≈◌";
    with_lines(&[items], "Has (Type 0) × Type 0 ≈ Type 0").unwrap();
    with_lines(&[items], "Has (Type 1)").unwrap_err();

    let module = "use Levels {1} as at_one";
    with_lines(&[module, module], "at_one.Has (Type 0)").unwrap();
    with_lines(&[module], "at_one.Has (Type 1)").unwrap_err();
}

#[test]
fn it_gives_terms_to_a_module() {
    let items = "from Terms ℕ (one + 1) use Within, ◌≈◌";
    with_lines(&[items], "(n : ℕ) (it : n ≤ 2) → Within n it × n ≈ n").unwrap();
    with_lines(&[items], "(n : ℕ) (it : n ≤ 3) → Within n it").unwrap_err();

    let module = "\n  use Terms {0} T\n    Specs.seven as at_T\n";
    with_generics("T.1", &[module], "(a : at_T.Given) → at_T.Holds a").unwrap();

    let chain = ["from Terms ℕ 5 use limit", "from Terms ℕ limit use Within"];
    with_lines(&chain, "(n : ℕ) (it : n ≤ 5) → Within n it").unwrap();
}

#[test]
fn nothing_captures_a_name_in_its_terms() {
    let holds = ["from Terms «T» 0 use Given, Holds"];
    with_generics("T.1", &holds, "let T = ℕ in (a : Given) → Holds a").unwrap();
    with_generics("T.1", &holds, "(a : T) → Holds a").unwrap_err();

    assert_refused(with_lines(&holds, "Given"), IMPORT, "not in scope");
    assert_refused(with_generics("T.2", &holds, "Given"), SNIPPET, "isn't in scope");

    // The snippet has a variable `x`, and `later` is withheld from it.
    let hidden = ["from Specs use seven as x, seven as later", "from Terms ℕ (x + later) use Within"];
    with_lines(&hidden, "(n : ℕ) (it : n ≤ 14) → Within n it").unwrap();

    // These don't use it.
    with_lines(&holds, "(Holds : ℕ) → Holds ≤ 1 {- Holds -}").unwrap();
    with_lines(&["from Terms T 0 use Holds as x"], "x").unwrap();
}

#[test]
fn its_terms_keep_their_columns() {
    let line = "\n  -- é\n  from\n    Terms ℕ (do ℕ.suc\n                  3) use Within\n";
    with_lines(&[line], "(n : ℕ) (it : n ≤ 4) → Within n it").unwrap();
}

#[test]
fn a_snippet_does_not_choose_its_terms() {
    let text = "(n : ℕ) (it : n ≤ 3) → Within n it";
    for line in [
        "from Terms ℕ _ use Within",
        "from Terms ℕ (let it : ℕ = _ in it) use Within",
        "from Terms ℕ use Within",
        "from Terms ℕ Prim.search use Within",
    ] {
        assert!(with_lines(&[line], text).is_err(), "{line}");
    }

    let proving = "from Terms ℕ (let it : one ≤ one = cc in 0) use limit";
    assert_refused(with_lines(&[proving], "limit ≤ 1"), IMPORT, "`cc`");

    let result = with_lines(&["from Specs 1 use Any"], "Any 1");
    assert_refused(result, IMPORT, "takes no terms");
}

#[test]
fn a_name_at_given_levels_has_no_second_meaning() {
    for lines in [
        ["from Levels {1} use Has", "from Levels {2} use Has"],
        ["from Levels {1} use Has", "from Levels use Has"],
        ["from Levels {1} use red", "from Specs use red"],
        ["from Levels {1} use ◌≈◌", "from Specs use ◌≈◌"],
        ["from Levels {1} use Has", "use Specs as Has"],
        ["use Levels {1} as it", "use Levels {2} as it"],
    ] {
        for lines in [lines, [lines[1], lines[0]]] {
            let result = with_lines(&lines, "Unit");
            assert_refused(result, IMPORT + 1, "already has a meaning");
        }
    }
}

#[test]
fn it_is_one_plain_line() {
    let names = antt_facade::names_in_import("\n  from A.«b» {m + 1, 0} use\n    c, -- d\n");
    assert_eq!((names.count(), names.get(0), names.get(2)), (3, "A.b", "m"));

    for text in [
        "",
        "pub from A use b",
        "unfoldable pub from A use b",
        "use A\nuse B",
        "from A use *",
        "from A from B use *",
        "from A use B.c",
        "use A.{B.{c}}",
        "from A-b use c",
        "from A {_} use b",
        "from A .. use b",
        "mod A",
    ] {
        assert_eq!(antt_facade::names_in_import(text).count(), 0, "{text}");
    }
}

#[test]
fn it_changes_no_meaning() {
    for items in [
        "seven as one",
        "seven as n, Any as n",
        "seven as Specs",
        "Any as IsProp",
        "seven as result",
        "seven as result?",
        "Any as one◌",
        "Any as ¬◌",
        "◌≤◌+◌",
    ] {
        assert_refused(with_items(items, "Unit"), IMPORT, "already has a meaning");
    }
    for name in ["Specs", "one", "Unit"] {
        let result = with_module("Prelude", name, "Unit");
        assert_refused(result, IMPORT, "already has a meaning");
    }
}

#[test]
fn a_refusal_says_what_has_the_name() {
    for (items, words) in [
        ("seven as one", "from the prelude"),
        ("seven as Specs", "as a module"),
        ("seven as Own", "as a library"),
        ("◌≈◌ as ◌+◌", "import its module"),
        ("seven as n-1", "import it `as n_1`"),
    ] {
        assert_refused(with_items(items, "Unit"), IMPORT, words);
    }
}

#[test]
fn it_hides_no_library() {
    with_module("Prelude", "Prelude", "Unit").unwrap();
    for name in ["Prelude", "Own", "Prim"] {
        let result = with_module("Specs", name, "Unit");
        assert_refused(result, IMPORT, "already has a meaning");
        let result = with_items(&format!("seven as {name}"), "Unit");
        assert_refused(result, IMPORT, "already has a meaning");
    }
}

#[test]
fn a_raw_name_is_refused() {
    let result = check("(«r#type» : ℕ) → «r#type» ≤ 1", |_| {});
    assert_refused(result, SNIPPET, "rename it");
}

#[test]
fn nor_does_a_variable() {
    check("(Prim : ℕ) → (Own : ℕ × ℕ) → Prim ≤ Own.0", |_| {}).unwrap();
    for text in ["(Prim : ℕ × ℕ) → Prim.0 ≤ 1", "(«Prim» : ℕ × ℕ) → Prim.0 ≤ 1"] {
        assert_refused(check(text, |_| {}), SNIPPET, "rename this variable");
    }
}

#[test]
fn it_passes_for_nothing_else() {
    assert_refused(with_items("seven as n-1", "Unit"), IMPORT, "mixes words");
    assert_refused(with_items("red as stop", "Unit"), IMPORT, "declared name");
    assert_refused(with_items("red as x", "Unit"), IMPORT, "declared name");
}

#[test]
fn a_name_of_the_source_hides_it() {
    with_items("seven as x", "x").unwrap();
    with_items("Any as x◌", "x").unwrap();
    let result = with_items("Any, seven as later", "Any later");
    assert_refused(result, SNIPPET, "not in scope");
}

#[test]
fn a_missing_name_is_reported_at_the_import() {
    assert_refused(with_items("eight", "Unit"), IMPORT, "doesn't export");
    assert_refused(with_module("Specs.No", "no", "Unit"), IMPORT, "Specs.No");
    assert_refused(with_module("Prim", "p", "Unit"), IMPORT, "can't import");
}

/// Checks a file and a generated module, above a library that passes on part of an indirect one.
fn accepts_above_indirect(file: &str, imported: &str) -> bool {
    let mut project = Project::default();
    for (name, text) in [("Low", SPECS), ("Own", file)] {
        let mut files = Files::default();
        files.add("Lib.antt", text, 1);
        project.add_files(&path(name), files);

        if name == "Low" {
            let mut passing = Module::default();
            passing.pass_on(path("Low"), "Light");
            project.add_module(&path("Middle"), passing);
            project.mark_indirect(&path("Low"));
        }
    }

    let mut module = Module::default();
    let body = Term::snippet("Light", 4, SNIPPET, "");
    module.define("It", Term::Universe(0), body, false, 0);
    module.import_line(SNIPPET, &format!("from {imported} use Light"), "", IMPORT);
    project.add_module(&path("Top"), module);

    let cache = std::env::temp_dir().join(format!("antt-indirect-{}", std::process::id()));
    antt_facade::check(project, cache.to_str().unwrap(), 2).is_accepted()
}

#[test]
fn it_names_no_indirect_library() {
    assert!(accepts_above_indirect("from Middle use Light\n", "Middle"));
    assert!(!accepts_above_indirect("from Low use Light\n", "Middle"));
    assert!(!accepts_above_indirect("from Middle use Light\n", "Low"));
}
