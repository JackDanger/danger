// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An abbreviation's twin and the cache. Which parameters a twin keeps is stored nowhere: a mention from inside the block lists the
//! question whether the twin's name is taken, a read of the abbreviation's body and one of the twin's interface. So when an edit changes the twin's body or
//! the parameters that it keeps, gives the abbreviation a twin or takes it away, or changes the block's own parameters, whoever mentions the
//! abbreviation has to be looked at again: in its file, in another, and two steps away.
//! Here one cache goes through a row of such edits, and after each the report with the cache is held to a report without.

mod common;

use std::path::Path;
use std::process::Command;

const TYPES: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data W : ℕ → Type 0 where
  mkW : (n : ℕ) → W n

pub data D : ℕ → Type 0 where
  mk : (n : ℕ) → D n

pub size : {n : ℕ} → W n → ℕ
size _ = zero

pub both : ℕ → ℕ → ℕ
both _ _ = zero

pub forget : {k : ℕ} → D k → ℕ
forget _ = zero

";

/// The module `A`: a block over `parameters`, and in it `up`, declared with `marks` and equal to `body`; `cite`, whose type mentions it; and `inside`, which is
/// well typed only if `up` computes to `suc n`.
fn a(parameters: &str, marks: &str, body: &str) -> String {
    format!(
        "{TYPES}mod _ {parameters} where\n  {marks} up : ℕ\n  up = {body}\n\n  \
         pub cite : D up\n  cite = mk up\n\n  pub inside : D up → D (suc n)\n  inside x = x\n"
    )
}

/// Readers in another module: of `up`, written at three arguments, and of the lemma `cite`, whose type holds the twin. The first two are well typed only if
/// `up` computes to `suc n`; `whatever-it-is` is as long as the block has three parameters.
const B: &str = "\
from p.A use ℕ, suc, W, D, up, cite

pub outside : (a : ℕ) (b : W a) (c : ℕ) → D (up a b c) → D (suc a)
outside a b c x = x

pub by-the-lemma : (a : ℕ) (b : W a) (c : ℕ) → D (suc a)
by-the-lemma a b c = cite a b c

pub whatever-it-is : (a : ℕ) (b : W a) (c : ℕ) → D (up a b c)
whatever-it-is a b c = cite a b c
";

/// Readers two steps away: they name nothing of `A`'s block.
const C: &str = "\
from p.A use ℕ, zero, suc, W, mkW, D, forget
from p.B use by-the-lemma, whatever-it-is

far : D (suc zero)
far = by-the-lemma zero (mkW zero) zero

far-whatever-it-is : ℕ
far-whatever-it-is = forget (whatever-it-is zero (mkW zero) zero)
";

/// Of each declaration of the three modules: its name, its status, the kernel's record of it, its steps, and the names of its auxiliary definitions.
fn rows(dir: &Path, with_the_cache: bool) -> Vec<[String; 5]> {
    let mut rows = Vec::new();
    for file in ["src/A.antt", "src/B.antt", "src/C.antt"] {
        let mut antt = Command::new(common::antt_program());
        antt.env("ANTT_CACHE_DIR", dir.join("cache")).arg("report");
        if !with_the_cache {
            antt.arg("--no-cache");
        }
        let out = antt.arg(dir.join(file)).output().expect("antt runs");
        let report: serde_json::Value =
            serde_json::from_slice(&out.stdout).expect("stdout is JSON");
        for d in report["declarations"].as_array().expect("declarations") {
            let auxiliary = d["auxiliary"].as_array().into_iter().flatten();
            let auxiliary: Vec<&str> = auxiliary
                .map(|a| a["name"].as_str().expect("a name"))
                .collect();
            rows.push([
                d["name"].as_str().expect("a name").to_string(),
                d["status"].as_str().expect("a status").to_string(),
                d["kernel"].to_string(),
                d["steps"].to_string(),
                auxiliary.join(" "),
            ]);
        }
    }
    rows
}

#[test]
fn after_each_edit_of_a_twins_abbreviation_the_cache_answers_as_a_check_from_scratch() {
    let dir = std::env::temp_dir().join(format!("antt-twin-cache-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    for (file, text) in [
        ("antt-project.json", r#"{"name":"p"}"#),
        ("src/Lib.antt", "pub mod A\npub mod B\npub mod C\n"),
        ("src/B.antt", B),
        ("src/C.antt", C),
    ] {
        std::fs::write(dir.join(file), text).unwrap();
    }
    let three = "(n : ℕ) (w : W n) (m : ℕ)";
    // (the first form, to which each edit goes back: `up` keeps `n` alone, and every declaration of the three modules is admitted)
    let first = (three, "abbrev pub", "suc n", true, true);
    // (each edit: the block's parameters, `up`'s marks and body, whether `up` then has a twin, and whether `inside` is then well typed)
    let edits = [
        // the same parameters kept, another body: the abbreviation's own body, `λ n w m. twin n`, does not move
        (three, "abbrev pub", "suc (suc n)", true, false),
        // one parameter more is kept, under readers that cited the twin at one
        (three, "abbrev pub", "both n m", true, false),
        // one fewer: none at all
        (three, "abbrev pub", "zero", true, false),
        // all are used: the twin goes
        (
            three,
            "abbrev pub",
            "both (both n m) (size w)",
            false,
            false,
        ),
        // abstract: the twin goes
        (three, "pub", "suc n", false, false),
        // no plain shorthand any more, with the same meaning: the twin goes
        (three, "abbrev pub", "let z = suc n in z", false, true),
        // the block gets a parameter, loses one, and has them in another order
        (
            "(n : ℕ) (w : W n) (m : ℕ) (k : ℕ)",
            "abbrev pub",
            "suc n",
            true,
            true,
        ),
        ("(n : ℕ) (w : W n)", "abbrev pub", "suc n", true, true),
        (
            "(m : ℕ) (n : ℕ) (w : W n)",
            "abbrev pub",
            "suc n",
            true,
            true,
        ),
    ];
    let steps = edits.into_iter().flat_map(|edit| [edit, first]);
    for (parameters, marks, body, has_a_twin, fits) in std::iter::once(first).chain(steps) {
        std::fs::write(dir.join("src/A.antt"), a(parameters, marks, body)).unwrap();
        let told = format!("mod _ {parameters}: {marks} up = {body}");
        let (warm, cold) = (rows(&dir, true), rows(&dir, false));
        assert_eq!(warm, cold, "{told}");
        let row = |name: &str| {
            (cold.iter().find(|r| r[0].rsplit('.').next() == Some(name)))
                .unwrap_or_else(|| panic!("{told}: {name}"))
        };
        let twin = row("up")[4].split(' ').any(|a| a.ends_with("up.@abbrev"));
        assert_eq!(twin, has_a_twin, "{told}");
        assert_eq!(row("cite")[1], "admitted", "{told}");
        assert_eq!(row("inside")[1] == "admitted", fits, "{told}");
        for name in ["whatever-it-is", "far-whatever-it-is"] {
            assert_eq!(
                row(name)[1] == "admitted",
                parameters == three,
                "{told}: {name}"
            );
        }
        if (parameters, marks, body) == (first.0, first.1, first.2) {
            assert!(cold.iter().all(|r| r[1] == "admitted"), "{told}: {cold:?}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}
