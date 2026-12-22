// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call of a tactic whose work runs away ends in words, through the built binary: the declaration is refused, the
//! exit status is 1 and not 3, nothing speaks of a limit of the run's, and a larger step limit changes nothing.

mod common;

use std::path::PathBuf;
use std::process::Command;

const TEXT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
    abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
    abbrev many : ℕ\nmany = MANY\n\n\
    abbrev spin : ℕ → ℕ\nspin zero = suc zero\nspin (suc n) = spin n\n\n\
    data Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q (suc n)\n\n\
    q-suc : (n : ℕ) → Q (suc n)\nq-suc n = q n\n\n\
    runs-away : Q (spin many)\nruns-away = search q-suc\n\n\
    of-type : (A : Type 0) → A → A\nof-type A a = a\n\n\
    the-inner-call : Q (spin many)\nthe-inner-call = search (of-type (Q (spin many)) (search q-suc))\n\n\
    after-it : ℕ\nafter-it = zero\n";

fn check(tag: &str, flags: &[&str]) -> (Option<i32>, String) {
    check_with(tag, flags, "")
}

fn check_with(tag: &str, flags: &[&str], more: &str) -> (Option<i32>, String) {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-test-breaks-off-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let file = dir.join("Away.antt");
    // 2 ^ 27
    let many = format!("{}suc zero{}", "dbl (".repeat(27), ")".repeat(27));
    common::write(&file, TEXT.replace("MANY", &many) + "\n" + more).unwrap();
    let out = Command::new(common::antt_program())
        .args(["check", "--no-cache"])
        .args(flags)
        .arg(&file)
        .output()
        .expect("antt runs");
    std::fs::remove_dir_all(&dir).ok();
    let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
    (out.status.code(), said.into_owned())
}

#[test]
fn it_is_refused_in_words_at_every_step_limit() {
    for (tag, flags) in [
        ("default", &[][..]),
        ("more-room", &["--step-limit", "200000000"][..]),
    ] {
        let (code, out) = check(tag, flags);
        assert_eq!(code, Some(1), "{tag}: {out}");
        assert!(
            out.contains("TacticRefused: in `runs-away`")
                && out.contains("`search` broke off: the call's work took more than 10000000 steps, not counting the elaboration of the terms that you wrote inside the call.")
                && out.contains("It stopped while deciding whether the hypotheses and `search`'s list `q-suc` prove the goal.")
                && out.contains("No `--step-limit` changes this count")
                && out.contains("give the call less to do: list the lemma that is meant, state the step in between, or write the term"),
            "{tag}: {out}"
        );
        for not_said in [
            "ResourceLimit",
            "could not tell",
            "verdict step-limit",
            "internal",
        ] {
            assert!(!out.contains(not_said), "{tag}: {not_said}: {out}");
        }
        assert!(out.contains("2 rejected"), "{tag}: {out}");
        // A call inside a call's text: the inner one broke off, and the refusal stands at its place.
        let (n, line) = (TEXT.lines().enumerate())
            .find(|(_, line)| line.starts_with("the-inner-call = "))
            .expect("the line is there");
        let column = line.find("(search q-suc)").expect("the inner call") + 2;
        let place = format!(
            "Away.antt:{}:{column}: TacticRefused: in `the-inner-call`",
            n + 1
        );
        assert!(out.contains(&place), "{tag}: {place}: {out}");
    }
}

/// `steps n` sets the ceiling for one call, and leaves the calls around it and after it as they were.
#[test]
fn a_call_of_search_caps_its_own_steps() {
    let more = "capped : Q (spin many)\ncapped = search q-suc steps 5000\n\n\
        abbrev some : ℕ\nsome = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))\n\n\
        too-few : Q (spin some)\ntoo-few = search q-suc steps 100\n\n\
        enough : Q (spin some)\nenough = search q-suc steps 100000\n\n\
        the-next : Q (suc zero) × Q (spin some)\nthe-next = (search q-suc steps 100, search q-suc)\n\n\
        no-more : Q (spin many)\nno-more = search q-suc steps 20000000\n";
    let (code, out) = check_with("steps", &[], more);
    assert_eq!(code, Some(1), "{out}");
    for said in [
        "in `capped`",
        "took more than 5000 steps",
        "The call's own `steps` sets this count",
        "in `too-few`",
        "took more than 100 steps",
        "in `no-more`",
        "took more than 20000000 steps",
        "5 rejected",
    ] {
        assert!(out.contains(said), "{said}: {out}");
    }
}

/// What a call read before it broke off is read by its declaration: after an edit there the call no longer breaks off, and another term is found.
#[test]
fn the_cache_knows_what_a_call_read_before_it_broke_off() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("breaks-off-cached");
    _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let (before, _) = TEXT.split_once("runs-away").expect("the text has it");
    let more = "dear : Q (spin many)\ndear = q zero\n\ncheap : Q (suc zero)\ncheap = q zero\n\nkeep : Q (suc zero) → ℕ\nkeep _ = zero\n\n\
        abbrev kept : ℕ\nkept = keep (first_of (search dear steps 3000, search cheap))\n\n\
        kept_is : Path ℕ kept (keep cheap)\nkept_is = λ _. kept\n";
    let many = format!("{}suc zero{}", "dbl (".repeat(12), ")".repeat(12));
    for (many, code) in [(&many[..], 0), ("zero", 1)] {
        let file = dir.join("Away.antt");
        common::write(&file, before.replace("MANY", many) + more).unwrap();
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .arg("check")
            .arg(&file)
            .output()
            .expect("antt runs");
        let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(code), "{said}");
        assert_eq!(said.contains("in `kept_is`"), code == 1, "{said}");
    }
}

/// `assumption` has no ceiling. At the run's limit the refusal says what it was comparing.
#[test]
fn assumption_at_a_limit_says_what_it_compared() {
    let more = "at-hand : (s : ℕ) → Path ℕ s (spin many) → Path ℕ s (spin many)\nat-hand s h = assumption\n";
    let (code, out) = check_with("at-hand", &["--step-limit", "1000000"], more);
    assert_eq!(code, Some(3), "{out}");
    for said in ["for `assumption`", "in place of the call"] {
        assert!(out.contains(said), "{said}: {out}");
    }
}

/// Where the run's own limit lies below the ceiling, it is the run's limit that is met, and antt could not tell.
#[test]
fn a_step_limit_below_the_ceiling_is_the_runs_own() {
    let (code, out) = check("less-room", &["--step-limit", "1000000"]);
    assert_eq!(code, Some(3), "{out}");
    assert!(
        out.contains("ResourceLimit") && !out.contains("broke off"),
        "{out}"
    );
}
