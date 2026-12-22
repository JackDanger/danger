// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The `antt` command does not die of a kernel stack overflow, on core-format or surface
//! files: recursion deeper than the kernel thread's 1 GiB stack — a conversion millions of Church successors deep, the read-back and printing of
//! such a numeral — ends either in success or in the item's `[ResourceLimit]` rejection with the
//! "deep recursion" message, with an exit status and no "has overflowed its stack" abort
//! (`crates/antt-terms/src/stack.rs`). Which of the two it is depends on how the kernel recurses
//! (conversion run as an explicit machine would pass the comparison) and is deliberately not
//! pinned; the property is that the process answers.
//!
//! Kept out of `fixtures/`: the fixture oracles load every fixture four to six times on up to
//! sixteen large-stack threads, and a stack-exhausting program makes each thread that runs it
//! commit its whole gigabyte — a cost in resident memory this one process pays once instead.
//!
//! The deep runs lift the step limit (`--step-limit`): ten million successor comparisons are some
//! fifty-five million kernel steps, which the default of fifty million refuses (by a tenth: a saving
//! of steps in the kernel can turn that refusal, which the test's end asserts, into an acceptance) — the
//! right answer for a user, but this test is about the stack, so it must get past the counter.

mod common;

use std::process::Command;

/// smalltt's conv_eval prelude (bench/cross), cut to the naturals, plus ten-million-deep cases.
const SRC: &str = include_str!("../../../third_party/smalltt/deep_recursion.core.antt");

/// A product against a sum: the two never meet as applications of one definition to arguments
/// that agree, so both numerals are computed and compared successor by successor (the assertion
/// at the end, that the default step limit refuses a larger one, holds this to being long).
/// (smalltt's own pair, `n10M` against `n10Mb`, is two towers of `mul` over commuted factors. Since
/// conversion decides it near the bottom, at `mul n2 n5` against `mul n5 n2`, it
/// never goes deep.)
const CASE: &str = r"
convn10M : Eq {3} Nat n10M n10Ma
convn10M = refl {3} Nat n10M
";

/// The same program reads as surface syntax once the level-polymorphic `Eq`/`refl` are fixed at
/// one level (surface implicits are spelled differently) and each definition is marked `abbrev`, so that it
/// unfolds everywhere, as a definition of a core text does.
fn surface(core: &str) -> String {
    let text = core
        .replace(
            "Eq {α} : (A : Type α) → A → A → Type (α + 1)
Eq = λ A x y. (P : A → Type α) → P x → P y
refl {α} : (A : Type α) → (x : A) → Eq {α} A x x
refl = λ A x P px. px",
            "Eq3 : (A : Type 3) → A → A → Type 4
Eq3 = λ A x y. (P : A → Type 3) → P x → P y
refl3 : (A : Type 3) → (x : A) → Eq3 A x x
refl3 = λ A x P px. px",
        )
        .replace("Eq {3} Nat", "Eq3 Nat")
        .replace("refl {3} Nat", "refl3 Nat");
    (text.lines())
        .map(|l| match l.split_once(' ') {
            Some((_, rest)) if rest.starts_with(": ") => format!("abbrev {l}\n"),
            _ => format!("{l}\n"),
        })
        .collect()
}

/// No step limit to speak of: these runs are meant to reach the stack's.
const LIFTED: &str = "1000000000000";

fn run(args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(common::antt_program())
        .env(
            "ANTT_CACHE_DIR",
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // test neither reads another build's artifacts nor depends on which test ran first)
            option_env!("CARGO_TARGET_TMPDIR")
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .join(format!("antt-test-cache-{}", common::unique())),
        )
        .args(args)
        .output()
        .expect("running the antt binary");
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// Success, or the refusal at a resource limit — never a signal, never another error, and never
/// Rust's own panic or overflow lines on stderr. (The core path reports a rejection on stderr as
/// `rejected [ResourceLimit]`; the surface `check` lists it on stdout as `…: ResourceLimit: …`
/// with the verdict `out-of-stack`; `nf` says `not printed [ResourceLimit]`, and that the
/// normal form is nested too deep to compute or to print. Each exits 3: antt could not tell.)
fn answered(what: &str, (code, stdout, stderr): (Option<i32>, String, String)) {
    let both = format!("{stdout}{stderr}");
    let fine = match code {
        Some(0) => true,
        Some(3) => {
            both.contains("ResourceLimit")
                && (both.contains("deep recursion") || both.contains("nested too deep to "))
        }
        _ => false,
    };
    assert!(
        fine && !stderr.contains("panicked") && !stderr.contains("overflowed"),
        "{what}: exit {code:?}
--- stderr ---
{stderr}
--- stdout (first 300) ---
{stdout:.300}"
    );
}

#[test]
fn ten_million_deep_conversion_and_read_back_are_answered_not_aborted() {
    let dir = std::env::temp_dir().join(format!("antt-deep-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let prelude = dir.join("naturals.core.antt");
    let conv = dir.join("convn10M.core.antt");
    let (sprelude, sconv) = (dir.join("naturals.antt"), dir.join("convn10M.antt"));
    common::write(&prelude, SRC).unwrap();
    common::write(&conv, format!("{SRC}{CASE}")).unwrap();
    common::write(&sprelude, surface(SRC)).unwrap();
    common::write(&sconv, surface(&format!("{SRC}{CASE}"))).unwrap();
    let (prelude, conv) = (prelude.to_str().unwrap(), conv.to_str().unwrap());
    let (sprelude, sconv) = (sprelude.to_str().unwrap(), sconv.to_str().unwrap());
    // the prelude alone checks (nothing deep happens until a numeral is compared or printed)
    let (code, _, stderr) = run(&["check", prelude]);
    assert_eq!(code, Some(0), "{stderr}");
    // comparing n10M with n10Ma: ten million nested successor comparisons
    answered(
        "check convn10M",
        run(&["check", "--step-limit", LIFTED, "-j", "1", conv]),
    );
    // … and with a pool available (the deep item is still almost surely the calling thread's:
    // helpers start only for surplus ready work that this small file never offers)
    answered(
        "check -j 3 convn10M",
        run(&["check", "--step-limit", LIFTED, "-j", "3", conv]),
    );
    // reading n10M back to its normal form and printing it: ten million nested frames each
    answered(
        "nf n10M",
        run(&["nf", "--step-limit", LIFTED, prelude, "n10M"]),
    );
    // the same through the surface language's elaborator (the files agents actually write)
    let (code, stdout, stderr) = run(&["check", sprelude]);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    answered(
        "check convn10M.antt",
        run(&["check", "--step-limit", LIFTED, sconv]),
    );
    answered(
        "nf n10M (surface)",
        run(&["nf", "--step-limit", LIFTED, sprelude, "n10M"]),
    );
    // and under the DEFAULT limit the same at a hundred times the size is the step limit's located refusal
    // within seconds, on both paths — what a user who wrote this by accident gets
    let larger = format!("{SRC}{CASE}").replace("n1M = mul n10k n100", "n1M = mul n10k n10k");
    common::write(conv, &larger).unwrap();
    common::write(sconv, surface(&larger)).unwrap();
    for args in [vec!["check", "-j", "1", conv], vec!["check", sconv]] {
        let t0 = std::time::Instant::now();
        let (code, stdout, stderr) = run(&args);
        let both = format!("{stdout}{stderr}");
        assert_eq!(code, Some(3), "{both}");
        assert!(
            both.contains("ResourceLimit")
                && both.contains("stopped at the step limit (50000000 steps")
                && both.contains("--step-limit")
                && both.contains("`convn10M`"),
            "{both}"
        );
        let rent = "past 512 MiB new values count as steps";
        assert!(both.contains(rent), "{both}");
        assert!(
            // (the wall clock of another process on a machine that may be busy: a backstop only)
            t0.elapsed() < std::time::Duration::from_secs(300),
            "the default step limit answers in seconds, not {:?}",
            t0.elapsed()
        );
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// A `let` in the annotation of a `let`, a hundred thousand deep, standing as a type at the end of a
/// Π nest that has used up nearly all the stack. The sort judgment's `let` rule re-enters itself
/// there without passing `infer`, so it has a probe of its own. How many binders bring the stack
/// to its last megabyte depends on the build, so a range of them is tried, in steps narrower than
/// what that megabyte holds.
#[test]
fn lets_nested_in_annotations_at_the_end_of_the_stack_are_answered_not_aborted() {
    let dir = std::env::temp_dir().join(format!("antt-deep-lets-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let annotation = format!(
        "{}Type 1{}",
        "(let y : ".repeat(100_000),
        " = Type 0 in Type 1)".repeat(100_000)
    );
    for binders in (200_000..=400_000).step_by(10_000) {
        let names: Vec<String> = (0..binders).map(|k| format!("y{k}")).collect();
        let file = dir.join(format!("lets{binders}.core.antt"));
        common::write(
            &file,
            format!(
                "T : Type 1\nT = ({} : Type 0) → (let y : {annotation} = Type 0 in Type 0)\n",
                names.join(" ")
            ),
        )
        .unwrap();
        answered(
            &format!("{binders} binders"),
            run(&[
                "check",
                "--step-limit",
                LIFTED,
                "-j",
                "1",
                file.to_str().unwrap(),
            ]),
        );
        common::remove_file(&file).ok();
    }
    std::fs::remove_dir_all(&dir).ok();
}
