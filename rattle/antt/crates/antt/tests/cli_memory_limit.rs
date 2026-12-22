// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `--memory-limit SIZE` through the built binary: a
//! declaration or core item whose values outgrow SIZE is refused in words that name the flag; SIZE
//! needs its unit, and anything else is a usage error that says what to write; `antt help`
//! describes the flag; and under it the cache is neither read nor written.

mod common;

use antt_terms::store::Limits;
use common::summary;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A directory of this test's own under cargo's target tmp dir, not yet created.
fn fresh(tag: &str) -> PathBuf {
    option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-test-memory-limit-{tag}-{}", common::unique()))
}

fn antt(cache: &Path, args: &[&str]) -> Output {
    Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", cache)
        .args(args)
        .output()
        .expect("antt runs")
}

fn text(o: &Output) -> (String, String) {
    (
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
    )
}

/// The kernel's refusal at a limit of 1 MiB, up to the remedy.
fn refusal_at_1_mib() -> String {
    format!(
        "the task's values outgrew the memory limit (1MiB per task; the default is {}GiB): if the computation is genuinely this large, raise the limit",
        Limits::DEFAULT_MAX_BYTES >> 30
    )
}

/// What the command says after such a refusal: the refusal itself names no flag.
const THE_FLAG: &str = "; `--memory-limit SIZE` sets the memory limit";

/// `big` compares 81,920 spelled as `double x` and as `x + x` (x = 40,960): different heads, equal
/// only as normal forms, so both numerals are built. That and `x`'s normal form each take many
/// times the 1 MiB the tests allow, in a release build's smaller rows too; every other
/// declaration takes a few KiB.
const SURFACE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\nabbrev double : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\nabbrev ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\nabbrev x : ℕ\nx = double (double (double (double (double (double (double (double (double (double (double (double ten)))))))))))\n\nabbrev big : Id {0} ℕ (double x) (x + x)\nbig = refl\n\nabbrev small : Id {0} ℕ (suc zero + suc zero) (suc (suc zero))\nsmall = refl\n";

/// A declaration whose values outgrow `--memory-limit` is that declaration's located
/// `ResourceLimit` rejection naming the limit and the flag, in the report and in `check`'s text,
/// and the declarations after it are still checked. The same file is accepted under the default
/// limit and under a larger one. The flag is taken before or after FILE, beside `--step-limit`.
#[test]
fn memory_limit_refuses_the_expensive_declaration_only() {
    let dir = fresh("surface");
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let file = dir.join("m.antt");
    common::write(&file, SURFACE).unwrap();
    let file = file.to_str().unwrap();
    let cache = dir.join("cache");
    // the default limit, and one given in GiB: everything is admitted
    for flags in [&[][..], &["--memory-limit", "1GiB"][..]] {
        let out = antt(&cache, &[&["check"], flags, &[file]].concat());
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {:?}", text(&out));
    }
    // 1 MiB: `big` is refused at its name, `small` after it is admitted
    let out = antt(&cache, &["report", "--memory-limit", "1MiB", file]);
    assert_eq!(out.status.code(), Some(3), "{:?}", text(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let decls = doc["declarations"].as_array().expect("declarations");
    let by_name = |n: &str| decls.iter().find(|d| d["name"] == n).expect(n);
    assert_eq!(by_name("big")["status"], "rejected");
    let err = &by_name("big")["errors"][0];
    assert_eq!(err["kind"], "ResourceLimit");
    let msg = err["message"].as_str().unwrap();
    assert!(
        msg.contains(&refusal_at_1_mib()) && msg.ends_with(THE_FLAG),
        "{msg}"
    );
    // (the one-line summary is cut to a length: the remedy has to come before the cut)
    let summary = err["summary"].as_str().unwrap();
    assert!(summary.contains("raise the limit"), "{summary}");
    assert_eq!(
        err["span"]["start"],
        serde_json::json!([20, 8]),
        "located at `big`, after its mark"
    );
    for admitted in ["ℕ", "◌+◌", "double", "ten", "x", "small"] {
        assert_eq!(by_name(admitted)["status"], "admitted", "{admitted}");
    }
    // the text front door says the same, wherever the flag stands
    for args in [
        &["check", "--memory-limit", "1MiB", file][..],
        &["check", file, "--memory-limit", "1MiB"][..],
        &[
            "check",
            "--memory-limit",
            "1MiB",
            "--step-limit",
            "10000000",
            file,
        ][..],
        &[
            "check",
            "--step-limit",
            "10000000",
            "--memory-limit",
            "1MiB",
            file,
        ][..],
        &[
            "report",
            "--step-limit",
            "10000000",
            "--memory-limit",
            "1MiB",
            file,
        ][..],
    ] {
        let out = antt(&cache, args);
        let (stdout, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(3), "{args:?}: {stdout}{stderr}");
        assert!(
            stdout.contains(&refusal_at_1_mib()) && stdout.contains(THE_FLAG),
            "{args:?}: {stdout}{stderr}"
        );
    }
    let (stdout, _) = text(&antt(&cache, &["check", "--memory-limit", "1MiB", file]));
    assert!(
        stdout.contains(":20:8: ResourceLimit: ")
            && stdout.contains("in `big`")
            && stdout.contains(&format!(
                "{THE_FLAG} — what to try: docs/slow-checks.md in antt's source tree"
            )),
        "{stdout}"
    );
    // a normal form is a task too: `x` is admitted under 1 MiB (nothing unfolds it), and
    // computing its constructors is what outgrows the limit
    let out = antt(&cache, &["nf", "--memory-limit", "1MiB", file, "x"]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(3), "{stdout}{stderr}");
    assert!(
        stderr.contains("not printed [ResourceLimit]")
            && stderr.contains(&refusal_at_1_mib())
            && stderr.contains(THE_FLAG),
        "{stdout}{stderr}"
    );
    let out = antt(&cache, &["nf", "--memory-limit", "1GiB", file, "ten"]);
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    std::fs::remove_dir_all(&dir).ok();
}

/// `antt check DIR` hands the limit to its libraries' sessions: the same module, in a project, is
/// refused at 1 MiB in the same words and accepted at 1 GiB.
#[test]
fn memory_limit_reaches_a_project_s_modules() {
    let dir = fresh("project");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    common::write(dir.join("antt-project.json"), r#"{"name":"lib"}"#).unwrap();
    common::write(dir.join("src/M.antt"), SURFACE).unwrap();
    let cache = dir.join("cache");
    let project = dir.to_str().unwrap();
    let out = antt(&cache, &["check", "--memory-limit", "1GiB", project]);
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    let out = antt(&cache, &["check", "--memory-limit", "1MiB", project]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(3), "{stdout}{stderr}");
    assert!(
        format!("{stdout}{stderr}").contains(&refusal_at_1_mib()),
        "{stdout}{stderr}"
    );
    std::fs::remove_dir_all(&dir).ok();
}

/// Church numerals in the core format. `big` compares 100 × 1,000 with 500 × 200: one head whose
/// arguments are not convertible pair by pair, and that share no factor's comparison, so
/// both are built, many times 1 MiB of values in any build. Every other item takes a few KiB.
const CORE: &str = "Nat : Type 3\nNat = (N : Type 2) → (N → N) → N → N\nmul : Nat → Nat → Nat\nmul = λ a b N s z. a N (b N s) z\nEq {α} : (A : Type α) → A → A → Type (α + 1)\nEq = λ A x y. (P : A → Type α) → P x → P y\nrefl {α} : (A : Type α) → (x : A) → Eq {α} A x x\nrefl = λ A x P px. px\nn2 : Nat\nn2 = λ N s z. s (s z)\nn5 : Nat\nn5 = λ N s z. s (s (s (s (s z))))\nn10 : Nat\nn10 = mul n2 n5\nn100 : Nat\nn100 = mul n10 n10\nn1k : Nat\nn1k = mul n10 n100\nn100k : Nat\nn100k = mul n100 n1k\nn100kb : Nat\nn100kb = mul (mul n5 n100) (mul n2 n100)\nbig : Eq {3} Nat n100k n100kb\nbig = refl {3} Nat n100k\n";

/// The same for a core-format file, under `check` and `print`: the item that outgrows the limit is
/// refused in the same words, and the file is accepted at the default and at 1 GiB. So is `nf` of
/// a numeral, which has to be built whatever conversion does.
#[test]
fn memory_limit_applies_to_a_core_file_s_items() {
    let dir = fresh("core");
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let file = dir.join("c.core.antt");
    common::write(&file, CORE).unwrap();
    let file = file.to_str().unwrap();
    for flags in [&[][..], &["--memory-limit", "1GiB"][..]] {
        let out = antt(&dir, &[&["check"], flags, &[file]].concat());
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {:?}", text(&out));
    }
    for cmd in ["check", "print"] {
        let out = antt(&dir, &[cmd, "--memory-limit", "1MiB", file]);
        let (stdout, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(3), "{cmd}: {stdout}{stderr}");
        assert!(
            stderr.contains(&format!("in the check of `big`: {}", refusal_at_1_mib()))
                && stderr.contains(THE_FLAG)
                && stderr.contains("rejected [ResourceLimit]"),
            "{cmd}: {stdout}{stderr}"
        );
    }
    // (without `big`, at which a core file's check would stop)
    let numerals = dir.join("n.core.antt");
    common::write(&numerals, CORE.split("big : ").next().unwrap()).unwrap();
    let numerals = numerals.to_str().unwrap();
    let out = antt(&dir, &["nf", "--memory-limit", "1MiB", numerals, "n100k"]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(3), "{stdout}{stderr}");
    assert!(
        stderr.contains(&refusal_at_1_mib())
            && stderr.contains(THE_FLAG)
            && stderr.contains("not printed [ResourceLimit]"),
        "{stdout}{stderr}"
    );
    let out = antt(&dir, &["nf", "--memory-limit", "1GiB", numerals, "n10"]);
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    std::fs::remove_dir_all(&dir).ok();
}

/// SIZE is a positive whole number with its unit, in the argument after the flag. Anything else
/// is a usage error (exit 2) that says what to write, and so is the flag given twice; nothing is
/// checked. The commands that check nothing under limits of the user's do not take the flag.
#[test]
fn a_malformed_memory_limit_is_a_usage_error_that_says_what_to_write() {
    let dir = fresh("usage");
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let file = dir.join("m.antt");
    common::write(&file, SURFACE).unwrap();
    let file = file.to_str().unwrap();
    let says_what_to_write = format!(
        "antt: --memory-limit takes a positive whole number with its unit, MiB or GiB, as the next argument: `--memory-limit 16GiB` (the default is {}GiB)",
        Limits::DEFAULT_MAX_BYTES >> 30
    );
    let refused = |args: &[&str], words: &str| {
        let out = antt(&dir, args);
        let (stdout, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {stdout}{stderr}");
        assert_eq!(stderr.trim_end(), words, "{args:?}");
        assert!(stdout.is_empty(), "{args:?}: {stdout}");
    };
    // (`report` reads its arguments in one place, the other five commands in another)
    for cmd in ["check", "report"] {
        for bad in [
            "8589934592",
            "16",
            "16G",
            "16GB",
            "16gib",
            "16 GiB",
            "16KiB",
            "16TiB",
            "+16GiB",
            "-16GiB",
            "1.5GiB",
            "0x10GiB",
            "0GiB",
            "0MiB",
            "GiB",
            "",
            "lots",
            // 2³⁴ GiB is 2⁶⁴ bytes
            "17179869184GiB",
            "99999999999999999999GiB",
        ] {
            refused(&[cmd, "--memory-limit", bad, file], &says_what_to_write);
        }
        // SIZE left out, joined on with `=`, or parted from the flag by a switch
        refused(&[cmd, "--memory-limit", file], &says_what_to_write);
        refused(&[cmd, file, "--memory-limit"], &says_what_to_write);
        refused(&[cmd, "--memory-limit=16GiB", file], &says_what_to_write);
        refused(
            &[cmd, "--memory-limit", "--no-cache", "16GiB", file],
            &says_what_to_write,
        );
    }
    for cmd in ["check", "report", "nf", "type", "print"] {
        refused(&[cmd, "--memory-limit", "16", file], &says_what_to_write);
        refused(
            &[
                cmd,
                "--memory-limit",
                "1GiB",
                file,
                "--memory-limit",
                "2GiB",
            ],
            "antt: --memory-limit given twice",
        );
    }
    refused(
        &["nf", "--memory-limit", "1GiB", file, "--memory-limit"],
        "antt: --memory-limit given twice",
    );
    // the largest SIZE there is, one MiB short of 2⁶⁴ bytes, is taken
    let out = antt(
        &dir,
        &["type", "--memory-limit", "17592186044415MiB", file, "ten"],
    );
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    // info, lsp and fmt do not take the flag
    for args in [
        &["info", "--memory-limit", "1GiB", &format!("{file}:1:1")][..],
        &["lsp", "--memory-limit", "1GiB"][..],
        &["fmt", "--memory-limit", "1GiB", "--check", file][..],
    ] {
        let out = antt(&dir, args);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {:?}", text(&out));
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// `antt help` names the flag on every command that takes it and says what SIZE is; the defaults
/// it states for the two limits are the kernel's.
#[test]
fn help_describes_the_flag() {
    let out = antt(&fresh("help"), &["help"]);
    let (help, _) = text(&out);
    assert_eq!(out.status.code(), Some(0));
    // check, print, nf, type, report of a file and of a folder, and interface
    assert_eq!(help.matches("[--memory-limit SIZE]").count(), 7, "{help}");
    assert!(Limits::DEFAULT_MAX_BYTES.is_multiple_of(1 << 30));
    assert!(
        help.contains("--step-limit N, --memory-limit SIZE: ")
            && help.contains(&format!("(default {};", Limits::DEFAULT_MAX_STEPS))
            && help.contains(&format!("(default {}GiB)", Limits::DEFAULT_MAX_BYTES >> 30))
            && help.contains("MiB or GiB: 16GiB, 512MiB"),
        "{help}"
    );
}

/// Every file under `dir` with its bytes, sorted by path; empty if there is no such directory.
fn files_under(dir: &Path) -> Vec<(PathBuf, Vec<u8>)> {
    let mut out = Vec::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_dir() {
                todo.push(p);
            } else {
                let bytes = std::fs::read(&p).expect("readable");
                out.push((p, bytes));
            }
        }
    }
    out.sort();
    out
}

/// `--memory-limit` leaves the cache on (docs/packaging.md §4.3a): a run under a
/// smaller limit than the default fills it and the next loads every module;
/// so does a plain run, whose limit is above what the files state. A run
/// under a still smaller limit passes the files over, elaborates the modules, and leaves files
/// that serve all three.
#[test]
fn a_memory_limit_leaves_the_cache_on() {
    let stdlib = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let stdlib = stdlib.to_str().unwrap();
    let cache = fresh("cache");
    let checked = |flags: &[&str]| {
        let out = antt(&cache, &[&["check"], flags, &[stdlib]].concat());
        let (_, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {stderr}");
        summary(&stderr)
    };
    const FOUR: &[&str] = &["--memory-limit", "4GiB"];
    const TWO: &[&str] = &["--memory-limit", "2GiB"];
    let (modules, loaded, admitted) = checked(FOUR);
    assert!(modules > 1 && loaded == 0 && admitted > 0);
    assert!(files_under(&cache).len() >= modules);
    let all = (modules, modules, admitted);
    assert_eq!(checked(FOUR), all);
    assert_eq!(checked(&[]), all);
    assert_eq!(checked(TWO), (modules, 0, admitted));
    for flags in [TWO, FOUR, &[]] {
        assert_eq!(checked(flags), all, "{flags:?}");
    }
    // a single file's imports likewise
    let hlevel = format!("{stdlib}/src/HLevel.antt");
    let origins = |flags: &[&str]| -> Vec<String> {
        let out = antt(&cache, &[&["report"], flags, &[&hlevel]].concat());
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {:?}", text(&out));
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("JSON");
        (doc["modules"].as_array().expect("modules").iter())
            .map(|m| m["origin"].to_string())
            .collect()
    };
    let (plain, limited, off) = (origins(&[]), origins(TWO), origins(&["--no-cache"]));
    assert!(!plain.is_empty() && plain != off, "{plain:?}");
    assert_eq!(limited, plain);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A comparison that must wait is kept in the elaborator's own list, and to post one costs few steps. Here two types of 2²⁴ leaves each are compared part by part, and at every leaf
/// another pair waits for the blank `k`. The list's growth counts against the task's memory.
#[test]
fn what_the_elaborator_posts_counts_against_the_memory_limit() {
    let lets = |x: &str| -> String {
        (1..=24)
            .map(|n| {
                format!(
                    "let {x}{n} : Bits → Type 0 = λ u. Two ({x}{p} (o u)) ({x}{p} (i u)) in ",
                    p = n - 1
                )
            })
            .collect()
    };
    let src = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bits : Type 0 where\n  e : Bits\n  o : Bits → Bits\n  i : Bits → Bits\n\n\
         abbrev at : ℕ → Bits → Bits\nat zero u = e\nat (suc n) u = u\n\ndata C : Bits → Type 0 where\n\n\
         data Two (A : Type 0) (B : Type 0) : Type 0 where\n\n\
         data EqT (X : Type 0) : Type 0 → Type 1 where\n  reflT : EqT X X\n\n\
         abbrev t : ℕ\nt = let k : ℕ = _ in let A0 : Bits → Type 0 = λ u. C (at k u) in {}\
         let B0 : Bits → Type 0 = λ u. C u in {}let w : EqT (A24 e) (B24 e) = reflT in zero\n\n\
         abbrev after : ℕ\nafter = zero\n",
        lets("A"),
        lets("B")
    );
    let dir = fresh("posted");
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let file = dir.join("m.antt");
    common::write(&file, src).unwrap();
    let out = antt(
        &dir.join("cache"),
        // (what the limit does not see would fill the process first)
        &[
            "report",
            "--memory-limit",
            "256MiB",
            "--process-memory",
            "640MiB",
            "--step-limit",
            "1000000000",
            file.to_str().unwrap(),
        ],
    );
    assert_eq!(out.status.code(), Some(3), "{:?}", text(&out));
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let decls = doc["declarations"].as_array().expect("declarations");
    let by_name = |n: &str| decls.iter().find(|d| d["name"] == n).expect(n);
    let err = &by_name("t")["errors"][0];
    assert_eq!(err["kind"], "ResourceLimit");
    let msg = err["message"].as_str().unwrap();
    assert!(
        msg.contains("outgrew the memory limit (256MiB per task"),
        "{msg}"
    );
    assert_eq!(by_name("after")["status"], "admitted");
}
