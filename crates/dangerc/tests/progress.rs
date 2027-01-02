//! The progress argument under `--prove`: temporal obligations reach the
//! proof report with their explicit fairness and recovery assumptions, and a
//! run that disabled liveness has no progress argument at all.

#![cfg(unix)]

#[path = "support/start.rs"]
mod start;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// The sweep under a permanently failing S3 cleanup, reduced to one property,
/// one recovery assumption and one scalar invariant, all machine-checked.
const SWEEP: &str = r#"
variant whole_sweep_abort;
shared flagged: u8 = 0;   // the failure the sweep recorded
shared done: u8 = 0;      // the failed object, cleared only by recovery

proc sweep unfair {
    label attempt;
    fetch flagged += 2;
}

proc recovery_pass {
    label repair;
    store done = 1;
}

property the_failed_object_clears_after_recovery: flagged > 0 leads_to done == 1;
invariant the_failure_count_is_even: (flagged & 1) == 0;

expect [] => pass;
"#;

struct Project(PathBuf);

impl Project {
    fn new(label: &str, model: &str) -> Self {
        let path = std::env::temp_dir().join(format!("danger-progress-{label}-{}", std::process::id()));
        fs::create_dir(&path).unwrap();
        let p = Self(path);
        p.write("Cargo.toml", "[package]\nname='demo'\nversion='0.1.0'\nedition='2021'\n");
        p.write("src/main.rs", "fn main() {}");
        p.write("sweep.dg", model);
        p
    }

    fn write(&self, file: &str, text: &str) {
        let path = self.0.join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn cmd(&self) -> Command {
        let mut c = start::danger();
        c.current_dir(&self.0)
            .env("DANGER_HOME", Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
            .env("DANGER_TARGET_DIR", self.0.join("target"))
            .env("CARGO_TARGET_DIR", self.0.join("build"))
            .env("CARGO_NET_OFFLINE", "true")
            .env("XDG_CACHE_HOME", self.0.join("cache"));
        c
    }

    fn json(&self, args: &[&str], success: bool) -> String {
        let output = self.cmd().args(args).arg("--json").output().unwrap();
        result(output, success)
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn result(output: Output, success: bool) -> String {
    let text = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(if success { 0 } else { 2 }),
        "{text}\n{stderr}"
    );
    assert_eq!(text.lines().count(), 1, "{text}\n{stderr}");
    if success {
        assert!(text.contains(r#""outcome":"pass""#), "{text}");
        assert!(text.contains(r#""proof":{"#), "{text}");
    } else {
        assert!(text.contains(r#""outcome":"error","verdict":null"#), "{text}");
    }
    text
}

#[test]
fn the_proof_report_records_the_progress_argument() {
    let p = Project::new("record", SWEEP);
    let out = p.json(&["check", "sweep.dg", "--prove"], true);
    assert!(out.contains(r#""analysis":"progress","severity":"pass""#), "{out}");
    assert!(out.contains(r#""analysis":"unbounded","severity":"pass""#), "{out}");
    // The explicit assumptions the argument rests on, named in the report:
    assert!(out.contains("weak fairness for recovery_pass"), "{out}");
    assert!(out.contains("no fairness assumed for sweep"), "{out}");
    assert!(out.contains("in the coarse mode"), "{out}");
    // It states the limit of the argument in the same breath.
    assert!(out.contains("not a proof of unexplored behaviors"), "{out}");
}

#[test]
fn killing_liveness_kills_the_progress_argument() {
    let p = Project::new("no-live", SWEEP);
    let output = p
        .cmd()
        .env("DANGER_PROVE_WORK", "1")
        .args(["check", "sweep.dg", "--json", "--prove", "--", "--no-liveness"])
        .output()
        .unwrap();
    let out = String::from_utf8_lossy(&output.stdout).into_owned();
    assert_eq!(output.status.code(), Some(2), "{out}");
    assert!(out.contains(r#""outcome":"incomplete","verdict":null"#), "{out}");
    assert!(out.contains("property `the_failed_object_clears_after_recovery` has no progress argument"), "{out}");
    assert!(out.contains("no progress argument"), "{out}");
    assert!(out.contains("safety only"), "{out}");
}

#[test]
fn fine_mode_and_a_recovery_block_are_recorded() {
    let p = Project::new("fine", &format!("{SWEEP}\nrecovery {{}}\n"));
    let out = p.json(&["check", "sweep.dg", "--prove", "--fine"], true);
    assert!(out.contains(r#""analysis":"progress","severity":"pass""#), "{out}");
    assert!(out.contains("in the fine mode"), "{out}");
    assert!(out.contains("recovery: the 1 block the model declares at line"), "{out}");
}

/// One permanently failing S3 cleanup must not starve the healthy siblings,
/// the failed object clears only after recovery, and the mutant that aborts
/// the whole sweep is rejected.
#[test]
fn the_s3_cleanup_example_covers_failure_starvation_and_recovery() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join("examples").join("s3_cleanup.dg");
    let p = Project::new("s3", &fs::read_to_string(path).unwrap());
    let output = p.cmd().args(["test", "sweep.dg", "--json"]).output().unwrap();
    let out = String::from_utf8_lossy(&output.stdout).into_owned();
    assert_eq!(output.status.code(), Some(0), "{out}");
    assert!(out.contains(r#""passed":4,"failed":0"#), "{out}");

    let output = p
        .cmd()
        .args(["check", "sweep.dg", "--variant", "whole_sweep_abort", "--json"])
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains("LIVENESS VIOLATED: `healthy_siblings_are_not_starved`"), "{text}");
    assert!(
        text.contains("the system stops before the goal holds")
            || text.contains("a fair behavior cycles forever without reaching the goal"),
        "{text}"
    );
}

#[test]
fn variants_no_longer_block_the_induction() {
    let even = "variant changed;\nshared seq: u8 = 0;\nproc worker[i in 0..2] { if changed { fetch seq |= 2; } else { fetch seq += 2; } }\ninvariant even: (seq & 1) == 0;\nexpect [] => pass;";
    let p = Project::new("variants", even);
    let out = p.json(&["check", "sweep.dg", "--prove"], true);
    assert!(out.contains(r#""analysis":"unbounded","severity":"pass""#), "{out}");
    assert!(!out.contains(r#""analysis":"progress""#), "{out}");
}

/// The advice of a broken liveness claim names who waits, and the claim holds once it is followed.
#[test]
fn a_run_that_starves_a_process_names_it_and_what_settles_it() {
    let lock = "shared part: Mutex<u64> = 0;\n";
    let waiter = |goal: u64| {
        format!("proc waiter {{ let mut v: u64 = 0; loop {{ lock g = part {{ v = *g; }} if v == {goal} {{ break; }} label poll; }} label done; }}\nproperty ends: eventually waiter.at(done);\nexpect [] => pass;\n")
    };
    let one = format!("{lock}proc holder {{ lock g = part {{ *g = 1; }} }}\n{}", waiter(1));
    let two = format!("{lock}proc holder[i in 0..2] {{ lock g = part {{ *g += 1; }} }}\n{}", waiter(2));
    let either = format!("{lock}proc holder[i in 0..2] {{ if i == 1 {{ lock g = part {{ *g = 1; }} }} }}\n{}", waiter(1));
    let always = format!("{lock}proc holder {{ lock g = part {{ *g = 1; }} }}\nproc spin {{ let mut v: u64 = 0; loop {{ lock g = part {{ v = *g; }} label again; }} }}\nproperty set: eventually always *part == 1;\nexpect [] => pass;\n");
    let unfair = "shared x: Atomic<u64> = 0;\nproc setter unfair { store x = 1; }\nproc spin { loop { let v = load x; if v == 1 { break; } } label done; }\nproperty ends: eventually spin.at(done);\nexpect [] => pass;\n".to_string();
    let cases = [
        ("one", &one, "write `fair strong holder;`", format!("{one}fair strong holder;\n")),
        ("two", &two, "write `fair strong holder;`", format!("{two}fair strong holder;\n")),
        ("either", &either, "write `fair strong holder[1];`", format!("{either}fair strong holder[1];\n")),
        ("always", &always, "write `fair strong holder;`", format!("{always}fair strong holder;\n")),
        ("unfair", &unfair, "drop `unfair` on `setter`", unfair.replace(" unfair", "")),
    ];
    let run = |name: &str, source: &str| {
        let output = Project::new(name, source).cmd().args(["check", "sweep.dg"]).output().unwrap();
        String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned()
    };
    let check = |(name, source, advice, fixed): &(&str, &String, &str, String)| {
        let out = run(&format!("starves-{name}"), source);
        assert!(out.contains("WAITS: `") && out.contains("next: change the program so that") && out.contains(advice), "{name}: {out}");
        let out = run(&format!("starves-{name}-fixed"), fixed);
        assert!(out.contains("RESULT: PASS"), "{name}, fixed: {out}");
    };
    std::thread::scope(|s| cases.iter().for_each(|case| drop(s.spawn(|| check(case)))));
    let loops = "shared x: Atomic<u64> = 0;\nproc a { loop { store x = 1; store x = 2; } }\nproc b { loop { let v = load x; if v == 3 { break; } } label done; }\nproperty ends: eventually b.at(done);\nexpect [] => pass;\n";
    let out = run("starves-nobody", loops);
    assert!(out.contains("No `fair` line settles this") && out.contains("next: fix the program") && !out.contains("WAITS"), "{out}");
}

/// A bypass bound `W overtaken by E at most Y until D` is checked by the explorer and proved by induction, and a
/// variant that overtakes once more breaks it; `decreases` gives the measure of a promise.
#[test]
fn a_bypass_bound_is_checked_proved_and_broken_by_one_more() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/progress/bypass.dg");
    let p = Project::new("bypass", &fs::read_to_string(path).unwrap());
    let output = p.cmd().args(["test", "sweep.dg", "--json"]).output().unwrap();
    let out = String::from_utf8_lossy(&output.stdout).into_owned();
    assert_eq!(output.status.code(), Some(0), "{out}");
    assert!(out.contains(r#""failed":0"#), "{out}");
    let output = p.cmd().args(["prove", "sweep.dg"]).output().unwrap();
    let out = String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned();
    assert_eq!(output.status.code(), Some(0), "{out}");
    assert!(out.contains("invariant `bg_yields`: proved for runs of every length"), "{out}");
    assert!(out.contains("`served`") && !out.contains("`served` is not proved"), "{out}");
}

/// While a declared claim is not proved, a promise is still searched for in full, with that claim assumed: it
/// is proved `given` it, and says so. `waits` needs `never_n`, which is broken for other values of `N`; with
/// `N` held to 3 by a constraint, `never_n` is proved and `waits` rests on nothing.
#[test]
fn a_promise_is_proved_given_the_claims_that_are_not() {
    let open = "param N: u64 = 3;\nmodel { N = 3; }\nshared x: u64 = 0;\nproc grow { let mut i: u64 = 0; while i < 3 { let v: u64 = load x; store x = v + 2; i = i + 1; } }\nproc wait { loop { let v: u64 = load x; if v != N { break; } } label done; }\ninvariant never_n: x != N;\nproperty waits: eventually wait.at(done);\nexpect [] => pass;\n";
    let run = |name: &str, source: &str| {
        let output = Project::new(name, source).cmd().args(["prove", "sweep.dg", "--fresh"]).output().unwrap();
        (output.status.code(), String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned())
    };
    let (code, out) = run("given-open", open);
    assert_eq!(code, Some(1), "{out}");
    assert!(out.contains("`waits`: proved for runs of every length, only with N = 3, given `never_n`, which is not proved"), "{out}");
    let (code, out) = run("given-none", &open.replace("model { N = 3; }", "model { N = 3; constraint N == 3; }"));
    assert!(code != Some(1) && !out.contains("given `never_n`"), "{out}");
    assert!(out.contains("`waits`: proved for runs of every length"), "{out}");
}

#[test]
fn round4_spare_lemma_within_ticks_idle_and_dormant_soundness() {
    let run = |name: &str, source: &str| {
        let output = Project::new(name, source).cmd().args(["prove", "sweep.dg", "--fresh"]).output().unwrap();
        (output.status.code(), String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned())
    };

    let f1a = "shared x: u8 = 0;\nproc p { store x = 0; }\nlemma bogus: x == 99;\nproperty fake_live: true leads_to x == 99;\nexpect [] => pass;\n";
    let (code, out) = run("r4-f1a", f1a);
    assert!(matches!(code, Some(1 | 2)), "{out}");
    assert!(out.contains("lemma `bogus` is not proved"), "{out}");
    assert!(out.contains("given `bogus`, which is not proved"), "{out}");

    let f1b = "param N: u64 = 3;\nmodel { N = 3; }\nshared x: u64 = 0;\nshared y: u64 = 0;\nproc grow { let mut i: u64 = 0; while i < 3 { let v: u64 = load x; store x = v + 2; i = i + 1; } }\nproc wait { loop { let v: u64 = load x; if v != N { break; } } label done; }\nproc flipper { store y = 1; }\nlemma never_n: x != N;\ninvariant bad_y: y == 0;\nproperty waits: eventually wait.at(done);\nexpect [] => pass;\n";
    let (code, out) = run("r4-f1b", f1b);
    assert!(matches!(code, Some(1 | 2)), "{out}");
    assert!(out.contains("given `never_n`") && out.contains("not proved"), "{out}");

    let f2_bad1 = "shared ticks: u64 = 0;\nproc clk idle { loop { fetch ticks += 1; } }\nproperty p: ticks == 0 leads_to ticks >= 2 within 1 ticks;\nexpect [] => pass;\n";
    let (_code, out) = run("r4-f2-bad1", f2_bad1);
    assert!(out.contains("property `p` is not proved"), "{out}");

    let f2_bad0 = "shared ticks: u64 = 0;\nproc clk idle { loop { fetch ticks += 1; } }\nproperty p: ticks == 0 leads_to ticks >= 1 within 0 ticks;\nexpect [] => pass;\n";
    let (_code, out) = run("r4-f2-bad0", f2_bad0);
    assert!(out.contains("property `p` is not proved"), "{out}");

    let f2_ok = "shared ticks: u64 = 0;\nproc clk idle { loop { fetch ticks += 1; } }\nproperty p: ticks == 0 leads_to ticks >= 1 within 1 ticks;\nexpect [] => pass;\n";
    let (code, out) = run("r4-f2-ok", f2_ok);
    assert_eq!(code, Some(0), "{out}");
    assert!(out.contains("`p`: it comes at last"), "{out}");

    let f3a = "shared flag: Atomic<u64> = 1;\nshared tick: Atomic<u64> = 0;\nproc spinner { loop { load@relaxed flag until |v| v == 1; } }\nproc clk idle { loop { fetch tick += 1; } }\nproperty p: true leads_to tick >= 1;\nexpect [] => pass;\n";
    let (_code, out) = run("r4-f3a", f3a);
    assert!(out.contains("property `p` is not proved"), "{out}");

    let f3b = "#[derive(Clone, Copy)]\nenum Msg { Go }\nshared done: bool = false;\nshared x: u8 = 0;\nproc spinner { loop { store x = 1; } }\nproc sink idle mailbox<Msg> { loop { receive { Msg::Go => { store done = true; } } } }\nproc sender { send to sink: Msg::Go; }\nproperty p: true leads_to done;\nexpect [] => pass;\n";
    let (_code, out) = run("r4-f3b", f3b);
    assert!(out.contains("property `p` is not proved"), "{out}");

    let f3c = "shared done: bool = false;\nproc clk idle unfair { label s; }\nproc worker { store done = true; }\nproperty p: true leads_to done;\nexpect [] => pass;\n";
    let (_code, out) = run("r4-f3c", f3c);
    assert!(out.contains("property `p` is not proved"), "{out}");

    let f4 = "shared flag: bool = true;\nshared ran: bool = false;\nproc worker dormant { store ran = true; }\nproc main { let f = load flag; if f { return; } start worker; }\nproperty must_run: true leads_to ran;\nexpect [] => pass;\n";
    let (code, out) = run("r4-f4", f4);
    assert!(code != Some(0) && !out.contains("`must_run`: proved"), "{out}");
}
