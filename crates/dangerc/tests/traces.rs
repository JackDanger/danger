//! Replay observed implementation traces against their models
//! through the real CLI. The expected first-illegal-transition reports come
//! from the traces under examples/traces/.
#![cfg(unix)]
#[path = "support/start.rs"]
mod start;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Suite(PathBuf);

impl Suite {
    fn new(label: &str) -> Self {
        let path = std::env::temp_dir().join(format!("danger-traces-{label}-{}", std::process::id()));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn run(&self, args: &[&str]) -> (i32, String, String) {
        let output = self.command().args(args).output().unwrap();
        (
            output.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&output.stdout).into_owned(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    }

    fn command(&self) -> Command {
        let mut c = start::danger();
        c.env("DANGER_HOME", Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
            .env("DANGER_TARGET_DIR", self.0.join("target"))
            .env("CARGO_TARGET_DIR", self.0.join("build"))
            .env("CARGO_NET_OFFLINE", "true");
        c
    }
}

impl Drop for Suite {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn model(name: &str) -> String {
    root().join("examples").join(name).to_string_lossy().into_owned()
}

fn trace(name: &str) -> String {
    root().join("examples").join("traces").join(name).to_string_lossy().into_owned()
}

const QUORUM: &str = "quorum_ack.dg";
const STALE: &str = "stale_generation.dg";

fn replayed(text: &str) -> bool {
    text.contains("RESULT: PASS") && text.contains("It is one recorded behavior")
}

#[test]
fn a_complete_observed_trace_replays_against_its_model() {
    let s = Suite::new("legal");
    let (code, out, err) = s.run(&[
        "check", &model(QUORUM), "--trace", &trace("quorum_ack.json"),
    ]);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(replayed(&out), "{out}\n{err}");
    let (code, out, _) = s.run(&[
        "check", &model(STALE), "--trace", &trace("stale_generation.json"),
    ]);
    assert_eq!(code, 0, "{out}");
    assert!(replayed(&out), "{out}");
}

#[test]
fn the_first_illegal_transition_names_its_location_and_states() {
    let s = Suite::new("illegal");
    let (code, out, _) = s.run(&[
        "check", &model(STALE), "--variant", "stale_release",
        "--trace", &trace("stale_generation.json"),
    ]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("TRACE VIOLATED: `trace_9`"), "{out}");
    assert!(
        out.contains("is recorded moving from `line 26: cas_weak owner : mine => 255;`"),
        "{out}"
    );
    assert!(out.contains("and the model has it at `line 24: store owner = 255;`"), "{out}");
    assert!(out.contains("Before:"), "{out}");
    assert!(out.contains("After (the move the model can make instead):"), "{out}");
    // the takeover it must survive, in the before state
    assert!(out.contains("moved = 1\n"), "{out}");

    let (code, out, _) = s.run(&[
        "check", &model(QUORUM), "--variant", "late_reuse",
        "--trace", &trace("quorum_ack.json"),
    ]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("ASSERTION FAILED"), "{out}");
    assert!(out.contains("counts while insert"), "{out}");
    assert!(out.contains("The replayed trace panics on its recorded step"), "{out}");
}

#[test]
fn a_missing_observation_is_inconclusive_and_never_a_pass() {
    let s = Suite::new("partial");
    let (code, out, _) = s.run(&[
        "check", &model(QUORUM), "--trace", &trace("quorum_ack.partial.json"),
    ]);
    assert_eq!(code, 2, "{out}");
    assert!(out.contains("INCONCLUSIVE: the observation ends before the model does"), "{out}");
    assert!(out.contains("inconclusive, not a pass"), "{out}");
    // The JSON outcome must not read as a pass either.
    let (_, out, _) = s.run(&[
        "check", &model(QUORUM), "--trace", &trace("quorum_ack.partial.json"), "--json",
    ]);
    assert!(out.contains(r#""outcome":"incomplete""#), "{out}");
    assert!(!out.contains(r#""outcome":"pass""#), "{out}");
}

#[test]
fn the_recorded_atomicity_mode_must_match_the_selection() {
    let s = Suite::new("mode");
    let (code, _, err) = s.run(&[
        "check", &model(QUORUM), "--fine", "--trace", &trace("quorum_ack.json"),
    ]);
    assert_eq!(code, 4, "{err}");
    assert!(
        err.contains("recorded under coarse atomicity, but this run selected fine"),
        "{err}"
    );
}

#[test]
fn the_trace_is_reported_in_json_and_single_use_only() {
    let s = Suite::new("plumbing");
    let (_, out, _) = s.run(&[
        "check", &model(QUORUM), "--trace", &trace("quorum_ack.json"), "--json",
    ]);
    assert!(out.contains(r#""trace":""#) && out.contains("examples/traces/quorum_ack.json"), "{out}");
    assert!(out.contains(r#""outcome":"pass""#), "{out}");

    // --prove and a recorded trace answer different questions.
    let (code, _, err) = s.run(&["check", &model(QUORUM), "--prove", "--trace", &trace("quorum_ack.json")]);
    assert_eq!(code, 4, "{err}");
    assert!(err.contains("--prove proves every schedule"), "{err}");

    // --trace is a check option on a .dg model, not a test or explorer flag.
    let (code, _, err) = s.run(&["test", &model(QUORUM), "--trace", &trace("quorum_ack.json")]);
    assert_eq!(code, 4, "{err}");
    assert!(err.contains("--trace replays one observed schedule"), "{err}");
    // A missing trace file is refused before any replay runs.
    let (code, _, err) = s.run(&["check", &model(QUORUM), "--trace", &trace("nowhere.json")]);
    assert_ne!(code, 0, "{err}");
    assert!(err.contains("--trace needs the path"), "{err}");
}

#[test]
fn sim_shrinks_faults_and_replays_the_same_choice_without_enumerating_the_domain() {
    let s = Suite::new("sim");
    let dir = &s.0;
    let file = dir.join("crash.dg");
    fs::write(&file, r#"
        shared tick: u64 = 0;
        shared bad: u64 = 0;
        proc clock { loop { fetch tick += 1; } }
        proc crash { let n: u64 = choose(1u64..1000000000000u64); store bad = n; }
        invariant safe: bad == 0;
    "#).unwrap();
    let file = file.to_str().unwrap();
    let one = dir.join("one.json");
    let two = dir.join("two.json");
    for target in [&one, &two] {
        let (code, out, err) = s.run(&[
            "sim", file, "--fault", "8:crash", "--fault", "9:crash", "--seed", "7", "--write-trace", target.to_str().unwrap(),
        ]);
        assert_eq!(code, 1, "{out}\n{err}");
        assert!(out.contains("INVARIANT VIOLATED: `safe`"), "{out}");
        assert!(out.contains("reduced to 2 steps"), "{out}");
    }
    assert_eq!(fs::read(&one).unwrap(), fs::read(&two).unwrap());
    let (code, out, err) = s.run(&["check", file, "--trace", one.to_str().unwrap()]);
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("INVARIANT VIOLATED: `safe`"), "{out}");
    let (code, out, err) = s.run(&["sim", file, "--steps", "1", "--fault", "2:crash"]);
    assert_eq!(code, 4, "{out}\n{err}");
    assert!(err.contains("past --steps"), "{err}");
}

#[test]
fn sim_replays_a_spec_and_rejects_wrong_choice_indices_or_counts() {
    let s = Suite::new("sim_spec");
    let file = s.0.join("spec.dg");
    fs::write(&file, r#"
        spec Crash {
            var epoch: u64 = 0;
            action tick() { epoch = epoch; }
            action fail(n: u64 in 1..4u64) { epoch = n; }
            invariant safe: epoch == 0;
        }
    "#).unwrap();
    let file = file.to_str().unwrap();
    let trace = s.0.join("trace.json");
    let trace = trace.to_str().unwrap();
    let (code, out, err) = s.run(&["sim", file, "--spec", "Crash", "--steps", "4", "--fault", "3:fail", "--write-trace", trace]);
    assert_eq!(code, 1, "{out}\n{err}");
    let replay = || s.run(&["check", file, "--spec", "Crash", "--trace", trace]);
    let (code, out, err) = replay();
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("INVARIANT VIOLATED: `safe`"), "{out}");
    for digits in ["[]", "[3]", "[1,0]"] {
        fs::write(trace, format!(r#"{{"steps":[{{"proc":"fail","choices":{digits}}}]}}"#)).unwrap();
        let (code, out, err) = replay();
        assert_eq!(code, 4, "{out}\n{err}");
        assert!(err.contains("choices do not match"), "{err}");
    }
    let (code, out, err) = s.run(&["sim", file, "--spec", "Crash", "--steps", "1", "--fault", "1:tick"]);
    assert_eq!(code, 2, "{out}\n{err}");
    assert!(out.contains("INCONCLUSIVE") && !out.contains("PASS"), "{out}");
}

#[test]
fn crash_after_an_unflushed_ack_is_the_same_bug_in_simulation_check_and_replay() {
    let s = Suite::new("journal");
    let file = model("crash_epochs.dg");
    let (code, out, err) = s.run(&["test", &file, "--brief"]);
    assert_eq!(code, 0, "{out}\n{err}");
    let trace = s.0.join("power.json");
    let trace = trace.to_str().unwrap();
    for cmd in [
        vec!["sim", &file, "--spec", "Journal", "--variant", "skip_fsync",
             "--fault", "1:write", "--fault", "2:early_ack", "--fault", "3:crash", "--write-trace", trace],
        vec!["check", &file, "--spec", "Journal", "--variant", "skip_fsync", "--trace", trace],
        vec!["check", &file, "--spec", "Journal", "--variant", "skip_fsync"],
    ] {
        let (code, out, err) = s.run(&cmd);
        assert_eq!(code, 1, "{cmd:?}\n{out}\n{err}");
        assert!(out.contains("survives"), "{out}");
    }
}

#[test]
fn storage_words_persist_independently_and_recovery_can_flush_before_a_second_crash() {
    let s = Suite::new("epochs");
    let file = s.0.join("recover.dg");
    fs::write(&file, r#"
        spec Recovery {
            durable data: u64 = 0;
            durable commit: bool = false;
            volatile cached: bool = false;
            crash epochs 2;
            recovery { data = 2; fsync(); }
            action write() when data == 0 && !commit { data = 1; commit = true; cached = true; }
            invariant bounded: epoch <= 2;
            invariant consistent: !commit || data != 0;
            invariant cold: !recovering || !cached;
        }
    "#).unwrap();
    let file = file.to_str().unwrap();
    let (code, out, err) = s.run(&[
        "sim", file, "--spec", "Recovery", "--fault", "1:write", "--fault", "2:persist_commit", "--fault", "3:crash",
    ]);
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("INVARIANT VIOLATED: `consistent`"), "{out}");

    let replay = |names: &[&str]| {
        let trace = s.0.join("steps.json");
        let steps = names.iter().map(|name| format!(r#"{{"proc":"{name}","choices":[]}}"#)).collect::<Vec<_>>();
        fs::write(&trace, format!(r#"{{"steps":[{}]}}"#, steps.join(","))).unwrap();
        s.run(&["check", file, "--spec", "Recovery", "--trace", trace.to_str().unwrap()])
    };
    let (code, out, err) = replay(&["write", "crash", "recovery", "crash", "recovery"]);
    assert_eq!(code, 0, "{out}\n{err}");
    for change in ["epoch: 1 -> 2", "cached: true -> false", "disk_data: 0 -> 2"] {
        assert!(out.contains(change), "{out}");
    }
    for moves in [vec!["crash", "write"], vec!["crash", "crash", "crash"]] {
        let (code, out, err) = replay(&moves);
        assert_eq!(code, 1, "{out}\n{err}");
        assert!(out.contains(&format!("TRACE VIOLATED: `trace_{}`", moves.len())), "{out}");
    }
}

#[test]
fn storage_rejects_ambiguous_flushes_and_unguarded_metadata_writes() {
    let s = Suite::new("bad_disk");
    let file = s.0.join("bad.dg");
    for (declarations, body, reason) in [
        ("", "", "needs a crash bound"),
        ("crash epochs 0;", "", "positive decimal"),
        ("crash epochs 2;", "if d { fsync(); }", "final standalone"),
        ("crash epochs 2;", "fsync(); d = true;", "final standalone"),
        ("crash epochs 2;", "disk_d = true;", "cannot use"),
        ("crash epochs 2;", "epoch = 0;", "cannot use"),
        ("crash epochs 2; recovery { step {} step {} }", "recovery_step = 1;", "cannot use"),
        ("crash epochs 2; recovery { step {} step {} } var recovery_step: u64 = 0;", "", "reserved"),
        ("crash epochs 2; recovery { step { fsync(); d = true; } step {} }", "", "final standalone"),
        ("crash epochs 2; var recovering: bool = false;", "", "reserved"),
        ("crash epochs 2; volatile d: u8 = 0;", "", "duplicate storage field"),
        ("crash epochs 2; volatile v: u8 = 256;", "", "literal initializer"),
        ("crash epochs 2; action shadow(d in 0..2) {}", "", "shadows storage field"),
    ] {
        fs::write(&file, format!("spec S {{ durable d: bool = false; {declarations} action write() {{ {body} }} }}")).unwrap();
        let (code, out, err) = s.run(&["check", file.to_str().unwrap(), "--spec", "S"]);
        assert_ne!(code, 0, "{out}\n{err}");
        assert!(err.contains(reason), "{out}\n{err}");
    }
}

#[test]
fn network_safety_failures_replay_and_liveness_requires_exploration() {
    let s = Suite::new("network");
    for (example, spec, bug, faults, claim, cover, liveness) in [
        ("gst_link.dg", "Link", "late", &["1:send", "2:gst", "3:tick", "4:tick", "5:tick"][..],
            "deadline", "retry_after_loss", "eventual_delivery"),
        ("byzantine_multicast.dg", "Multicast", "trust_one", &["1:corrupt", "2:byzantine"][..],
            "valid", "equivocation", "quorum"),
    ] {
        let exported = s.0.join(example);
        let file = exported.to_str().unwrap();
        let (code, out, err) = s.run(&["example", example, "-o", file]);
        assert_eq!(code, 0, "{out}\n{err}");
        let (code, out, err) = s.run(&["check", file, "--spec", spec]);
        assert_eq!(code, 0, "{out}\n{err}");
        assert!(out.contains(&format!("COVERED: {cover}")), "{out}");
        assert!(out.contains(&format!("liveness `{liveness}` holds")), "{out}");

        let trace = s.0.join(format!("{spec}.json"));
        let trace = trace.to_str().unwrap();
        let mut sim = vec!["sim", file, "--spec", spec, "--variant", bug, "--seed", "2", "--write-trace", trace];
        for fault in faults {
            sim.extend(["--fault", *fault]);
        }
        let replay = vec!["check", file, "--spec", spec, "--variant", bug, "--trace", trace];
        for cmd in [sim, replay] {
            let (code, out, err) = s.run(&cmd);
            assert_eq!(code, 1, "{cmd:?}\n{out}\n{err}");
            assert!(out.contains(&format!("INVARIANT VIOLATED: `{claim}`")), "{out}");
        }
    }
}

#[test]
fn staged_recovery_restarts_after_a_second_power_loss() {
    let s = Suite::new("redo");
    let file = model("redo_log.dg");
    let (code, out, err) = s.run(&["test", &file, "--brief"]);
    assert_eq!(code, 0, "{out}\n{err}");
    let (code, out, err) = s.run(&["check", &file, "--spec", "Ledger"]);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(out.lines().any(|line| line == "COVERED: interrupted"), "{out}");
    assert!(out.contains("liveness `resumes` holds"), "{out}");
    let trace = s.0.join("redo.json");
    let trace = trace.to_str().unwrap();
    let (code, out, err) = s.run(&[
        "sim", &file, "--spec", "Ledger", "--variant", "add_twice", "--fault", "1:request", "--fault", "2:crash",
        "--fault", "3:recovery", "--fault", "4:crash", "--fault", "5:recovery", "--write-trace", trace,
    ]);
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("reduced to 5 steps"), "{out}");
    let (code, out, err) = s.run(&["check", &file, "--spec", "Ledger", "--variant", "add_twice", "--trace", trace]);
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("INVARIANT VIOLATED: `at_most_once`"), "{out}");
    assert!(out.contains("recovery_step: 1 -> 0"), "{out}");

    for (moves, bad) in [
        (&["crash", "recovery_2"][..], 2),
        (&["crash", "recovery", "request"], 3),
        (&["crash", "recovery", "crash", "recovery_2"], 4),
        (&["crash", "recovery", "crash", "recovery", "crash"], 5),
    ] {
        let steps = moves.iter().map(|name| format!(r#"{{"proc":"{name}","choices":[]}}"#)).collect::<Vec<_>>();
        fs::write(trace, format!(r#"{{"steps":[{}]}}"#, steps.join(","))).unwrap();
        let (code, out, err) = s.run(&["check", &file, "--spec", "Ledger", "--trace", trace]);
        assert_eq!(code, 1, "{out}\n{err}");
        assert!(out.contains(&format!("TRACE VIOLATED: `trace_{bad}`")), "{out}");
    }
}

#[test]
fn seeded_campaign_shrinks_an_interrupted_repair_and_replays_the_failing_seed() {
    let s = Suite::new("seed_repair");
    // A harmless background step gives the shrinker something to remove.
    let file = s.0.join("noisy.dg");
    let source = fs::read_to_string(model("redo_log.dg")).unwrap();
    fs::write(&file, source.replace("action request()", "action idle() {}\n    action request()")).unwrap();
    let file = file.to_str().unwrap();
    let campaign = s.0.join("campaign.json");
    let one = s.0.join("one.json");
    for (start, count, trace) in [("0", "32", &campaign), ("4", "1", &one)] {
        let (code, out, err) = s.run(&[
            "sim", file, "--spec", "Ledger", "--variant", "add_twice", "--steps", "24",
            "--seed", start, "--seeds", count, "--write-trace", trace.to_str().unwrap(),
        ]);
        assert_eq!(code, 1, "{out}\n{err}");
        assert!(out.contains("Failing seed: 4"), "{out}");
        assert!(out.contains("Found at step 6, reduced to 5 steps"), "{out}");
    }
    let trace = fs::read_to_string(&campaign).unwrap();
    assert_eq!(trace, fs::read_to_string(one).unwrap());
    assert_eq!(trace.matches(r#""proc":"crash""#).count(), 2);
    assert_eq!(trace.matches(r#""proc":"recovery""#).count(), 2);
    assert!(!trace.contains("idle"));
    let (code, out, err) = s.run(&[
        "check", file, "--spec", "Ledger", "--variant", "add_twice", "--trace", campaign.to_str().unwrap(),
    ]);
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("INVARIANT VIOLATED: `at_most_once`"), "{out}");
    let safe = s.0.join("safe.json");
    let (code, out, err) = s.run(&[
        "sim", file, "--spec", "Ledger", "--seed", "6", "--seeds", "3", "--write-trace", safe.to_str().unwrap(),
    ]);
    assert_eq!(code, 2, "{out}\n{err}");
    assert!(out.contains("INCONCLUSIVE") && !out.contains("PASS"), "{out}");
    assert!(fs::read_to_string(safe).unwrap().contains("sim seed 8"));
}

#[test]
fn pinning_fault_choices_reproduces_a_false_rejection_and_refuses_invalid_indices() {
    let s = Suite::new("fault_digits");
    let file = model("byzantine_multicast.dg");
    let sim = |first: &str, second: &str, count: &str| {
        s.run(&[
            "sim", &file, "--spec", "Multicast", "--variant", "trust_one", "--steps", "2",
            "--seeds", count, "--fault", first, "--fault", second,
        ])
    };
    let (code, out, err) = sim("1:corrupt", "2:byzantine", "4");
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("Failing seed: 2"), "{out}");
    let (code, pinned, err) = sim("1:corrupt=1", "2:byzantine=0", "1");
    assert_eq!(code, 1, "{pinned}\n{err}");
    assert!(pinned.contains("Failing seed: 0"), "{pinned}");
    assert!(out.contains("corrupt [0]") && pinned.contains("corrupt [1]"), "{out}\n{pinned}");
    for message in ["byzantine [0]", "INVARIANT VIOLATED: `valid`"] {
        assert!(out.contains(message) && pinned.contains(message), "{out}\n{pinned}");
    }
    for fault in ["1:corrupt=4", "1:corrupt=1,0", "1:corrupt=", "1:corrupt=-1"] {
        let (code, out, err) = sim(fault, "2:byzantine", "1");
        assert_eq!(code, 4, "{out}\n{err}");
        assert!(err.contains("--fault choices"), "{err}");
    }
    let (code, _, err) = sim("1:corrupt", "2:byzantine", "0");
    assert_eq!(code, 4, "{err}");
    let (code, _, err) = s.run(&["sim", &file, "--seed", "18446744073709551615", "--seeds", "2"]);
    assert_eq!(code, 4, "{err}");
    assert!(err.contains("seed range"), "{err}");
}

#[test]
fn sim_shrinks_nondeterministic_choice_and_replays_it() {
    let s = Suite::new("shrink_choice");
    let file = s.0.join("wide.dg");
    fs::write(
        &file,
        r#"
spec Wide {
    var v: u64 = 0;
    action pick(x in 0..100u64) { v = x; }
    invariant small: v < 7;
}
"#,
    )
    .unwrap();
    let trace = s.0.join("shrunk.json");
    let (code, out, err) = s.run(&[
        "sim",
        file.to_str().unwrap(),
        "--spec",
        "Wide",
        "--seed",
        "0",
        "--seeds",
        "8",
        "--write-trace",
        trace.to_str().unwrap(),
    ]);
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("pick [7]"), "{out}");
    let saved = fs::read_to_string(&trace).unwrap();
    assert!(saved.contains(r#""choices":[7]"#), "{saved}");
    let (code, out, err) = s.run(&[
        "check",
        file.to_str().unwrap(),
        "--spec",
        "Wide",
        "--trace",
        trace.to_str().unwrap(),
    ]);
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("INVARIANT VIOLATED: `small`"), "{out}");
}

#[test]
fn storage_selective_and_failing_flushes_check_sim_and_replay() {
    let s = Suite::new("partial_fsync");
    let file = s.0.join("split.dg");
    fs::write(
        &file,
        r#"
variant meta_only;
spec Split {
    durable data: u64 = 0;
    durable meta: bool = false;
    var acked: bool = false;
    crash epochs 2;
    action write_data() when data == 0 {
        data = 1;
        fsync(data);
    }
    action commit() when (meta_only || disk_data == 1) && !meta {
        meta = true;
        acked = true;
        fsync(meta);
    }
    invariant meta_has_data: !meta || data == 1;
    invariant acked_survives: !acked || disk_data == 1;
}
"#,
    )
    .unwrap();
    let f = file.to_str().unwrap();
    let (code, out, err) = s.run(&["check", f, "--spec", "Split"]);
    assert_eq!(code, 0, "{out}\n{err}");
    let (code, out, err) = s.run(&["check", f, "--spec", "Split", "--variant", "meta_only"]);
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("meta_has_data") || out.contains("acked_survives"), "{out}");
    let trace = s.0.join("split.json");
    let (code, out, err) = s.run(&[
        "sim", f, "--spec", "Split", "--variant", "meta_only",
        "--fault", "1:commit", "--fault", "2:crash", "--write-trace", trace.to_str().unwrap(),
    ]);
    assert_eq!(code, 1, "{out}\n{err}");
    let (code, out, err) = s.run(&["check", f, "--spec", "Split", "--variant", "meta_only", "--trace", trace.to_str().unwrap()]);
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("INVARIANT VIOLATED:"), "{out}");

    let fail_file = s.0.join("fail.dg");
    fs::write(
        &fail_file,
        r#"
variant ignore_fail;
spec FlushFail {
    durable data: u64 = 0;
    durable meta: bool = false;
    var acked: bool = false;
    crash epochs 2;
    fsync failures 1;
    action write_data() when data == 0 {
        data = 1;
        fsync(data);
    }
    action commit() when disk_data == 1 && !meta {
        meta = true;
        acked = true;
        fsync(meta) else {
            if !ignore_fail {
                acked = false;
            }
        }
    }
    invariant acked_durable: !acked || disk_meta;
    invariant bounded_fails: fsync_failures <= 1;
    cover failed_once: fsync_failures == 1;
}
"#,
    )
    .unwrap();
    let ff = fail_file.to_str().unwrap();
    let (code, out, err) = s.run(&["check", ff, "--spec", "FlushFail"]);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(out.contains("COVERED: failed_once"), "{out}");
    let (code, out, err) = s.run(&["check", ff, "--spec", "FlushFail", "--variant", "ignore_fail"]);
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("acked_durable"), "{out}");
    let fail_trace = s.0.join("fail.json");
    let (code, out, err) = s.run(&[
        "sim", ff, "--spec", "FlushFail", "--variant", "ignore_fail",
        "--fault", "1:write_data", "--fault", "2:commit_fsync_fail", "--write-trace", fail_trace.to_str().unwrap(),
    ]);
    assert_eq!(code, 1, "{out}\n{err}");
    let (code, out, err) = s.run(&["check", ff, "--spec", "FlushFail", "--variant", "ignore_fail", "--trace", fail_trace.to_str().unwrap()]);
    assert_eq!(code, 1, "{out}\n{err}");
    assert!(out.contains("INVARIANT VIOLATED: `acked_durable`"), "{out}");

    let rec_file = s.0.join("rec_fail.dg");
    fs::write(
        &rec_file,
        r#"
spec RecFail {
    durable pending: bool = false;
    durable balance: u64 = 0;
    crash epochs 1;
    fsync failures 1;
    action req() when !pending && balance == 0 {
        pending = true;
        fsync(pending);
    }
    recovery {
        step {
            balance = if pending { 1 } else { balance };
            fsync(balance);
        }
        step {
            pending = false;
            fsync(pending);
        }
    }
    invariant at_most_once: balance <= 1;
    property resumes: recovering leads_to !recovering;
    cover retried: recovering && fsync_failures == 1;
}
"#,
    )
    .unwrap();
    let (code, out, err) = s.run(&["check", rec_file.to_str().unwrap(), "--spec", "RecFail"]);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(out.contains("liveness `resumes` holds"), "{out}");
    assert!(out.contains("COVERED: retried"), "{out}");

    for (decls, body, reason) in [
        ("crash epochs 1;", "fsync(v);", "not a durable word"),
        ("crash epochs 1;", "fsync(d, d);", "duplicate word"),
        ("crash epochs 1;", "fsync(d) else {}", "requires `fsync failures N;`"),
        ("crash epochs 1; fsync failures 0;", "fsync(d);", "positive decimal"),
        ("crash epochs 1; fsync failures 1; fsync failures 2;", "fsync(d);", "duplicate fsync failure"),
        ("crash epochs 1; fsync failures 1;", "fsync_failures = 0;", "cannot use"),
    ] {
        let bad = s.0.join("bad_fsync.dg");
        fs::write(&bad, format!("spec S {{ durable d: bool = false; volatile v: bool = false; {decls} action w() {{ {body} }} }}")).unwrap();
        let (code, out, err) = s.run(&["check", bad.to_str().unwrap(), "--spec", "S"]);
        assert_ne!(code, 0, "{out}\n{err}");
        assert!(err.contains(reason), "{decls} / {body}: {out}\n{err}");
    }
}
