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
