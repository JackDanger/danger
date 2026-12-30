//! What a file may say and how its settings reach every command: `-D NAME=VALUE`, a Rust reserved
//! word, a variant guard on a spec's invariant, the rules of a storage spec, a `#[path]` helper with
//! params, variants and shapes, and a proof that runs out of time.
#![cfg(unix)]
#[path = "support/start.rs"]
mod start;

use std::fs;
use std::path::{Path, PathBuf};

struct Project(PathBuf);

struct Run {
    code: i32,
    text: String,
}

impl Project {
    fn new(label: &str) -> Self {
        let path = std::env::temp_dir().join(format!("danger-items-{label}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn file(&self, name: &str, text: &str) {
        fs::write(self.0.join(name), text).unwrap();
    }

    fn run(&self, args: &[&str]) -> Run {
        self.run_with(args, &[])
    }

    fn run_with(&self, args: &[&str], env: &[(&str, &str)]) -> Run {
        let out = start::prover()
            .current_dir(&self.0)
            .env("DANGER_HOME", Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
            .env("DANGER_TARGET_DIR", self.0.join("cache"))
            .env("CARGO_TARGET_DIR", self.0.join("target"))
            .env("CARGO_NET_OFFLINE", "true")
            .envs(env.iter().copied())
            .args(args)
            .output()
            .unwrap();
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        Run { code: out.status.code().unwrap(), text }
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const COUNTER: &str = r#"
param N: u64 = 2;
model { N = 2; }
shared x: u64 = 0;
proc p { loop { let v = load x; if v >= N { break; } store x = v + 1; } }
invariant small: x <= 2;
expect [] => pass;
"#;

#[test]
fn a_d_setting_wins_over_the_file_and_its_model_block_in_check_test_and_prove() {
    let p = Project::new("define");
    p.file("c.dg", COUNTER);
    assert_eq!(p.run(&["check", "c.dg", "--brief"]).code, 0);
    let run = p.run(&["check", "c.dg", "-D", "N=3", "--brief"]);
    assert_eq!(run.code, 1, "{}", run.text);
    assert!(run.text.contains("\"verdict\":\"violates small\""), "{}", run.text);
    let run = p.run(&["check", "c.dg", "-DN=1", "--brief"]);
    assert_eq!(run.code, 0, "{}", run.text);
    // `danger test` holds the file's expects against the setting.
    let run = p.run(&["test", "c.dg", "-D", "N=3"]);
    assert_eq!(run.code, 1, "{}", run.text);
    assert!(run.text.contains("expected pass, got violates small"), "{}", run.text);
    if start::live_z3() {
        let run = p.run(&["prove", "c.dg", "-D", "N=3", "--brief"]);
        assert_ne!(run.code, 0, "{}", run.text);
    }
    let run = p.run(&["check", "c.dg", "-D", "M=3"]);
    assert_eq!(run.code, 4, "{}", run.text);
    assert!(run.text.contains("-D M: this file has no `param M` or `shape M` to set"), "{}", run.text);
    let run = p.run(&["check", "c.dg", "-D", "N"]);
    assert_eq!(run.code, 4, "{}", run.text);
    assert!(run.text.contains("-D takes NAME=VALUE"), "{}", run.text);
}

#[test]
fn a_rust_reserved_word_is_named_at_its_line() {
    let p = Project::new("reserved");
    p.file("b.dg", "shared box: u64 = 0;\nproc p { store box = 1; }\nexpect [] => pass;\n");
    let run = p.run(&["check", "b.dg"]);
    assert_eq!(run.code, 4, "{}", run.text);
    assert!(run.text.contains("b.dg:1: `box` is a reserved word of Rust"), "{}", run.text);
    assert!(!run.text.contains("expected identifier"), "{}", run.text);
}

#[test]
fn a_spec_invariant_may_hold_only_without_a_variant() {
    let p = Project::new("specvariant");
    p.file(
        "s.dg",
        "variant off;\nspec S { var x: u64 = 0; action a() when x < 2 { x += 1; } invariant [off] big: x <= 9; invariant [!off] small: x <= 1; }\n\
         expect [] spec S => violates small;\nexpect [off] spec S => pass;\n",
    );
    let run = p.run(&["test", "s.dg"]);
    assert_eq!(run.code, 0, "{}", run.text);
    p.file("s.dg", "spec S { var x: u64 = 0; action a() { } invariant [nope] small: x <= 1; }\nexpect [] spec S => pass;\n");
    let run = p.run(&["check", "s.dg", "--spec", "S"]);
    assert_eq!(run.code, 4, "{}", run.text);
    assert!(run.text.contains("`nope`"), "{}", run.text);
}

#[test]
fn a_storage_spec_names_every_rule_it_breaks() {
    let p = Project::new("storage");
    p.file(
        "g.dg",
        "spec S {\n    durable x: u64 = 0;\n    durable arr: [u64; 2] = [0; 2];\n    action a() { let y: u64 = 1; if y == 1 { x = 1; } fsync(); }\n}\nexpect [] spec S => pass;\n",
    );
    let run = p.run(&["check", "g.dg", "--spec", "S"]);
    assert_eq!(run.code, 4, "{}", run.text);
    for rule in ["needs a crash bound", "storage word `arr` needs a bool or unsigned integer", "cannot use `let`"] {
        assert!(run.text.contains(rule), "{rule}\n{}", run.text);
    }
    // `fsync();` after a closed block is a statement of its own; inside a branch it is not.
    p.file("g.dg", "spec S {\n    durable x: u64 = 0;\n    crash epochs 1;\n    action a() when x == 0 { if x == 0 { x = 1; } fsync(); }\n    invariant ok: x <= 1;\n}\nexpect [] spec S => pass;\n");
    let run = p.run(&["check", "g.dg", "--spec", "S", "--brief"]);
    assert_eq!(run.code, 0, "{}", run.text);
    p.file("g.dg", "spec S {\n    durable x: u64 = 0;\n    crash epochs 1;\n    action a() when x == 0 { if x == 0 { x = 1; fsync(); } }\n}\nexpect [] spec S => pass;\n");
    let run = p.run(&["check", "g.dg", "--spec", "S"]);
    assert_eq!(run.code, 4, "{}", run.text);
    assert!(run.text.contains("write `fsync();` as the final standalone statement"), "{}", run.text);
}

#[test]
fn a_path_helper_declares_shapes_params_and_variants() {
    let p = Project::new("pathmod");
    p.file("h.dg", "shape N: u64 = 2 prod 100;\nparam K: u64 = 1;\nvariant v;\npub fn f(x: u64) -> u64 { if v { x + 3 } else if x < N { x + K } else { x } }\n");
    p.file(
        "m.dg",
        "#[path = \"h.dg\"]\nmod h;\nuse h::f;\nspec S { var x: u64 = 0; action a() when x < 2 { x = f(x); } invariant ok: x <= 2; }\n\
         expect [] spec S => pass;\nexpect [v] spec S => violates ok;\n",
    );
    let run = p.run(&["test", "m.dg"]);
    assert_eq!(run.code, 0, "{}", run.text);
    let run = p.run(&["check", "m.dg", "--spec", "S", "-D", "K=3", "--brief"]);
    assert_eq!(run.code, 1, "{}", run.text);
}

/// The spec of runtime/collect's bound proof whose nonlinear invariant keeps z3 at work for minutes.
const SLOW: &str = r#"
param CUT: u64 = 256;
param PMAX: u64 = 16777215;
model { PMAX = 7; CUT = 4; }
variant early_stop;
variant trunc8;
spec FenceWalk {
    var armed: bool = false;
    var p: u64 = 1;
    var walk: u64 = 1;
    var q: u64 = 0;
    var k: u64 = 0;
    var qread: bool = false;
    var decided: bool = false;
    var rounds: u64 = 0;
    action pick(pp in 1..PMAX, ww in 1..PMAX, qq in 0..PMAX) when !armed && qq < pp { p = pp; walk = ww; q = qq; armed = true; }
    action round() when armed && !decided {
        let end: u64 = if k + walk > p { p } else { k + walk };
        if q >= k && q < end { qread = true; }
        k = end;
        rounds += 1;
        let stop_at: u64 = if early_stop && p > CUT { CUT } else { p };
        if trunc8 { if (k % CUT) >= (p % CUT) { decided = true; } }
        else if k >= stop_at { decided = true; }
    }
    invariant shape_ok2: !armed || (q < p && p <= PMAX && walk >= 1 && walk <= PMAX);
    invariant walk_complete: !decided || qread;
    invariant walk_rounds: !armed || rounds * walk <= k + walk - 1 || k == p && rounds * walk <= p + walk - 1;
    invariant unread_ahead: !armed || qread || q >= k;
    invariant decided_at_p: !decided || k == p;
}
expect [] spec FenceWalk => pass;
"#;

#[test]
fn a_proof_that_runs_out_of_time_says_which_claims_are_open() {
    if !start::live_z3() {
        return;
    }
    let p = Project::new("timeout");
    p.file("w.dg", SLOW);
    let started = std::time::Instant::now();
    let run = p.run_with(&["prove", "w.dg", "--spec", "FenceWalk", "--fresh", "--timeout", "3"], &[("DANGER_PROVE_ANSWERS", "off")]);
    assert!(started.elapsed().as_secs() < 60, "{}", run.text);
    assert_eq!(run.code, 2, "{}", run.text);
    assert!(run.text.contains("UNDECIDED: danger prove ran out of its"), "{}", run.text);
    assert!(run.text.contains("walk_rounds"), "{}", run.text);
    let run = p.run_with(&["prove", "w.dg", "--spec", "FenceWalk", "--fresh", "--timeout", "3", "--brief"], &[("DANGER_PROVE_ANSWERS", "off")]);
    assert_eq!(run.code, 2, "{}", run.text);
    assert!(run.text.contains("\"verdict\":\"timeout\"") && run.text.contains("{\"claim\":\"walk_rounds\",\"kind\":\"claim\",\"outcome\":\"undecided\""), "{}", run.text);
    let run = p.run(&["prove", "w.dg", "--timeout", "soon"]);
    assert_eq!(run.code, 4, "{}", run.text);
}
