//! `danger prove` on a `spec`: each invariant by induction over the spec's actions, with its state
//! symbolic, through the real command and a real Z3.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

const TWO: &str = "param N: u64 = 3;
spec Two {
    var x: u64 = 0;
    var y: u64 = 0;
    action up() when x < N { x += 1; y += 1; }
    action down(k: u64 in 0..N) when x >= k { x -= k; y -= k; }
    invariant le: y <= N;
}
";

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str, source: &str) -> Dir {
        let dir = std::env::temp_dir().join(format!("danger-spec-{name}-{}", std::process::id()));
        let _ = fs::create_dir(&dir);
        fs::write(dir.join("m.dg"), source).unwrap();
        fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
        Dir(dir)
    }

    fn proof(&self, spec: &str) -> Option<String> {
        fs::read_to_string(self.0.join(format!("m.{spec}.proof"))).ok()
    }

    fn run(&self, command: &str, args: &[&str]) -> (i32, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_danger")).current_dir(&self.0).args([command, "m.dg"]).args(args).output().unwrap();
        (out.status.code().unwrap(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    }

    fn prove(&self, args: &[&str], code: i32) -> String {
        let (got, text) = self.run("prove", args);
        assert_eq!(got, code, "danger prove {args:?}\n{text}");
        text
    }

    /// [`Dir::prove`] with each query's work at `work`, as `DANGER_PROVE_WORK` sets it.
    fn prove_at(&self, work: u64, args: &[&str], code: i32) -> String {
        let out = Command::new(env!("CARGO_BIN_EXE_danger")).current_dir(&self.0).env("DANGER_PROVE_WORK", work.to_string()).args(["prove", "m.dg"]).args(args).output().unwrap();
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert_eq!(out.status.code().unwrap(), code, "DANGER_PROVE_WORK={work} danger prove {args:?}\n{text}");
        text
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        if let Ok(all) = fs::read_dir(&self.0) {
            for entry in all.flatten() {
                let _ = fs::remove_file(entry.path());
            }
        }
        let _ = fs::remove_dir(&self.0);
    }
}

#[test]
fn schedule_costs_check_prove_and_replay_the_same_plan() {
    let dir = Dir::new("schedule", include_str!("../../../examples/schedule.dg"));
    fs::write(dir.0.join("steps.jsonl"), "{\"action\":\"plan\",\"args\":[5],\"after\":{\"rounds\":7}}\n").unwrap();
    for cmd in ["check", "prove", "replay"] {
        let mut args = vec!["--spec", "Install"];
        if cmd == "replay" {
            args.extend(["--trace", "steps.jsonl"]);
        }
        let (code, text) = dir.run(cmd, &args);
        assert_eq!(code, 0, "{cmd}: {text}");
        args.extend(["--variant", "serial"]);
        let (code, text) = dir.run(cmd, &args);
        assert_eq!(code, 1, "{cmd}: {text}");
        assert!(text.contains(if cmd == "replay" { "model 11" } else { "budget" }), "{text}");
    }
}

#[test]
fn schedule_costs_cover_symbolic_counts_and_the_last_partial_batch() {
    let dir = Dir::new("schedule-symbolic", "param N: u64 = 5;
        spec Shape {
            var bad: bool = false;
            action run(n: u64 in 0..N) {
                bad = depth!(fanout(n, 2, 1)) != n / 2 + n % 2;
            }
            invariant exact: !bad;
        }");
    let text = dir.prove(&[], 0);
    assert!(text.contains("every N"), "{text}");
}

#[test]
fn schedule_computed_inputs() {
    let dir = Dir::new("schedule-inputs", "spec Inputs {
        var bad: bool = false;
        action run(n in 0..6u64) {
            bad = work!(fanout((n + 1) * 2, 1 + 1, 1)) != (n + 1) * 2
               || depth!(fanout(n + 0, 3 - 1, 1)) != n / 2 + n % 2;
        }
        invariant exact: !bad;
    }");
    for cmd in ["check", "prove"] {
        let (code, text) = dir.run(cmd, &["--spec", "Inputs"]);
        assert_eq!(code, 0, "{cmd}: {text}");
    }
}

#[test]
fn schedule_costs_do_not_hide_bad_widths_or_overflow() {
    for (expr, reason) in [("work!(fanout(2, w, 1))", "panic"), ("depth!(fanout(w, 1, 18446744073709551615))", "overflow")] {
        let dir = Dir::new(reason, &format!("spec Bad {{ var x: u64 = 0;
            action plan(w in 0..3u64) {{ x = {expr}; }}
            invariant bound: x >= 0; }}"));
        for cmd in ["check", "prove"] {
            let (code, text) = dir.run(cmd, &["--spec", "Bad"]);
            assert_eq!(code, 1, "{cmd}: {text}");
            assert!(text.contains(reason), "{text}");
        }
    }
    for expr in ["depth!(series(1))", "work!(fanout(0, 0, 3))", "depth!(true)", "depth!(unknown(1))", "work!(1i32)"] {
        let dir = Dir::new("schedule-invalid", &TWO.replace("x += 1", &format!("x += {expr}")));
            let (code, text) = dir.run("check", &["--spec", "Two"]);
        assert_eq!(code, 4, "{expr}: {text}");
    }
}

#[test]
fn observed_schedule_dependencies_check_parallel_and_reject_serialized_trace() {
    let dir = Dir::new("schedule-deps", include_str!("../../../examples/schedule.dg"));
    let parallel = r#"{"action":"plan","args":[5],"after":{"rounds":7},"schedule":{"depth":"rounds","work":16,"ops":[{"id":"lookup","cost":1},{"id":"j0_a","cost":1,"after":["lookup"]},{"id":"j0_b","cost":2,"after":["lookup"]},{"id":"j1_a","cost":1,"after":["lookup"]},{"id":"j1_b","cost":2,"after":["lookup"]},{"id":"j2_a","cost":1,"after":["j0_b","j1_b"]},{"id":"j2_b","cost":2,"after":["j0_b","j1_b"]},{"id":"j3_a","cost":1,"after":["j0_b","j1_b"]},{"id":"j3_b","cost":2,"after":["j0_b","j1_b"]},{"id":"j4_a","cost":1,"after":["j2_b","j3_b"]},{"id":"j4_b","cost":2,"after":["j2_b","j3_b"]}]}}
"#;
    fs::write(dir.0.join("parallel.jsonl"), parallel).unwrap();
    let (code, text) = dir.run("replay", &["--spec", "Install", "--trace", "parallel.jsonl"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("REPLAYED:"), "{text}");

    let serial = r#"{"action":"plan","args":[5],"after":{"rounds":7},"schedule":{"depth":"rounds","ops":[{"id":"lookup","cost":1},{"id":"j0_b","cost":2,"after":["lookup"]},{"id":"j1_b","cost":2,"after":["j0_b"]},{"id":"j2_b","cost":2,"after":["j1_b"]},{"id":"j3_b","cost":2,"after":["j2_b"]},{"id":"j4_b","cost":2,"after":["j3_b"]}]}}
"#;
    fs::write(dir.0.join("serial.jsonl"), serial).unwrap();
    let (code, text) = dir.run("replay", &["--spec", "Install", "--trace", "serial.jsonl"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("DIVERGED:"), "{text}");
    assert!(text.contains("observed schedule depth 11"), "{text}");
    assert!(text.contains("rounds"), "{text}");
    assert!(text.contains("lookup -> j0_b"), "{text}");
    assert!(text.contains("budget"), "{text}");

    let cycle = r#"{"action":"plan","args":[5],"schedule":{"depth":10,"ops":[{"id":"a","after":["b"]},{"id":"b","after":["a"]}]}}
"#;
    fs::write(dir.0.join("cycle.jsonl"), cycle).unwrap();
    let (code, text) = dir.run("replay", &["--spec", "Install", "--trace", "cycle.jsonl"]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("cycle"), "{text}");

    let unknown = r#"{"action":"plan","args":[5],"schedule":{"depth":10,"ops":[{"id":"a","after":["missing"]}]}}
"#;
    fs::write(dir.0.join("unknown.jsonl"), unknown).unwrap();
    let (code, text) = dir.run("replay", &["--spec", "Install", "--trace", "unknown.jsonl"]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("unknown id"), "{text}");
}

#[test]
fn a_spec_invariant_is_proved_for_every_size_with_a_helper_fact_that_is_saved() {
    let dir = Dir::new("helped", TWO);
    let text = dir.prove(&[], 0);
    assert!(text.contains("invariant `le`: proved for runs of every length and every N"), "{text}");
    let saved = dir.proof("Two").expect("the proof of a spec is kept beside the file, under the spec's name");
    assert!(saved.contains("fact Two.x == Two.y;"), "{saved}");
    assert!(dir.proof("").is_none() && !dir.0.join("m.proof").exists());
    let text = dir.prove(&["--check"], 0);
    assert!(text.contains("is current"), "{text}");
}

#[test]
fn a_fact_that_is_not_inductive_names_the_action_and_the_state_before_it() {
    let dir = Dir::new("cti", TWO);
    let text = dir.prove(&["--fresh", "--try", "Two.x < 100"], 0);
    assert!(text.contains("not inductive across the step of `up`"), "{text}");
    assert!(text.contains("Two.x == 99"), "the state before the action: {text}");
    assert!(text.contains("which leaves\n        Two.x == 100 && Two.y == 100"), "the state after it: {text}");
    assert!(!text.contains("spec_state") && !text.contains("locked("), "the lowering does not show: {text}");
}

#[test]
fn a_broken_invariant_has_a_run_of_actions() {
    let dir = Dir::new("broken", &TWO.replace("invariant le: y <= N;", "invariant le: y <= N;\n    invariant small: x <= 2;\n    lemma same: x == y;"));
    let text = dir.prove(&["--fresh"], 1);
    assert!(text.contains("lemma `same`: proved"), "{text}");
    assert!(text.contains("invariant `le`: proved"), "{text}");
    assert!(text.contains("`small` is not proved: a run reaches a state that violates it"), "{text}");
    assert!(text.contains("1. up at line 5\n      2. up at line 5\n      3. up at line 5\n"), "{text}");
    assert!(text.contains("Two.x == 3 && Two.y == 3"), "{text}");
}

#[test]
fn a_counterexample_to_induction_says_it_is_not_a_run() {
    let spec = "spec Cv {
    var x: u64 = 0;
    var y: u64 = 0;
    action up() when x < 3 { x += 1; y += 1; }
    action jump() when x == 3 && y < 50 { y = 100; }
    action twice() when y % 2 == 1 { y = y * 3 + 1; }
    lemma few: y <= 3;
    invariant le: y != 7;
}
";
    let text = Dir::new("not-a-run", spec).prove(&["--fresh"], 2);
    assert!(text.contains("`le` is not proved: it is not inductive"), "{text}");
    assert!(text.contains("not a run: the state before the step is one that the claims allow"), "{text}");
    assert!(text.contains("A run breaks `few`, so the proof cannot assume it"), "{text}");
    assert!(text.contains("danger check m.dg --spec Cv"), "{text}");
}

#[test]
fn an_action_with_an_empty_domain_is_disabled_and_does_not_panic() {
    let dir = Dir::new("empty", TWO);
    let text = dir.prove(&[], 0);
    assert!(text.contains("pass: `panic`: proved"), "with N = 0 the domain of `down` is empty: {text}");
}

#[test]
fn a_long_array_and_pure_functions_with_loops_go_into_the_induction() {
    let source = "fn released(w: [u64; 1184], r: u64) -> [u64; 1184] {
    let mut v: [u64; 1184] = w;
    for x in 0..2u64 {
        let h: usize = (32 + 4 * r + x) as usize;
        if v[h] == 1 && v[(8 * x + 5) as usize] > 0 {
            v[h] = 0;
            v[(8 * x + 5) as usize] -= 1;
            if v[(8 * x + 5) as usize] == 0 { v[(8 * x + 7) as usize] = 1; v[66] = v[66] | (1 << x); }
        }
    }
    v
}
fn first() -> [u64; 1184] {
    let mut v: [u64; 1184] = [0; 1184];
    for x in 0..2usize { v[8 * x + 5] = 2; v[32 + x] = 1; v[36 + x] = 1; }
    v
}
spec World {
    var world: [u64; 1184] = first();
    action release(r in 0..2) { world = released(world, r); }
    invariant tombstones: (world[7] == 0 || world[5] == 0) && (world[15] == 0 || world[13] == 0);
    invariant untouched: world[1000] == 0;
    invariant dropped: world[66] <= 3;
}
";
    let dir = Dir::new("world", source);
    let text = dir.prove(&["--fresh"], 0);
    assert!(text.contains("invariant `tombstones`: proved for runs of every length"), "{text}");
    assert!(text.contains("invariant `untouched`: proved for runs of every length"), "{text}");
    assert!(text.contains("invariant `dropped`: proved for runs of every length"), "a literal shifted by a word: {text}");
}

#[test]
fn a_file_of_several_specs_names_the_one_to_prove() {
    let dir = Dir::new("several", &format!("{TWO}spec One {{ var z: u8 = 0; action a() when z < 2 {{ z += 1; }} invariant z_small: z <= 2; }}\n"));
    let (code, text) = dir.run("prove", &[]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("name the one to prove with --spec (Two, One)"), "{text}");
    let text = dir.prove(&["--spec", "One"], 0);
    assert!(text.contains("invariant `z_small`: proved"), "{text}");
    assert!(dir.proof("One").is_some());
}

#[test]
fn a_check_with_a_proof_proves_a_spec_and_leaves_the_rest_to_the_search() {
    let dir = Dir::new("checked", TWO);
    let (code, text) = dir.run("check", &["--prove", "--spec", "Two"]);
    assert_eq!(code, 0, "{text}");
    let answer = |text: &str, id: &str| text.lines().find_map(|l| l.strip_prefix("  ok ")?.trim_start().strip_prefix(id)?.trim_start().split_once(' ').map(|a| a.0.to_owned()));
    assert_eq!(answer(&text, "le").as_deref(), Some("proved,"), "{text}");
    assert_eq!(answer(&text, "overflow").as_deref(), Some("checked,"), "{text}");
    let dir = Dir::new("checked_open", &TWO.replace("invariant le: y <= N;", "invariant le: y != N + 1;"));
    let (_, text) = dir.run("check", &["--prove", "--spec", "Two"]);
    assert!(!text.contains("spec_state"), "the lowering does not show: {text}");
}

#[test]
fn a_refinement_is_searched_while_the_rest_is_proved() {
    let refined = |action: &str, map: &str| format!("spec One {{ var z: u64 = 0; action a(k: u64 in 1..3) when z < 2 {{ {action} }} }}\nshared n: u64 = 0;\nproc p {{ store n = 1; store n = 2; }}\nrefines One {{ z: {map} }}\ninvariant small: n <= 2;\n");
    let dir = Dir::new("refined", &refined("z += k;", "n"));
    let (code, text) = dir.run("check", &["--prove"]);
    assert_eq!(code, 0, "{text}");
    let line = |text: &str, id: &str| text.lines().find(|l| l.starts_with("  ") && l.split_whitespace().nth(1) == Some(id)).unwrap_or_default().to_owned();
    assert!(line(&text, "One").contains("checked"), "{text}");
    for id in ["small", "panic", "overflow", "deadlock"] {
        assert!(line(&text, id).contains("proved"), "{id}: {text}");
    }
    for (action, map, id) in [("z = z + 1 / (k - 1);", "n", "panic"), ("z += k;", "n - 1", "overflow"), ("z = z + k - 2;", "n", "overflow")] {
        let dir = Dir::new(&format!("refined_{id}_{}", map.len() + action.len()), &refined(action, map));
        let (_, text) = dir.run("check", &["--prove"]);
        assert!(!line(&text, id).contains("proved"), "{action} {map}: {text}");
    }
}

#[test]
fn a_parameter_that_only_meets_numbers_needs_its_type() {
    let spec = |param: &str| format!("spec Odd {{\n    var x: u64 = 0;\n    action a({param} in 0..3) when k - 1 < 0 {{ x = 5; }}\n    invariant zero: x == 0;\n}}\n");
    let dir = Dir::new("untyped", &spec("k"));
    let (code, text) = dir.run("prove", &[]);
    assert_ne!(code, 0, "{text}");
    assert!(text.contains("nothing says the integer type of `k` in `a`: write it, as in `k: u64 in"), "{text}");
    let text = Dir::new("typed", &spec("k: i32")).prove(&[], 1);
    assert!(text.contains("`zero` is not proved: a run reaches a state that violates it"), "{text}");
}

const SPLIT: &str = "spec Split {
    var x: u64 = 0;
    var y: u64 = 0;
    action up() when x < 3 split on x in 0..4 { x += 1; y += 1; }
    action down(k: u64 in 0..3) when x >= k { x -= k; y -= k; }
    invariant le: y <= 3;
    lemma same: x == y;
}
";

#[test]
fn a_split_action_is_proved_case_by_case() {
    let dir = Dir::new("split", SPLIT);
    let text = dir.prove(&[], 0);
    assert!(text.contains("invariant `le`: proved for runs of every length, by cases"), "{text}");
    assert!(text.contains("lemma `same`: proved for runs of every length, by cases"), "{text}");
    assert!(text.contains("1 ruled out by the claims"), "`up` with x == 3 cannot step: {text}");
}

#[test]
fn a_split_that_misses_a_value_leaves_every_claim_unproved() {
    let dir = Dir::new("uncovered", &SPLIT.replace("split on x in 0..4", "split on x in 0..2"));
    let text = dir.prove(&[], 2);
    assert!(text.contains("the split of `up` on x in 0..2 does not cover its steps"), "{text}");
    assert!(text.contains("x = 2, y = 2"), "the state outside the split: {text}");
    assert!(text.contains("invariant `le` is not proved: a split does not cover"), "{text}");
}

#[test]
fn a_claim_that_is_not_inductive_by_cases_has_a_small_counterexample() {
    let dir = Dir::new("cases-cti", &SPLIT.replace("    lemma same: x == y;\n", ""));
    let text = dir.prove(&["--cases"], 2);
    assert!(text.contains("invariant `le` is not proved: it is not inductive"), "{text}");
    assert!(text.contains("before (words that are not 0): y = 3"), "only the words the step needs: {text}");
    assert!(text.contains("the step changes: x: 0 -> 1, y: 3 -> 4"), "{text}");
}

#[test]
fn a_counterexample_names_the_broken_claim_that_would_rule_it_out() {
    let spec = "param N: u64 = 5;\n\nspec Order {\n    var a: u64 = 0;\n    var b: u64 = 0;\n    var c: u64 = 0;\n    action up() when a < N { a += 1; b = a; }\n    action bump() when b < a { b += 1; }\n    action odd() when c == 7 { a = N + 1; }\n    lemma bound: b <= N;\n    lemma small: a <= N;\n}\n";
    let dir = Dir::new("rescued", spec);
    let text = dir.prove(&["--cases"], 2);
    assert!(text.contains("lemma `small` is not proved: it is not inductive"), "{text}");
    assert!(text.contains("`small` rules this step's counterexamples out, and is not proved, so it was not assumed: settle `small` first"), "{text}");
}

#[test]
fn only_one_claim_is_proved_with_the_lemmas_it_assumes() {
    // A text that no earlier run proved, since the record of proved claims outlives the run.
    let fresh = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default().as_nanos();
    let dir = Dir::new("only", &format!("{SPLIT}// {fresh}\n"));
    let (code, text) = dir.run("prove", &["--only", "le", "--assume", "same"]);
    assert_eq!(code, 4, "a lemma is assumed only once a run has proved it: {text}");
    // F6.10: --only limits what is reported, not what is assumed. `le` proves with `same`
    // assumed at both ends of every step, and the run says so.
    let text = dir.prove(&["--only", "le"], 2);
    assert!(text.contains("`le` is proved only given `same`"), "{text}");
    assert!(text.contains("the file's other 1 claim is assumed at both ends of every step: --only limits what is reported, not what is assumed"), "{text}");
    let text = dir.prove(&["--only", "same"], 2);
    assert!(text.contains("`same` is proved only given `le`"), "{text}");
    // A claim proved under --only rests on claims the run assumed but did not prove, so it is not
    // recorded as proved on its own: the record fills from the whole file's proof.
    let (code, text) = dir.run("prove", &["--only", "le", "--assume", "same"]);
    assert_eq!(code, 4, "a claim proved with the others assumed joins the record only with the whole file's proof: {text}");
    dir.prove(&[], 0);
    let text = dir.prove(&["--only", "le", "--assume", "same"], 0);
    assert!(text.contains("assumed `same`, which an earlier run of this file proved") && !text.contains("lemma `same`: proved"), "{text}");
    assert!(text.contains("invariant `le`: proved"), "{text}");
    let fresh = format!("{fresh}-alone");
    let alone = Dir::new("only-alone", &format!("{}// {fresh}\n", TWO.replace("invariant le: y <= N;", "invariant le: y <= N;\n    lemma same: x == y;")));
    alone.prove(&[], 0);
    // F6.10, the induction tier: `le` proves alone with `same` assumed at both ends of every step.
    let text = alone.prove(&["--only", "le"], 0);
    assert!(text.contains("`le` is proved"), "{text}");
    let text = alone.prove(&["--only", "le", "--assume", "same"], 0);
    assert!(text.contains("assumed `same`, which an earlier run of this file proved") && !text.contains("lemma `same`: proved"), "{text}");
    assert!(text.contains("invariant `le`: proved"), "{text}");
    // A built-in claim alone is judged from the states the file's claims allow, not from any state.
    let text = dir.prove(&["--only", "overflow"], 0);
    assert!(text.contains("`overflow`: no step overflows") && !text.contains("__dg_only"), "a built-in claim, from the states the claims allow: {text}");
    let text = dir.prove(&["--only", "overflow", "--assume", "le", "--assume", "same"], 0);
    assert!(text.contains("`overflow`: no step overflows") && text.contains("`overflow` is proved"), "a built-in claim from the lemmas: {text}");
    let (code, text) = dir.run("prove", &["--only", "nope"]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("no claim of m.dg has that name"), "{text}");
}

/// `lemma NAME self: pre all: EXPR;` says the pre-state of the lemma's consecution carries the
/// whole invariant set, which the induction tier otherwise scopes to the claims declared above it.
#[test]
fn a_lemma_may_say_its_pre_state_is_the_whole_invariant_set() {
    // `early` proves only with `base`, which is declared after it: `self: pre all` says so.
    let model = "shared x: u8 = 0;\nshared y: u8 = 0;\nproc bump { if load x < 4 { fetch x += 1; } }\nproc follow { if load y < load x { fetch y += 1; } }\nlemma early self: pre all: y <= 4;\nlemma base: x <= 4;\n";
    let dir = Dir::new("pre-all", model);
    let text = dir.prove(&[], 0);
    assert!(text.contains("lemma `early`: proved") && text.contains("lemma `base`: proved"), "{text}");
    // The scope names its predicate, and does not fight a `by` list.
    let bare = "shared x: u8 = 0;\nproc p { if load x < 4 { fetch x += 1; } }\n";
    let dir = Dir::new("pre-all-errors", &format!("{bare}lemma a self: pre all;\n"));
    let (_, text) = dir.run("prove", &[]);
    assert!(text.contains("the claim's predicate follows the scope"), "{text}");
    let dir = Dir::new("pre-all-scope", &format!("{bare}lemma a self: pre own: x >= 0;\n"));
    let (_, text) = dir.run("prove", &[]);
    assert!(text.contains("the only pre-state scope is `all`"), "{text}");
    let dir = Dir::new("pre-all-by", &format!("{bare}lemma a: x >= 0;\nlemma b self: pre all by a: x >= 0;\n"));
    let (_, text) = dir.run("prove", &[]);
    assert!(text.contains("says `by` and `self: pre all`"), "{text}");
}

#[test]
fn check_prove_and_test_prove_a_spec() {
    let dir = Dir::new("check-spec", &format!("{TWO}expect [] => proved le;\n"));
    let (code, text) = dir.run("check", &["--spec", "Two", "--prove"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("le        proved, every value of the params"), "{text}");
    let (code, text) = dir.run("test", &[]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("proved le"), "{text}");
}

#[test]
fn a_proof_by_cases_proves_that_no_step_panics_or_overflows() {
    let spec = |body: &str| format!("spec Tot {{\n    var a: [u64; 4] = [0; 4];\n    var last: u64 = 0;\n    action set(k in 0..4u64, v in 0..18446744073709551615u64) {{ a[k as usize] = v; }}\n    action use_it(k in 0..4u64) {{ {body} }}\n    invariant ran: true;\n}}\n");
    let fine = Dir::new("total-fine", &spec("if a[k as usize] < 4 { last = a[a[k as usize] as usize] % 7 + 1; } else { if a[k as usize] < 1000 { last = a[k as usize] * 3; } }"));
    let text = fine.prove(&["--cases"], 0);
    assert!(text.contains("`panic`: no step panics, for runs of every length, by cases"), "{text}");
    assert!(text.contains("`overflow`: no step overflows, for runs of every length, by cases"), "{text}");
    assert!(text.contains("`deadlock`: no state is stuck"), "{text}");
    let over = Dir::new("total-over", &spec("last = a[k as usize] + 1;"));
    let text = over.prove(&["--cases"], 2);
    assert!(text.contains("`overflow` is not proved: a step may overflow"), "{text}");
    assert!(text.contains("not proved: `overflow`, though the 1 claims are proved by cases"), "{text}");
    let index = Dir::new("total-index", &spec("last = a[a[k as usize] as usize];"));
    let text = index.prove(&["--cases"], 2);
    assert!(text.contains("`panic` is not proved: a step may panic"), "{text}");
    let alone = index.prove(&["--cases", "--only", "ran"], 0);
    assert!(!alone.contains("`overflow`"), "--only leaves overflows out: {alone}");
}

/// A claim that overflows is no reason to leave the state out of a proof.
#[test]
fn a_proof_by_cases_assumes_no_overflow_of_a_claim_away() {
    let jump = "    var x: u8 = 0;\n    action jump() when x == 0 { x = 100; }\n";
    let hidden = Dir::new("over-hidden", &format!("spec S {{\n{jump}    invariant never: x != 100;\n    invariant c: x + 200 >= 1;\n}}\n"));
    let text = hidden.prove(&["--cases"], 1);
    assert!(text.contains("invariant `never` is broken: a run reaches"), "the overflow in `c` hides no state from `never`: {text}");
    assert!(!text.contains("`c`: proved") && !text.contains("no step overflows"), "{text}");
    let alone = Dir::new("over-claim", &format!("spec S {{\n{jump}    invariant c: x + 200 > 150;\n}}\n"));
    let text = alone.prove(&["--cases"], 2);
    assert!(text.contains("invariant `c` is not proved") && text.contains("overflows here"), "{text}");
    let each = Dir::new("over-each", "spec S {\n    var m: [u8; 3] = [0; 3];\n    action jump() when m[1] == 0 { m[1] = 100; }\n    invariant c: (0..3).all(|i| m[i] + 200 > 20);\n}\n");
    assert!(each.prove(&["--cases"], 2).contains("invariant `c` is not proved"));
    let fine = Dir::new("over-fine", "spec S {\n    var m: [u64; 3] = [0; 3];\n    var w: [u64; 3] = [0; 3];\n    action up(i: u64 in 0..3) when m[i as usize] + w[i as usize] < 9 { m[i as usize] += 1; }\n    action on(i: u64 in 0..3) when m[i as usize] + w[i as usize] < 9 { w[i as usize] += 1; }\n    invariant c: (0..3).all(|i| m[i] + w[i] <= 9);\n}\n");
    assert!(fine.prove(&["--cases"], 0).contains("`overflow`: no step overflows"));
}

#[test]
fn a_proof_by_cases_takes_no_guard_or_split_word_to_be_free_of_overflow() {
    let split = Dir::new("over-split", "spec S {\n    var x: u8 = 0;\n    action jump() when x == 0 { x = 100; }\n    var y: u8 = 0;\n    action odd() when x == 100 split on x + 200 in 200..204 { y = 1; }\n    invariant c: y == 0;\n}\n");
    let text = split.prove(&[], 2);
    assert!(text.contains("the split of `odd` on") && text.contains("does not cover its steps") && !text.contains("`c`: proved"), "{text}");
    let reads = Dir::new("panic-guard", "spec S {\n    var x: u64 = 0;\n    var y: u64 = 0;\n    var m: [u8; 3] = [0; 3];\n    action jump() when x == 0 { x = 7; }\n    action odd() when x != 7 || m[x as usize] == 0 split on y in 0..3 { y = 1; }\n    invariant c: y <= 1;\n}\n");
    let text = reads.prove(&[], 2);
    assert!(text.contains("its guard or a split word may panic") && !text.contains("no step panics"), "{text}");
}

#[test]
fn a_proof_by_cases_does_not_vouch_for_code_it_cannot_read() {
    let dir = Dir::new("unread", "spec S {\n    var x: u64 = 0;\n    var m: [u8; 3] = [0; 3];\n    action jump() when x == 0 { log!(\"{}\", m[x as usize + 7]); x = 1; }\n    invariant c: x <= 1;\n}\n");
    let text = dir.prove(&["--cases"], 2);
    assert!(text.contains("`panic` is not proved") && !text.contains("no step panics"), "{text}");
}

#[test]
fn a_proof_by_cases_covers_the_start() {
    let start = Dir::new("over-start", "param Z: u8 = 1;\nspec S {\n    var x: u8 = Z + 200;\n    var y: u8 = 0;\n    action jump() when x == 44 { y = 1; }\n    invariant c: y <= 1;\n}\n");
    let text = start.prove(&["--cases"], 2);
    assert!(text.contains("`overflow` is not proved") && text.contains("step: the start"), "{text}");
}

/// `hard` is false for one value of `V`, which z3 doesn't find with so little work, and `rests` with it.
#[test]
fn a_claim_by_cases_does_not_rest_on_one_that_z3_gave_up_on() {
    let spec = "param V: u64 = 1;\nspec S {\n    var x: u64 = 0;\n    var y: u64 = 0;\n    var z: u64 = 0;\n    action first() when x == 0 { x = V; }\n    action note() when x != 0 { z = if x.wrapping_mul(x).wrapping_mul(x).wrapping_add(x.wrapping_mul(12346)) == 0x1234567812345679 { 1 } else { 0 }; }\n    action tell() when z == 1 { y = 1; }\n    invariant rests: y == 0;\n    invariant hard: z == 0;\n    invariant own: y <= 1;\n}\n";
    let dir = Dir::new("rests", spec);
    for args in [&["--cases"][..], &["--cases", "--no-split"]] {
        let text = dir.prove_at(20_000, args, 2);
        assert!(text.contains("`hard` is not proved: z3 gave up on it"), "{text}");
        assert!(text.contains("`rests` is not proved") && !text.contains("`rests`: proved"), "{text}");
        assert!(text.contains("invariant `own`: proved"), "what does not rest on it stands: {text}");
    }
}

/// `DANGER_PROVE_NO_OVERFLOW` once took every overflow of a step to be impossible.
#[test]
fn no_setting_assumes_an_overflow_away() {
    let dir = Dir::new("setting", "spec S {\n    var x: u8 = 0;\n    action up() { x += 1; }\n    invariant t: x <= 254 || x == 255;\n}\n");
    let out = Command::new(env!("CARGO_BIN_EXE_danger")).current_dir(&dir.0).env("DANGER_PROVE_NO_OVERFLOW", "1").args(["prove", "m.dg", "--cases"]).output().unwrap();
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(!out.status.success() && !text.contains("no step overflows"), "{text}");
}

/// Two processes that each hold one of two units wait for the other's for ever.
#[test]
fn a_proof_refuses_units_taken_while_holding_some() {
    let shared = "shared s: Semaphore level 4 = 2;\nshared a: Mutex<u64> level 2 = 0;\n";
    let claim = "invariant t: true;\n";
    let twice = Dir::new("units-twice", &format!("{shared}proc p[i in 0..2] {{ acquire s {{ acquire s {{ lock g = a {{ *g = 1; }} }} }} }}\n{claim}"));
    let text = twice.prove(&[], 4);
    assert!(text.contains("`acquire s` while this process holds units of `s`"), "{text}");
    let left = Dir::new("units-left", &format!("{shared}proc p {{ loop {{ acquire s {{ break; }} }} }}\n{claim}"));
    assert!(left.prove(&[], 4).contains("this leaves the block that holds units of `s`"));
    let once = Dir::new("units-once", &format!("{shared}proc p[i in 0..2] {{ acquire s {{ lock g = a {{ *g = 1; }} }} }}\n{claim}"));
    assert!(once.prove(&[], 0).contains("`deadlock`: no set of processes waits for one another"));
}

#[test]
fn a_lemma_that_holds_up_to_an_overflow_is_not_assumed_past_it() {
    let fresh = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default().as_nanos();
    let dir = Dir::new("until", &format!("spec S {{\n    var x: u8 = 0;\n    var s: u64 = 0;\n    var z: u64 = 0;\n    action a() {{ x += 1; s = 1; }}\n    action b() when s == 1 && x == 0 {{ z = 1; }}\n    lemma few: s == 0 || x >= 1;\n    invariant small: z == 0;\n}}\n// {fresh}\n"));
    let (_, text) = dir.run("prove", &[]);
    assert!(text.contains("lemma `few`: proved for runs of every length, up to the first integer overflow"), "{text}");
    let (code, text) = dir.run("prove", &["--only", "small", "--assume", "few"]);
    assert!(code == 4 && !text.contains("`small` is proved"), "{text}");
}

/// An expectation of a spec that splits is judged by the proof by cases.
#[test]
fn a_proof_by_cases_says_which_params_it_holds_at_the_model_s_value() {
    let fast = |name: &str, split: &str, rest: &str| Dir::new(name, &format!("param FAST: bool = true;\nspec S {{\n    var x: u64 = 0;\n    action a() when !FAST{split} {{ x = 1; }}\n    invariant z: x == 0;\n}}\n{rest}"));
    let text = fast("held", "", "").prove(&["--cases"], 0);
    assert!(text.contains("`z`: proved for runs of every length, only with FAST = true, by cases"), "{text}");
    assert!(text.contains("no step panics, for runs of every length, only with FAST = true, by cases"), "{text}");
    assert!(text.contains("no step overflows, for runs of every length, only with FAST = true, by cases"), "{text}");
    let kind = Dir::new("held-enum", "#[derive(Clone, Copy, PartialEq, Eq)]\nenum Mode { Fast, Slow }\nparam MODE: Mode = Mode::Fast;\nspec S {\n    var x: u64 = 0;\n    action a() when MODE == Mode::Slow { x = 1; }\n    invariant z: x == 0;\n}\n");
    let text = kind.prove(&["--cases"], 0);
    assert!(text.contains("`z`: proved for runs of every length, only with MODE = Mode :: Fast, by cases"), "{text}");
    let number = Dir::new("free", "param N: u64 = 2;\nspec S {\n    var x: u64 = 0;\n    action a() when x < N { x += 1; }\n    invariant z: x <= N;\n}\n");
    assert!(number.prove(&["--cases"], 0).contains("`z`: proved for runs of every length, by cases"));
    let limited = Dir::new("bounded", "param N: u64 = 2;\nmodel { constraint N <= 3; }\nspec S {\n    var x: u64 = 0;\n    action a() when x < N { x += 1; }\n    invariant z: x <= 3;\n}\n");
    assert!(limited.prove(&["--cases"], 0).contains("`z`: proved for runs of every length and every N where N <= 3, by cases"));
    let every = fast("held-every", " split on x in 0..2", "expect [] => proved z for every size;\n");
    let (code, text) = every.run("test", &["--spec", "S"]);
    assert!(code != 0, "FAST = false breaks `z`: {text}");
    let fresh = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default().as_nanos();
    let ledger = fast("held-ledger", "", &format!("// {fresh}\n"));
    ledger.prove(&["--cases"], 0);
    let (code, text) = ledger.run("prove", &["--cases", "--only", "panic", "--assume", "z"]);
    assert!(code == 4 && text.contains("--assume z: no run"), "{text}");
}

#[test]
fn a_run_shown_by_cases_has_only_steps_that_it_takes() {
    let dir = Dir::new("idle", "spec S {\n    var x: u64 = 1;\n    action up() when x < 9 split on x in 0..50 { x += 1; }\n    invariant low: x <= 4;\n}\n");
    let text = dir.prove(&[], 1);
    assert!(text.contains("4. up with x == 4") && !text.contains("5. up"), "four steps lead from 1 to 5: {text}");
}

/// An `acquire` of more units than the model gives its semaphore is refused only where the scenario that
/// the model selects runs it: under `if SCEN == 2`, model `one` never does (host_fixed.dg's `merge_task`
/// under `model leases`, which 8ab295b8f refused), and model `two` does.
#[test]
fn a_proof_refuses_units_beyond_the_capacity_only_where_the_scenario_runs() {
    let source = "param SCEN: u64 = 0;\nparam CAP: u64 = 1;\nmodel one { SCEN = 1; CAP = 0; }\nmodel two { SCEN = 2; CAP = 0; }\n\
                  shared s: Semaphore level 4 = CAP;\nshared x: u64 = 0;\nshared m: Mutex<u64> level 2 = 0;\n\
                  proc p dormant { if SCEN == 2 { acquire s { lock g = m { *g += 1; } } } store x = 1; }\n\
                  proc main { if SCEN == 1 || SCEN == 2 { start p; } }\ninvariant small: x <= 1;\n";
    let dir = Dir::new("units-of-another-scenario", source);
    let text = dir.prove(&["--fresh", "--model", "one"], 0);
    assert!(text.contains("invariant `small`: proved"), "{text}");
    let text = dir.prove(&["--fresh", "--model", "two"], 4);
    assert!(text.contains("`acquire s(1)` waits for more units than `s` has (0)"), "{text}");
}

/// A local that every path to a place last set to a literal holds it there, with no fact to find: `n` is 2 at
/// the `store`, which the search used to need `p.n == 2` for. Where a branch may set it to something else,
/// nothing is known of it, and the claim that rested on it breaks.
#[test]
fn a_local_set_to_a_literal_holds_it_where_every_path_did() {
    let source = "shared x: u64 = 0;\nshared y: u64 = 0;\nproc p { let mut n: u64 = 7; n = 2; let v: u64 = load y; store x = n + v; }\ninvariant two: x == 0 || x == 2;\n";
    let text = Dir::new("literal-local", source).prove(&["--fresh"], 0);
    assert!(text.contains("invariant `two`: proved") && !text.contains("p.n == 2"), "{text}");
    let bumped = source.replace("let v: u64 = load y;", "let v: u64 = load y; if v == 0 { n = 1; }");
    let text = Dir::new("literal-local-bumped", &bumped).prove(&["--fresh"], 1);
    assert!(text.contains("invariant `two` is not proved"), "{text}");
    // A local set to another that held a literal holds it too.
    let copied = source.replace("let mut n: u64 = 7; n = 2;", "let m: u64 = 2; let mut n: u64 = m;");
    let text = Dir::new("literal-local-copied", &copied).prove(&["--fresh"], 0);
    assert!(text.contains("invariant `two`: proved") && !text.contains("p.n == 2"), "{text}");
    // A `for` keeps its bound in a local of its own that no statement sets: nothing is known of it at the start.
    let counted = "shared x: u8 = 0;\nproc p { for v in 0..2u8 { store x = v + 1; } }\ninvariant never: x == 0;\n";
    let text = Dir::new("literal-local-for", counted).prove(&["--fresh"], 1);
    assert!(text.contains("invariant `never` is not proved"), "{text}");
}

/// A `leads_to` whose answer the scenario's held params make true in every state is proved with no search; in
/// the scenario that runs its process it is searched for, and here not proved, since `b` waits for ever.
#[test]
fn a_promise_that_the_scenario_answers_needs_no_search() {
    let source = "param SCEN: u64 = 1;\nmodel one { SCEN = 1; }\nmodel two { SCEN = 2; }\nshared x: u64 = 0;\n\
                  proc main { if SCEN == 1 { start a; } if SCEN == 2 { start b; } }\n\
                  proc a dormant { store x = 1; label done; }\n\
                  proc b dormant { loop { let v: u64 = load x; if v == 5 { break; } } label done; }\n\
                  invariant small: x <= 1;\nproperty b_ends: SCEN != 2 || true leads_to SCEN != 2 || b.done();\n";
    let dir = Dir::new("held-answer", source);
    let text = dir.prove(&["--fresh", "--model", "one"], 0);
    assert!(text.contains("`b_ends`: proved for runs of every length, only with SCEN = 1, since the scenario's params answer it in every state"), "{text}");
    let text = dir.prove(&["--fresh", "--model", "two"], 0);
    assert!(text.contains("property `b_ends` is not proved"), "{text}");
}

#[test]
fn saturating_and_wrapping_arithmetic_needs_no_guard() {
    let model = "shared x: u8 = 250;\nshared y: i8 = 120;\nproc p { let v: u8 = load x; store x = v.saturating_add(10); let w: i8 = load y; store y = w.saturating_add(10).saturating_sub(1); let z: u8 = load x; store x = z.wrapping_add(10); }\ninvariant capped: x == 250 || x == 255 || x == 9;\ninvariant icapped: y == 120 || y == 126;\n";
    let text = Dir::new("saturating", model).prove(&[], 0);
    assert!(text.contains("invariant `capped`: proved") && text.contains("invariant `icapped`: proved"), "{text}");
    assert!(text.contains("`overflow`: proved"), "{text}");
}

/// A step that branches on `st[0]` through a long loop: whole, its overflows are too much for z3
/// at a small work, and with `st[0]` written as each literal every case is small. `EXTRA` goes at
/// the end of `g`, `CLAIM` is the spec's claim.
const BRANCHY: &str = "pub fn g(st: [u64; 4]) -> u64 {
    let mut v: u64 = st[1] % 16;
    for r in 0..6u64 {
        if st[0] == 0 { v = (v * 3) % 64; }
        else if st[0] == 1 { v = (v + 5) % 64; }
        else if st[0] == 2 { v = (v * 5 + 1) % 64; }
        else if st[0] == 3 { v = (v ^ st[2]) % 64; }
        else if st[0] == 4 { v = (v * 7 + st[3] % 8) % 64; }
        else if st[0] == 5 { v = (v + v / 3) % 64; }
        else { v = v % 32; }
    }
    EXTRA
    v * 1000
}

spec Hard {
    var st: [u64; 4] = [0; 4];
    var last: u64 = 0;
    action set_st(k in 0..4u64, v in 0..18446744073709551615u64) { st[k as usize] = v; }
    action go() { last = g(st); }
    invariant CLAIM;
}
";

fn branchy(extra: &str, claim: &str) -> String {
    BRANCHY.replace("EXTRA", extra).replace("CLAIM", claim)
}

#[test]
fn a_case_that_z3_gives_up_on_is_split_and_its_cells_proved() {
    const WORK: u64 = 35_000;
    let dir = Dir::new("autosplit", &branchy("", "ran: true"));
    let text = dir.prove_at(WORK, &["--cases", "--no-split"], 2);
    assert!(text.contains("`overflow` is not proved: z3 gave up on it across 1 step: `go`"), "the whole step is too much: {text}");
    let text = dir.prove_at(WORK, &["--cases"], 0);
    assert!(text.contains("`overflow`: no step overflows, for runs of every length, by cases"), "{text}");
    assert!(text.contains("z3 gave up, so the cases were split: `go` on st[0] in 0..6"), "{text}");
    assert!(text.contains("give its action `split on st[0] in 0..6 | _`"), "the split to pin: {text}");
    // Pinned, the split is the same proof, with nothing left to split.
    let pinned = Dir::new("autosplit-pinned", &branchy("", "ran: true").replace("action go() {", "action go() split on st[0] in 0..6 | _ {"));
    let text = pinned.prove_at(WORK, &["--no-split"], 0);
    assert!(text.contains("`overflow`: no step overflows"), "{text}");
    assert!(!text.contains("the cases were split"), "{text}");
}

#[test]
fn a_split_never_proves_a_claim_that_a_cell_breaks() {
    // An overflow in one cell: whole, z3 gives up; split, the cell st[0] == 5 has a counterexample.
    let dir = Dir::new("autosplit-overflow", &branchy("if st[0] == 5 && st[3] > 4000000000000000000 { return (v + st[3]) * 1000; }", "ran: true"));
    let text = dir.prove_at(35_000, &["--cases", "--no-split"], 2);
    assert!(text.contains("`overflow` is not proved: z3 gave up on it"), "{text}");
    let text = dir.prove_at(35_000, &["--cases"], 2);
    assert!(text.contains("`overflow` is not proved: a step may overflow"), "{text}");
    assert!(text.contains("step: go with st[0] == 5"), "{text}");
    assert!(!text.contains("no step overflows"), "{text}");
    // A false invariant, the same way.
    let dir = Dir::new("autosplit-claim", &branchy("if st[0] == 5 && st[3] == 99 { return 64000; }", "small: last < 64000"));
    let text = dir.prove_at(35_000, &["--cases", "--no-split"], 2);
    assert!(text.contains("invariant `small` is not proved: z3 gave up on it"), "{text}");
    let text = dir.prove_at(35_000, &["--cases"], 2);
    assert!(text.contains("invariant `small` is not proved: it is not inductive"), "{text}");
    assert!(text.contains("step: go with st[0] == 5"), "{text}");
    assert!(text.contains("st[0] = 5") && text.contains("st[3] = 99"), "{text}");
    assert!(!text.contains("`small`: proved"), "{text}");
}

#[test]
fn an_open_split_has_a_case_for_the_rest_and_needs_no_cover() {
    // `up` steps from x == 5 too, which `0..2 | _` leaves to the rest: the closed split of the same
    // values does not cover it.
    let open = Dir::new("open-split", &SPLIT.replace("action up() when x < 3 split on x in 0..4", "action up() when x < 3 split on x in 0..2 | _"));
    let text = open.prove(&[], 0);
    assert!(text.contains("invariant `le`: proved for runs of every length, by cases"), "{text}");
    assert!(!text.contains("does not cover"), "{text}");
    let split = Dir::new("open-split-false", &SPLIT.replace("action up() when x < 3 split on x in 0..4", "action up() when x < 4 split on x in 0..2 | _"));
    let text = split.prove(&[], 1);
    assert!(text.contains("invariant `le` is broken: a run reaches a state that violates it"), "the rest cell breaks it: {text}");
    assert!(text.contains("4. up with x not in 0..2"), "{text}");
}

#[test]
fn prove_spec_cases_runs_without_z3_on_path() {
    let model = "spec S {\n    var x: u64 = 0;\n    action up() when x < 3 split on x in 0..3 { x = x + 1; }\n    invariant small: x <= 3;\n}\n";
    let dir = Dir::new("danger-z3-cases", model);

    // With PATH="", `prove --spec --cases` uses the built-in pure-.dg solver and proves `small`.
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_danger"))
        .args(["prove"])
        .arg(dir.0.join("m.dg"))
        .args(["--spec", "S", "--cases"])
        .env("PATH", "")
        .output()
        .expect("run danger prove --spec --cases with PATH=''");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "expected prove --spec --cases to succeed with PATH='':\n{text}");
    assert!(text.contains("`small`: proved"), "{text}");
}

#[test]
fn wide_spec_domain_is_refused_before_building_and_omits_check_suggestion() {
    let model = "spec Wide {\n    var x: u64 = 0;\n    action go(k in 0..u64::MAX) { x = k; }\n    invariant small: x < 5;\n}\n";
    let dir = Dir::new("wide-spec-domain", model);
    let target = dir.0.join("target");
    std::fs::create_dir_all(&target).unwrap();
    let check = std::process::Command::new(env!("CARGO_BIN_EXE_danger"))
        .args(["check"])
        .arg(dir.0.join("m.dg"))
        .args(["--spec", "Wide"])
        .env("DANGER_TARGET_DIR", &target)
        .output()
        .expect("danger check runs");
    let check_text = format!("{}{}", String::from_utf8_lossy(&check.stdout), String::from_utf8_lossy(&check.stderr));
    assert_eq!(check.status.code(), Some(3), "{check_text}");
    assert!(check_text.contains("action `go` ranges parameter `k`"), "{check_text}");
    assert!(!target.join("danger-build").exists(), "should refuse before compiling checker: {check_text}");

    let prove_text = dir.prove(&["--spec", "Wide"], 2);
    assert!(prove_text.contains("not a run:"), "{prove_text}");
    assert!(!prove_text.contains("To search the runs for one that breaks the claim"), "{prove_text}");
    assert!(!prove_text.contains("danger check"), "{prove_text}");
}

#[test]
fn vec_macro_in_struct_constructor_proves() {
    let model = r#"
struct BitWriter {
    out: Vec<u8>,
    pos: usize,
}
impl BitWriter {
    fn new(cap: usize) -> Self {
        BitWriter { out: vec![0u8; cap.max(64)], pos: 0 }
    }
}
fn check_writer(cap: usize) -> bool {
    let w = BitWriter::new(cap);
    let xs: Vec<u8> = vec![1u8, 2, 3];
    let mut ys: Vec<u8> = vec![];
    ys.push(7u8);
    w.out.len() >= 64 && w.out[0] == 0 && xs.len() == 3 && xs[1] == 2 && ys.len() == 1 && ys[0] == 7
}
shared ok: bool = true;
proc p {
    let res = check_writer(8);
    store ok = res;
}
invariant all_ok: ok;
"#;
    let text = Dir::new("vec-macro-ctor", model).prove(&[], 0);
    assert!(text.contains("invariant `all_ok`: proved"), "{text}");
}

#[test]
fn action_parameters_auto_split_and_giveup_names_largest_subterm() {
    let model = r#"
pub fn param_step(h: u64, k: u64, f: u64) -> u64 {
    let mut v: u64 = k % 16;
    for r in 0..6u64 {
        if f == 0 { v = (v * 3) % 64; }
        else if f == 1 { v = (v + 5) % 64; }
        else if f == 2 { v = (v * 5 + 1) % 64; }
        else if f == 3 { v = (v ^ h) % 64; }
        else if f == 4 { v = (v * 7 + h % 8) % 64; }
        else if f == 5 { v = (v + v / 3) % 64; }
        else { v = v % 32; }
    }
    v * 1000
}
spec ParamsOnly {
    var bad: bool = false;
    action call(h: u64 in 0..6, k: u64 in 0..40, f: u64 in 0..6) {
        if param_step(h, k, f) >= 64000 { bad = true; }
    }
    invariant ok: !bad;
}
"#;
    const WORK: u64 = 15_000;
    let dir = Dir::new("param-autosplit", model);
    let nosplit = dir.prove_at(WORK, &["--cases", "--no-split"], 2);
    assert!(nosplit.contains("too large, not refuted"), "{nosplit}");
    assert!(nosplit.contains("largest sub-term:"), "{nosplit}");
    assert!(!nosplit.contains("add a `lemma` to the spec that rules out each counterexample"), "{nosplit}");

    let split = dir.prove_at(WORK, &["--cases"], 0);
    assert!(split.contains("invariant `ok`: proved"), "{split}");
    assert!(split.contains("z3 gave up, so the cases were split:"), "{split}");

    let bad_model = model.replace("if param_step(h, k, f) >= 64000", "if param_step(h, k, f) >= 64000 || (f == 3 && h == 2 && k == 17)");
    let bad_dir = Dir::new("param-autosplit-false", &bad_model);
    let bad_text = bad_dir.prove_at(WORK, &["--cases"], 2);
    assert!(!bad_text.contains("`ok`: proved"), "{bad_text}");
}

#[test]
fn cases_split_minimizes_cti_and_reports_rescuer() {
    let model = r#"
spec ScopedCases {
    var mode: u64 = 0;
    var x: u64 = 0;
    var noise: u64 = 0;
    action step() split on mode in 0..4 {
        if mode == 0 && x < 5 {
            x = x + 1;
        } else if mode == 1 && noise < 10 {
            noise = noise + 1;
        } else if mode == 2 && x == 5 {
            x = 99;
        }
    }
    lemma low_mode: mode <= 1;
    invariant small: x != 99;
}
"#;
    let dir = Dir::new("scoped-cases", model);
    // F6.10: --only limits what is reported, not what is assumed. With `low_mode` assumed at both
    // ends of every step, the mode == 2 case has no state, and `small` proves.
    let text = dir.prove(&["--cases", "--only", "small"], 2);
    assert!(text.contains("`small` is proved only given `low_mode`"), "{text}");
    assert!(text.contains("the file's other 1 claim is assumed at both ends of every step"), "names what it rests on: {text}");

    // Without the lemma the same claim fails by cases, with the smallest counterexample: x = 5,
    // the unrelated noise word minimized to 0.
    let bare = Dir::new("scoped-cases-bare", &model.replace("    lemma low_mode: mode <= 1;\n", ""));
    let text = bare.prove(&["--cases", "--only", "small"], 2);
    assert!(text.contains("not inductive"), "{text}");
    assert!(text.contains("x = 5"), "expected minimal x = 5 in CTI: {text}");
    assert!(!text.contains("noise ="), "unrelated noise word should minimize to 0: {text}");

    let proved = dir.prove(&["--cases"], 0);
    assert!(proved.contains("invariant `small`: proved"), "{proved}");
}

#[test]
fn full_array_copy_loop_builds_few_terms_and_proves() {
    let model = r#"
fn step_world(w: [u64; 1320], s: u64) -> [u64; 1320] {
    let mut v: [u64; 1320] = w;
    let idx: usize = (s % 16) as usize;
    v[idx] = v[idx] % 10;
    let mut out: [u64; 1320] = [0; 1320];
    for k in 0..1320usize {
        out[k] = v[k];
    }
    out
}
spec BigWorld {
    var world: [u64; 1320] = [0; 1320];
    action turn(s: u64 in 0..64) {
        world = step_world(world, s);
    }
    invariant untouched: world[1000] == 0;
    invariant bounded_slot: world[0] < 10;
}
"#;
    let dir = Dir::new("big-world-copy", model);
    let text = dir.prove(&["--fresh", "--cases"], 0);
    assert!(text.contains("invariant `untouched`: proved"), "{text}");
    assert!(text.contains("invariant `bounded_slot`: proved"), "{text}");
    assert!(text.contains("`overflow`: no step overflows"), "{text}");
    assert!(text.contains("`panic`: no step panics"), "{text}");
}

#[test]
fn batched_split_proves_many_cases_and_catches_single_case_bug() {
    let make = |cond: &str| {
        format!(
            r#"
spec BatchedMany {{
    var mode: u64 = 0;
    var bad: bool = false;
    action set_mode(m: u64 in 0..4) {{ mode = m; }}
    action step(k: u64 in 0..32) split on mode in 0..4 {{
        if {cond} {{ bad = true; }}
    }}
    invariant ok: !bad;
    invariant mode_ok: mode < 4;
}}
"#
        )
    };
    let good = Dir::new("batched-good", &make("k == 99 && mode == 2"));
    let text = good.prove(&["--fresh", "--cases"], 0);
    assert!(text.contains("invariant `ok`: proved"), "{text}");
    assert!(text.contains("invariant `mode_ok`: proved"), "{text}");

    let bad = Dir::new("batched-bad", &make("k == 23 && mode == 2"));
    let text = bad.prove(&["--fresh", "--cases"], 1);
    assert!(text.contains("`ok`"), "{text}");
    assert!(text.contains("set_mode(2)"), "expected reaching prefix:\n{text}");
    assert!(text.contains("step(23) with mode == 2"), "expected exact broken case name:\n{text}");
    assert!(text.contains("BatchedMany.bad && BatchedMany.mode == 2"), "expected broken state:\n{text}");
}

/// The proof from atomic updates alone words its result in its own way, and counts like any other.
#[test]
fn a_lemma_proved_from_atomic_updates_may_be_assumed() {
    let dir = Dir::new("atomic-updates", "shared x: u64 = 0;\nproc p { loop { store x = 1; store x = 0; } }\nlemma a: x <= 1;\ninvariant b: x <= 2;\n");
    let (code, text) = dir.run("prove", &["--only", "b", "--assume", "a"]);
    assert_eq!(code, 4, "{text}");
    dir.prove(&[], 0);
    let text = dir.prove(&["--only", "b", "--assume", "a"], 0);
    assert!(text.contains("`b` is proved"), "{text}");
}
