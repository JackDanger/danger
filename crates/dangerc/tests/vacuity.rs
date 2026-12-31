//! A claim whose guard no explored state reaches says nothing, and a variant gate states which
//! variant must break which claim.
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/vacuity").join(name)
}

fn run(args: &[&str]) -> (i32, String) {
    let output = start::prover().args(args).output().expect("danger runs");
    (output.status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr)))
}

/// A copy of the fixture in a directory of its own, as `prove` writes beside it.
fn copy(name: &str, test: &str) -> String {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("vacuity").join(test).join(name.trim_end_matches(".dg"));
    std::fs::create_dir_all(&dir).unwrap();
    let to = dir.join(name);
    std::fs::copy(fixture(name), &to).unwrap();
    to.to_str().unwrap().to_owned()
}

#[test]
fn a_claim_whose_field_always_decodes_to_zero_is_flagged() {
    let file = fixture("decode_zero.dg");
    let path = file.to_str().unwrap();
    let (code, text) = run(&["check", path, "--spec", "Install", "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains(r#""untriggered":["`fresh`: its guard `!(version(w) == 0)` is false in all 4 states"#), "{text}");
    assert!(text.contains("but its guard `!(version(w) == 0)` held in none of them"), "{text}");
    // A guard that a param or a variant fixes turns the claim off on purpose; a plain claim has none.
    for quiet in ["`scenario`", "`probe`", "`plain`"] {
        assert!(!text.contains(&format!("UNTRIGGERED: {quiet}")) && !text.contains(&format!("\"{quiet}:")), "{quiet}: {text}");
    }
    let (code, text) = run(&["check", path, "--spec", "Install", "--strict-vacuity", "--json"]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains(r#""outcome":"vacuous""#) && text.contains("was never put to the test"), "{text}");
    // Read from the right bits, the guard is reached, and nothing is flagged.
    let (code, text) = run(&["check", path, "--spec", "Install", "--variant", "read_right", "--strict-vacuity", "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(!text.contains("untriggered"), "{text}");
}

#[test]
fn a_broken_claim_with_a_guard_is_still_broken() {
    let file = fixture("decode_zero.dg");
    let path = file.to_str().unwrap();
    for strict in [false, true] {
        let mut args = vec!["check", path, "--spec", "Install", "--variant", "read_right", "--variant", "stale", "--json"];
        if strict {
            args.push("--strict-vacuity");
        }
        let (code, text) = run(&args);
        assert_eq!(code, 1, "{text}");
        assert!(text.contains(r#""id":"fresh","kind":"invariant""#) && text.contains(r#""outcome":"broken""#), "{text}");
    }
}

#[test]
fn the_claims_of_a_program_are_asked_too() {
    let file = fixture("proc_guard.dg");
    let path = file.to_str().unwrap();
    let (code, text) = run(&["check", path, "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(!text.contains("untriggered"), "{text}");
    let (code, text) = run(&["check", path, "--variant", "never_sets", "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("`handed`: its guard `done` is false in all"), "{text}");
    let (code, text) = run(&["check", path, "--variant", "never_sets", "--strict-vacuity", "--brief"]);
    assert_eq!(code, 2, "{text}");
}

#[test]
fn danger_test_runs_gates_on_the_claims_of_a_spec() {
    let (code, text) = run(&["test", &copy("gates.dg", "test"), "--brief"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains(r#""passed":10,"failed":0"#), "{text}");
    // A gate whose variant breaks nothing is false, and the test says so.
    let (code, text) = run(&["test", &copy("gates_false.dg", "test"), "--brief"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains(r#""failed":3"#), "{text}");
}

#[test]
fn check_and_prove_run_the_gates_that_their_options_select() {
    let file = copy("gates.dg", "gates");
    let (code, text) = run(&["check", &file, "--spec", "Alloc", "--model", "small", "--gates", "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains(r#""matched":3,"failed":0"#), "{text}");
    // Exactly the user's options, and the gate's variant: the bound goes with every run.
    assert!(text.contains("danger check") && text.contains("--model small --variant no_cas --json -- --until unique"), "{text}");
    let (code, text) = run(&["check", &file, "--spec", "Alloc", "--gates", "--max-states", "50000", "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains(r#""matched":1,"failed":0"#) && text.contains("--max-states 50000"), "{text}");
    let (code, text) = run(&["prove", &file, "--gates", "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains(r#""matched":2,"failed":0"#), "{text}");
    let falsely = copy("gates_false.dg", "gates");
    let (code, text) = run(&["check", &falsely, "--spec", "Alloc", "--model", "small", "--gates", "--json"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("expected violates unique, got pass"), "{text}");
    let (code, text) = run(&["prove", &falsely, "--gates", "--json"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("expected unproved unique, got settled"), "{text}");
    // A gate chooses its own variants, and a run whose options select none says so.
    let (code, text) = run(&["check", &file, "--spec", "Alloc", "--gates", "--variant", "no_cas"]);
    assert_eq!(code, 4, "{text}");
    let (code, text) = run(&["check", &file, "--spec", "Alloc", "--model", "nothing", "--gates"]);
    assert_eq!(code, 4, "{text}");
}

#[test]
fn a_spec_proved_by_cases_meets_its_proved_and_unproved_gates_in_prove_and_in_test() {
    if !start::live_z3() {
        return;
    }
    // Each claim of a proof by cases is named, so a gate on it is judged, not the whole run.
    let file = copy("gates_cases.dg", "cases");
    let (code, text) = run(&["prove", &file, "--gates", "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains(r#""matched":2,"failed":0"#), "{text}");
    let (code, text) = run(&["prove", &file, "--spec", "S", "--cases", "--gates", "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains(r#""matched":2,"failed":0"#), "{text}");
    let (code, text) = run(&["prove", &file, "--variant", "leak", "--json"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("invariant `small` is broken: a run reaches a state that violates it"), "{text}");
    // A plant that the prover does not prove is a match in `danger test`, not a fault.
    let (code, text) = run(&["test", &file, "--brief"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains(r#""passed":2,"failed":0"#), "{text}");
    // A proof by cases rests on no other claim, and both commands hold `given` to exactly that.
    let given = Path::new(&file).with_file_name("given.dg");
    std::fs::write(&given, std::fs::read_to_string(&file).unwrap().replace("=> proved small;", "=> proved small given overflow;")).unwrap();
    let given = given.to_str().unwrap();
    let (code, text) = run(&["prove", given, "--gates", "--json"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("got a proof of small that rests on no other claim"), "{text}");
    let (code, text) = run(&["test", given, "--brief"]);
    assert_eq!(code, 1, "{text}");
}

#[test]
fn forall_and_transition_guards_are_asked_by_check() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("vacuity").join("forall_trans");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("ft.dg");
    std::fs::write(
        &file,
        r#"
variant reach;
shared x: u64 = 0;
proc w[i in 0..2] {
    if reach {
        store x = 99;
    }
}
invariant all_done: forall p in w { !p.done() || x <= 99 };
transition step_hi: !(old.x == 99) || x == 99;
"#,
    )
    .unwrap();
    let path = file.to_str().unwrap();
    let (code, text) = run(&["check", path, "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("`step_hi`: its guard `old.x == 99` is false in all"), "{text}");
    assert!(text.contains("but its guard `old.x == 99` held in none of them"), "{text}");
    assert!(!text.contains("UNTRIGGERED: `all_done`") && !text.contains("\"`all_done`:"), "{text}");

    let (code, text) = run(&["check", path, "--strict-vacuity", "--json"]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains(r#""outcome":"vacuous""#), "{text}");

    let (code, text) = run(&["check", path, "--variant", "reach", "--strict-vacuity", "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(!text.contains("untriggered"), "{text}");

    // Now make the `forall` guard unreachable (no worker ever sets done_flag).
    let fa_file = dir.join("fa.dg");
    std::fs::write(
        &fa_file,
        r#"
variant finish;
shared x: u64 = 0;
proc w[i in 0..2] {
    let mut done_flag: bool = false;
    if finish {
        done_flag = true;
    }
    store x = 1;
}
invariant fa_guard: forall p in w { !p.done_flag || x <= 1 };
"#,
    )
    .unwrap();
    let fa_path = fa_file.to_str().unwrap();
    let (code, text) = run(&["check", fa_path, "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("`fa_guard`: its guard `exists p in w { p.done_flag }` is false in all"), "{text}");
    let (code, text) = run(&["check", fa_path, "--strict-vacuity"]);
    assert_eq!(code, 2, "{text}");
    let (code, text) = run(&["check", fa_path, "--variant", "finish", "--strict-vacuity", "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(!text.contains("untriggered"), "{text}");
}

#[test]
fn danger_prove_flags_unsatisfiable_guards() {
    if !start::live_z3() {
        return;
    }
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("vacuity").join("prove_unsat");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("unsat_guard.dg");
    std::fs::write(
        &file,
        r#"
shared x: u64 = 0;
shared y: u64 = 0;
proc p {
    if load x < 3 {
        fetch x += 1;
    }
}
invariant bound: x <= 3;
invariant dead: !(x > 5) || y == 99;
invariant live_g: !(x == 0) || y == 0;
"#,
    )
    .unwrap();
    let path = file.to_str().unwrap();
    let (code, text) = run(&["prove", path]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("UNTRIGGERED: `dead`: its guard `x > 5` is unsatisfiable"), "{text}");
    assert!(!text.contains("UNTRIGGERED: `live_g`"), "{text}");

    let (code, brief) = run(&["prove", path, "--brief"]);
    assert_eq!(code, 0, "{brief}");
    assert!(brief.contains(r#""untriggered":["#) && brief.contains("`dead`: its guard `x > 5` is unsatisfiable"), "{brief}");
    assert!(!brief.contains("`live_g`"), "{brief}");
}

#[test]
fn danger_prove_and_audit_report_cover_goals() {
    if !start::live_z3() {
        return;
    }
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("vacuity").join("covers_prove_audit");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("covers.dg");
    std::fs::write(
        &file,
        r#"
shared x: u64 = 0;
proc p {
    if load x < 2 {
        fetch x += 1;
    }
}
invariant bound: x <= 2;
cover hit_one: x == 1;
cover never_hit: x > 5;
"#,
    )
    .unwrap();
    let path = file.to_str().unwrap();

    let (code, text) = run(&["prove", path]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("UNREACHABLE: cover `never_hit`"), "{text}");
    assert!(!text.contains("UNREACHABLE: cover `hit_one`"), "{text}");

    let (code, brief) = run(&["prove", path, "--brief"]);
    assert_eq!(code, 0, "{brief}");
    assert!(brief.contains(r#""unreachable_covers":["never_hit"]"#), "{brief}");

    let (_, audit_json) = run(&["audit", path, "--json"]);
    assert!(audit_json.contains(r#""covered":["hit_one"]"#), "{audit_json}");
    assert!(audit_json.contains(r#""uncovered":["never_hit"]"#), "{audit_json}");
}
