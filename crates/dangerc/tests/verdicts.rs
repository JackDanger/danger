#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::Output;

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join("fixtures").join(name)
}

fn danger(args: &[&str]) -> Output {
    start::prover().args(args).output().expect("danger runs")
}

fn expectations_hold(name: &str) {
    let path = fixture(name);
    let output = danger(&["test", path.to_str().unwrap()]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{name}:\n{stdout}\n{}", String::from_utf8_lossy(&output.stderr));
}

#[test]
fn a_linear_message_left_queued_is_a_leak() {
    expectations_hold("leak.dg");
}

#[test]
fn relaxed_data_ordered_by_seqcst_accesses_is_robust_and_a_racing_wait_is_refused() {
    expectations_hold("robust.dg");
    let path = fixture("robust.dg");
    let output = danger(&["check", path.to_str().unwrap(), "--variant", "weak_flag"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!output.status.success(), "{stdout}");
    assert!(stdout.contains("NOT ROBUST: `store ready` by writer races with an access by reader"), "{stdout}");
    assert!(!stdout.contains("RESULT: PASS"), "{stdout}");
}

#[test]
fn a_havoc_location_returns_any_value_ever_written() {
    expectations_hold("havoc.dg");
}

#[test]
fn a_dormant_process_runs_once_started() {
    expectations_hold("dormant.dg");
}

#[test]
fn constraints_bound_the_search_and_spurious_failures_owe_no_fairness() {
    expectations_hold("bounded.dg");
}

#[test]
fn a_lock_taken_and_released_in_one_step_can_starve_a_weakly_fair_process() {
    expectations_hold("lock_lasso.dg");
}

#[test]
fn an_unfair_process_may_stop_before_it_releases_a_lock_or_sends() {
    expectations_hold("unfair_unlock.dg");
    expectations_hold("unfair_send.dg");
}

/// A fixture whose assertions hold in every schedule: the native program must pass as written and
/// must fail on the variant that breaks it, as the model does.
fn native_agrees(name: &str, broken: &str) {
    let path = fixture(name);
    let path = path.to_str().unwrap();
    let passes = danger(&["run", path]);
    assert!(passes.status.success(), "{name} fails natively:\n{}", String::from_utf8_lossy(&passes.stderr));
    let fails = danger(&["run", path, "--variant", broken]);
    let stderr = String::from_utf8_lossy(&fails.stderr);
    assert!(!fails.status.success() && stderr.contains("panicked"), "{name} +{broken} should panic natively:\n{stderr}");
}

#[test]
fn match_arms_interleave_as_the_native_program_does() {
    expectations_hold("match_arms.dg");
    let run = danger(&["run", fixture("match_arms.dg").to_str().unwrap()]);
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
}

#[test]
fn an_inner_local_does_not_overwrite_the_outer_one_it_shadows() {
    expectations_hold("shadowed.dg");
    native_agrees("shadowed.dg", "expect_inner");
}

#[test]
fn the_right_of_a_decided_short_circuit_never_runs() {
    expectations_hold("short_circuit.dg");
    native_agrees("short_circuit.dg", "eager_and");
    native_agrees("short_circuit.dg", "eager_or");
}

#[test]
fn a_short_circuit_guards_a_racing_load() {
    expectations_hold("short_circuit_race.dg");
}

#[test]
fn a_function_with_operations_runs_in_the_steps_of_its_caller() {
    expectations_hold("functions.dg");
    let run = danger(&["run", fixture("functions.dg").to_str().unwrap()]);
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
}

#[test]
fn an_inlined_function_returns_the_value_rust_would() {
    expectations_hold("function_values.dg");
    native_agrees("function_values.dg", "wrong_exit");
    native_agrees("function_values.dg", "wrong_order");
}

#[test]
fn the_fields_of_a_shared_struct_are_places() {
    expectations_hold("struct_fields.dg");
    native_agrees("struct_fields.dg", "skip_lock");
}

#[test]
fn each_lock_of_an_array_is_held_on_its_own() {
    expectations_hold("lock_array.dg");
    let run = danger(&["run", fixture("lock_array.dg").to_str().unwrap()]);
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
}

#[test]
fn a_lock_of_an_array_orders_only_the_accesses_under_that_element() {
    expectations_hold("lock_array_weak.dg");
    let path = fixture("lock_array_weak.dg");
    let run = danger(&["run", path.to_str().unwrap()]);
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    let output = danger(&["check", path.to_str().unwrap(), "--variant", "wrong_element"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!output.status.success() && stdout.contains("NOT ROBUST"), "{stdout}");
}

/// Rust's errors in the generated programs name the `.dg` line, in the model and natively, and
/// never the generated file.
#[test]
fn a_rust_error_points_at_the_dg_line() {
    let dir = std::env::temp_dir().join(format!("danger-errors-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, source, line, native) in [
        ("mismatch", "shared x: u64 = 0;\nproc a {\n    if true {\n        store x = \"one\";\n    }\n}\n", 4, true),
        ("function", "shared x: u64 = 0;\nfn f(a: u64) -> u64 {\n    let b = a;\n    b + nothing\n}\nproc a { store x = f(1); }\n", 4, true),
        ("guard", "shared m: Mutex<Vec<u64>> = Mutex::new(vec![]);\nproc a {\n    lock g = m {\n        g.push(1);\n        g.shove(2);\n    }\n}\n", 5, true),
        ("predicate", "shared x: u64 = 0;\nproc w[i in 0..2] { store x = 1; }\ninvariant i: x < 5\n    && w[0].missing == 1;\n", 4, false),
        ("aux", "aux n: u64 = 0;\nproc a {\n    aux {\n        n += 1;\n        n = \"two\";\n    }\n}\n", 5, false),
    ] {
        let path = dir.join(format!("{name}.dg"));
        std::fs::write(&path, source).unwrap();
        for command in ["check", "run"].into_iter().take(if native { 2 } else { 1 }) {
            let output = danger(&[command, path.to_str().unwrap()]);
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(!output.status.success() && stderr.contains(&format!("{name}.dg:{line}: ")), "{command} {name}:\n{stderr}");
            assert!(!stderr.contains("check.rs") && !stderr.contains(&format!("{name}.rs")), "{command} {name} shows generated Rust:\n{stderr}");
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

fn checked(name: &str, args: &[&str]) -> (Option<i32>, String) {
    let path = fixture(name);
    let output = danger(&[&["check", path.to_str().unwrap()], args].concat());
    (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned())
}

#[test]
fn a_pass_cut_off_by_a_constraint_says_so() {
    let (code, text) = checked("bounded.dg", &[]);
    assert_eq!(code, Some(0), "{text}");
    assert!(text.contains(" of these states broke a `constraint`"), "{text}");
    assert!(!text.contains("Every reachable state"), "{text}");
    let (_, json) = checked("bounded.dg", &["--json"]);
    assert!(json.contains(r#""outcome":"pass""#) && json.contains(r#""cut_states":"#), "{json}");
}

#[test]
fn a_property_nothing_triggers_and_a_model_without_processes_are_vacuous() {
    let (code, text) = checked("vacuous.dg", &[]);
    assert_eq!(code, Some(2), "{text}");
    assert!(text.contains("VACUOUS: `never` was never triggered") && text.contains("RESULT: VACUOUS"), "{text}");
    assert!(!text.contains("VACUOUS: `some"), "{text}");
    let (_, json) = checked("vacuous.dg", &["--json", "--model", "empty"]);
    assert!(json.contains(r#""outcome":"vacuous","verdict":null"#) && json.contains("the model has no processes"), "{json}");
    let (code, text) = checked("vacuous.dg", &["--", "--no-liveness"]);
    assert!(code == Some(2) && text.contains("--no-liveness left it out"), "{text}");
}

#[test]
fn a_predicate_that_panics_fails_the_run_and_is_named_with_a_trace() {
    expectations_hold("panicking.dg");
    for (args, name) in [
        (&["--variant", "invariant_too"][..], "ASSERTION FAILED in invariant `in_range`"),
        (&["--variant", "bound_too"][..], "ASSERTION FAILED in constraint `constraint 0`"),
        (&[][..], "ASSERTION FAILED in transition `stays`"),
    ] {
        let (code, text) = checked("panicking.dg", args);
        assert_eq!(code, Some(1), "{text}");
        assert!(text.contains(name) && text.contains("index out of bounds"), "{text}");
        assert!(text.contains("Counterexample, 3 steps") && text.contains("RESULT: FAIL"), "{text}");
    }
}

#[test]
fn a_failed_assert_is_the_answer_of_its_step_not_a_later_panic() {
    let (code, text) = checked("assert_first.dg", &["--spec", "R"]);
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("assertion failed: k < 4") && !text.contains("index out of bounds"), "{text}");
}

#[test]
fn a_refusal_names_the_mir_explorer_only_where_it_can_decide() {
    let (code, text) = checked("handoff.dg", &[]);
    assert_eq!(code, Some(3), "{text}");
    assert!(text.contains("NOT ROBUST") && text.contains("`--explorer mir` can explore"), "{text}");
    let (_, text) = checked("robust.dg", &["--variant", "weak_flag"]);
    assert!(text.contains("NOT ROBUST") && !text.contains("--explorer mir"), "{text}");
}

fn number(text: &str, before: &str) -> usize {
    let rest = text.split_once(before).unwrap_or_else(|| panic!("no `{before}` in\n{text}")).1;
    rest.split(|c: char| !c.is_ascii_digit()).next().unwrap().parse().unwrap()
}

#[test]
fn interchangeable_processes_are_explored_once_with_the_same_verdicts() {
    expectations_hold("symmetric.dg");
    for (args, code, count) in [(&[][..], 0, "explored "), (&["--variant", "overlap"][..], 1, "Counterexample, ")] {
        let (reduced_code, reduced) = checked("symmetric.dg", args);
        let (full_code, full) = checked("symmetric.dg", &[args, &["--", "--no-symmetry"]].concat());
        assert_eq!((reduced_code, full_code), (Some(code), Some(code)), "{reduced}\n{full}");
        assert!(reduced.contains("worker[0] to worker[3] are interchangeable") && !full.contains("interchangeable"), "{reduced}\n{full}");
        let (small, large) = (number(&reduced, count), number(&full, count));
        if code == 0 {
            assert!(small * 10 < large, "{small} of {large}");
        } else {
            assert_eq!(small, large);
            let last = reduced.lines().rfind(|l| l.contains("inside: [")).unwrap();
            assert!(last.ends_with("true, false, true]"), "{reduced}");
        }
    }
}

#[test]
fn an_expect_confirms_every_claim_that_it_names() {
    expectations_hold("two_broken.dg");
    let source = std::fs::read_to_string(fixture("two_broken.dg")).unwrap();
    let dir = std::env::temp_dir().join(format!("danger-names-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let test = |from: &str, to: &str| {
        let path = dir.join("model.dg");
        assert!(source.contains(from), "{from}");
        std::fs::write(&path, source.replacen(from, to, 1)).unwrap();
        let output = danger(&["test", path.to_str().unwrap()]);
        let text = [output.stdout, output.stderr].map(|s| String::from_utf8(s).unwrap()).concat();
        (output.status.code(), text)
    };
    let (code, text) = test("[twice] => violates at_most_one, done_means_one", "[twice] => violates at_most_one, never_three");
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("expected violates at_most_one, never_three, got violates at_most_one"), "{text}");
    assert!(text.contains("No run that this search made breaks `never_three`"), "{text}");
    let (code, text) = test("[twice] => violates at_most_one", "[twice] => violates at_most");
    assert_eq!(code, Some(4), "{text}");
    assert!(text.contains("unknown rule `at_most` in `expect`"), "{text}");
    let (_, text) = test("[twice] => violates at_most_one", "[twice] => violates at_most_one, at_most_one");
    assert!(text.contains("named twice"), "{text}");
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A fixed state budget no longer keeps the search on one thread: the tree of rows takes half of
/// it, and the threads share the states it keeps. The states, the steps and the verdict are the
/// same with the tree or without it, and for any number of threads.
#[test]
fn a_state_budget_and_any_number_of_threads_find_the_same_states() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/quorum_ack.dg");
    let run = |settings: &[(&str, &str)]| {
        let output = start::prover().args(["check", path.to_str().unwrap()]).envs(settings.iter().copied()).output().expect("danger runs");
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        let explored = stdout.lines().find(|l| l.starts_with("explored ")).unwrap_or_else(|| panic!("{settings:?}:\n{stdout}")).to_owned();
        let result = stdout.lines().find(|l| l.starts_with("RESULT")).unwrap_or_else(|| panic!("{settings:?}:\n{stdout}")).to_owned();
        (output.status.code(), explored, result)
    };
    let alone = run(&[("DANGER_CHECK_THREADS", "1")]);
    assert!(alone.2.starts_with("RESULT: PASS"), "{alone:?}");
    for settings in [
        &[("DANGER_CHECK_THREADS", "4")][..],
        &[("DANGER_CHECK_THREADS", "1"), ("DANGER_STATE_MEMORY_MB", "64")],
        &[("DANGER_CHECK_THREADS", "4"), ("DANGER_STATE_MEMORY_MB", "64")],
        &[("DANGER_CHECK_THREADS", "4"), ("DANGER_STATE_MEMORY_MB", "64"), ("DANGER_STATE_ROWS", "0")],
    ] {
        assert_eq!(run(settings), alone, "{settings:?}");
    }
}

/// A state made of the program's own types is kept in the tree too, which grows wider with the
/// state's queues. The search says the same as without the tree, of claims that hold and that break,
/// however many threads take the steps and ask the claims of them.
#[test]
fn a_state_of_declared_types_that_grows_is_searched_the_same_by_any_threads() {
    let source = r#"
type Round = u64;
struct Slip { by: usize, round: Round }
enum Ask { Put { slip: Slip, more: Option<(u64, bool)> }, Drop(Round), Stop }
struct Log { slips: Vec<Slip>, last: Option<Ask> }
param ROUNDS: u64 = 3;
aux log: Log = Log::default();
proc sender[i in 0..2] {
    let mut round: Round = 0;
    while round < ROUNDS {
        round += 1;
        if choose(0..2) == 0 { send to keeper[0]: Ask::Put { slip: Slip { by: i, round }, more: Some((round * 1000, true)) }; }
        else { send to keeper[0]: Ask::Drop(round); }
    }
    send to keeper[0]: Ask::Stop;
}
proc keeper[k in 0..1] mailbox<Ask> {
    let mut stopped: usize = 0;
    while stopped < 2 {
        receive {
            Ask::Put { slip, more } => { aux { log.slips.push(slip.clone()); log.last = Some(Ask::Put { slip, more }); } }
            Ask::Drop(round) => { aux { log.last = Some(Ask::Drop(round)); } }
            Ask::Stop => { stopped += 1; }
        }
    }
}
invariant short: log.slips.len() <= LONG;
transition grows: old.log.slips.len() + STEP >= log.slips.len();
CLAIM
"#;
    let dir = std::env::temp_dir().join(format!("danger-own-types-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("slips.dg");
    for (long, step, claim, code) in [
        ("6", "1", "", 0),
        ("4", "1", "", 1),
        ("6", "0", "", 1),
        ("6", "1", "property ends: eventually keeper[0].done();", 0),
    ] {
        std::fs::write(&path, source.replace("LONG", long).replace("STEP", step).replace("CLAIM", claim)).unwrap();
        let run = |settings: &[(&str, &str)]| {
            let output = start::prover().args(["check", path.to_str().unwrap()]).envs(settings.iter().copied()).output().expect("danger runs");
            let text = String::from_utf8_lossy(&output.stdout).into_owned();
            let text: Vec<_> = text.lines().filter(|l| !l.starts_with("RESULT")).map(str::to_owned).collect();
            (output.status.code(), text.join("\n"))
        };
        let plain = run(&[("DANGER_CHECK_THREADS", "1"), ("DANGER_STATE_ROWS", "0")]);
        assert_eq!(plain.0, Some(code), "{}", plain.1);
        for settings in [
            &[("DANGER_CHECK_THREADS", "1")][..],
            &[("DANGER_CHECK_THREADS", "4")],
            &[("DANGER_CHECK_THREADS", "4"), ("DANGER_STATE_MEMORY_MB", "64")],
        ] {
            assert_eq!(run(settings), plain, "{settings:?}");
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn branches_that_bind_the_same_names_by_tuple_lets_each_keep_their_own() {
    expectations_hold("tuple_lets_in_branches.dg");
}

#[test]
fn checkpoint_and_resume_finishes_peterson_including_liveness() {
    let dir = std::env::temp_dir().join(format!("danger-verdicts-ckpt-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let ckpt = dir.join("peterson.ckpt");
    let model = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/peterson.dg");
    let leg1 = start::prover()
        .args(["check", model.to_str().unwrap(), "--max-states", "30", "--checkpoint", ckpt.to_str().unwrap()])
        .output()
        .expect("danger runs");
    assert_eq!(leg1.status.code(), Some(2), "{}{}", String::from_utf8_lossy(&leg1.stdout), String::from_utf8_lossy(&leg1.stderr));
    assert!(ckpt.is_file(), "checkpoint file should exist");
    let leg2 = start::prover()
        .args(["check", model.to_str().unwrap(), "--resume", ckpt.to_str().unwrap()])
        .output()
        .expect("danger runs");
    let out = format!("{}{}", String::from_utf8_lossy(&leg2.stdout), String::from_utf8_lossy(&leg2.stderr));
    assert_eq!(leg2.status.code(), Some(0), "{out}");
    assert!(out.contains("resumed checkpoint"), "{out}");
    assert!(out.contains("no_starvation"), "{out}");
    std::fs::remove_dir_all(&dir).unwrap();
}
