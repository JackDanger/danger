use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join("fixtures").join(name)
}

fn danger(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_danger")).args(args).output().expect("danger runs")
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
