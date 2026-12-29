//! `cover` goals and `danger coverage`: which states each kind of model reached, and a gate that
//! fails on an empty required cell.
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::Output;

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/coverage").join(name)
}

fn run(args: &[&str]) -> (i32, String) {
    let Output { status, stdout, stderr } = start::prover().args(args).output().expect("danger runs");
    (status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr)))
}

/// A fresh directory of this test's own, with copies of `files`.
fn scratch(test: &str, files: &[&str]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("coverage").join(test);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for f in files {
        std::fs::copy(fixture(f), dir.join(f)).unwrap();
    }
    dir
}

fn s(p: &Path) -> &str {
    p.to_str().unwrap()
}

#[test]
fn every_required_cell_is_filled_by_the_models_that_reach_it() {
    let dir = scratch("filled", &["faults.dg", "faults.jobs"]);
    let results = dir.join("res");
    let (code, text) = run(&["coverage", s(&dir.join("faults.dg")), "--jobs", s(&dir.join("faults.jobs")), "--results", s(&results), "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("\"row\":2,\"name\":\"worker 2\",\"cells\":[{\"column\":\"0 faults\",\"required\":true,\"models\":[\"none\"]},{\"column\":\"1 fault\",\"required\":true,\"models\":[\"one\"]}]"), "{text}");
    // The recovery runs only after a fault: its "0 faults" cell is optional, and empty.
    assert!(text.contains("\"row\":3,\"name\":\"recover\",\"cells\":[{\"column\":\"0 faults\",\"required\":false,\"models\":[]}"), "{text}");
    assert!(results.join("faults@none.json").exists() && results.join("faults@one.json").exists());
    // The kept answers read back to the same matrix.
    let (again, read) = run(&["coverage", s(&dir.join("faults.dg")), "--results", s(&results), "--json"]);
    assert_eq!(again, 0, "{read}");
    assert_eq!(text.split("\"rows\"").nth(1), read.split("\"rows\"").nth(1), "{text}\n{read}");
}

#[test]
fn a_process_that_never_meets_a_fault_leaves_its_cell_empty() {
    let dir = scratch("hides", &["faults.dg", "faults.jobs"]);
    let (code, text) = run(&["coverage", s(&dir.join("faults.dg")), "--jobs", s(&dir.join("faults.jobs")), "--variant", "hides"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("| 2 | worker 2 | none+hides | **EMPTY** |"), "{text}");
    assert!(text.contains("COVERAGE FAIL: empty required cells: 2 worker 2 (1 fault)"), "{text}");
}

#[test]
fn a_column_that_no_model_selects_is_empty() {
    let dir = scratch("unfaulted", &["faults.dg"]);
    std::fs::write(dir.join("faults.jobs"), "none\n").unwrap();
    let (code, text) = run(&["coverage", s(&dir.join("faults.dg")), "--jobs", s(&dir.join("faults.jobs"))]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("| 0 | worker 0 | none | **EMPTY** |"), "{text}");
}

#[test]
fn a_cell_is_required_unless_it_says_why_not() {
    let dir = scratch("strict", &["faults.dg", "faults.jobs"]);
    let source = std::fs::read_to_string(dir.join("faults.dg")).unwrap();
    let strict: String = source.lines().filter(|l| !l.trim_start().starts_with("optional")).map(|l| format!("{l}\n")).collect();
    std::fs::write(dir.join("faults.dg"), strict).unwrap();
    let (code, text) = run(&["coverage", s(&dir.join("faults.dg")), "--jobs", s(&dir.join("faults.jobs"))]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("3 recover (0 faults)"), "{text}");
}

#[test]
fn a_goal_that_no_cover_declares_is_refused() {
    let dir = scratch("typo", &["faults.dg", "faults.jobs"]);
    let source = std::fs::read_to_string(dir.join("faults.dg")).unwrap().replace("flt[p] when", "fault[p] when");
    std::fs::write(dir.join("faults.dg"), source).unwrap();
    let (code, text) = run(&["coverage", s(&dir.join("faults.dg")), "--jobs", s(&dir.join("faults.jobs"))]);
    assert!(code != 0 && code != 1, "{code}: {text}");
    assert!(text.contains("needs the goal `fault[0]`, which no `cover` declares"), "{text}");
}

#[test]
fn an_answer_that_is_no_check_is_no_evidence() {
    let dir = scratch("junk", &["faults.dg"]);
    std::fs::create_dir_all(dir.join("res")).unwrap();
    std::fs::write(dir.join("res/x.json"), "{\"command\":\"prove\"}").unwrap();
    let (code, text) = run(&["coverage", s(&dir.join("faults.dg")), "--results", s(&dir.join("res"))]);
    assert!(code != 0, "{text}");
    assert!(text.contains("not the JSON of `danger check --json`"), "{text}");
}

#[test]
fn a_check_reports_the_goals_of_a_spec() {
    let file = fixture("spec.dg");
    let (code, text) = run(&["check", s(&file), "--spec", "Count", "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("\"covered\":[\"both[0]\",\"both[1]\",\"full\"],\"uncovered\":[]"), "{text}");
    // A cover goal is no claim: reaching none of them passes, and says so.
    let (code, text) = run(&["check", s(&file), "--spec", "Count", "--model", "low", "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("\"covered\":[],\"uncovered\":[\"both[0]\",\"both[1]\",\"full\"]"), "{text}");
}
