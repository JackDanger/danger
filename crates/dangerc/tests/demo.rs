#[path = "support/start.rs"]
mod start;


#[test]
fn demo_shows_the_collision_and_keeps_the_full_trace_optional() {
    let cache = std::env::temp_dir().join(format!("danger-demo-{}", std::process::id()));
    let mut cmd = start::danger();
    cmd.arg("demo")
        .env("DANGER_TARGET_DIR", &cache);
    let summary = cmd.output().unwrap();
    assert!(
        summary.status.success(),
        "{}",
        String::from_utf8_lossy(&summary.stderr)
    );
    let text = String::from_utf8(summary.stdout).unwrap();
    assert!(text.contains("4 of 4") && (text.contains("3 of 4") || text.contains("2 of 4")), "{text}");
    // Which of the equally short runs is shown depends on the fields of a worker, as those that may
    // stand for each other are told apart by their hashes. In each, both write one value.
    let written = text.split("Both write ").nth(1).and_then(|rest| rest.split('.').next()).unwrap();
    assert_eq!(text.matches(&format!("write {written}")).count(), 3, "{text}");
    assert!(text.contains("already written"));
    assert!(text.contains("danger demo --trace"));
    assert!(text.contains("counter.dg"));
    assert!(text.contains("compiles a model checker"));
    assert!(text.contains("nothing_lost"));
    let example = include_str!("../../../bench/agent/counter/counter.dg");
    for statement in [
        "fetch count += 1;",
        "let seen: u64 = load count;",
        "store count = seen + 1;",
    ] {
        let line = example.lines().position(|l| l.trim() == statement).unwrap() + 1;
        assert!(text.contains(&format!("{line} │ {statement}")));
    }
    assert!(!text.contains("Counterexample,") && !text.contains('\x1b'));
    assert!(!String::from_utf8_lossy(&summary.stderr).contains("checker build"));
    let full = cmd.arg("--trace").output().unwrap();
    assert!(full.status.success());
    let trace = String::from_utf8(full.stdout).unwrap();
    assert!(trace.contains("Counterexample") && trace.contains("nothing_lost"));
    assert!(!trace.contains("danger demo --trace"));
    let _ = std::fs::remove_dir_all(cache);
}
