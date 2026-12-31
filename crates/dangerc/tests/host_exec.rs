//! The execution machinery of a host process (docs/host.md): the model clock and `within K ticks`,
//! condition variables and their lost wakeups, BackgroundSchedulePool tasks, thread pools, and
//! callbacks that a foreign thread delivers or that run inline.
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::Output;

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/host_exec").join(name)
}

fn run(args: &[&str]) -> (i32, String) {
    let Output { status, stdout, stderr } = start::danger().args(args).output().expect("danger runs");
    (status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr)))
}

/// Every `expect` of the fixture matches, in both atomicity modes.
fn expectations_hold(name: &str) {
    let file = fixture(name);
    let (code, text) = run(&["test", file.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains(" matched, 0 failed"), "{text}");
}

fn scratch(name: &str, source: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("host_exec");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(name);
    std::fs::write(&file, source).unwrap();
    file
}

#[test]
fn time_passes_only_while_every_fair_process_waits() {
    expectations_hold("clock.dg");
    let (code, text) = run(&["check", fixture("clock.dg").to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("liveness `wakes` holds within 2 ticks, of the 2 it allows"), "{text}");
    let (code, text) = run(&["check", fixture("clock.dg").to_str().unwrap(), "--variant", "late"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("the goal does not hold within 1 ticks"), "{text}");
}

#[test]
fn a_notify_before_the_wait_is_a_lost_wakeup() {
    expectations_hold("lost_wakeup.dg");
}

#[test]
fn a_backstop_recovers_a_lost_notify_within_its_period() {
    expectations_hold("backstop.dg");
    let (code, text) = run(&["check", fixture("backstop.dg").to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("COVERED: changed_backstop"), "{text}");
}

#[test]
fn one_wakeup_is_not_the_condition() {
    expectations_hold("spurious.dg");
}

#[test]
fn a_task_runs_once_at_a_time_and_deactivate_waits_for_it() {
    expectations_hold("task.dg");
}

#[test]
fn a_full_pool_rejects_and_join_waits_for_every_job() {
    expectations_hold("pool.dg");
}

#[test]
fn a_callback_inline_runs_under_the_callers_locks() {
    expectations_hold("callback.dg");
}

#[test]
fn a_keeper_leader_lock_hands_over_at_expiry_through_the_watch() {
    expectations_hold("keeper.dg");
    let (code, text) = run(&["audit", fixture("keeper.dg").to_str().unwrap(), "--brief"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains(r#""outcome":"strong""#), "{text}");
}

#[test]
fn the_host_statements_say_where_they_go_wrong() {
    let cases = [
        ("nested.dg", "shared m: Mutex<bool> = false; condvar c; proc p { lock g = m { if *g { wait c until *g; } } }", "not nested in an `if`"),
        ("let.dg", "shared m: Mutex<bool> = false; condvar c; proc p { lock g = m { let x: u64 = 1; wait c until *g; } }", "declare it before the `lock`"),
        ("break.dg", "shared m: Mutex<bool> = false; condvar c; proc p { loop { lock g = m { wait c until *g; break; } } }", "set a flag and leave after the block"),
        ("sleep.dg", "proc p { sleep for 2; }", "needs the model clock: declare `clock;`"),
        ("timed.dg", "shared m: Mutex<bool> = false; condvar c; proc p { lock g = m { wait c until *g for 2; } }", "needs the model clock"),
        ("task.dg", "task t { return; }", "would leave the thread that runs it"),
        ("queue.dg", "pool q threads 1; job j(x: u64) on q { } proc p { submit j(1); }", "needs a bound on its queue"),
        ("twice.dg", "shared m: Mutex<bool> = false; condvar c; proc p { lock g = m { wait c until *g; wait c until *g; } }", "one `wait` in a `lock` block"),
    ];
    for (name, source, says) in cases {
        let file = scratch(name, source);
        let (code, text) = run(&["check", file.to_str().unwrap(), "--brief"]);
        assert_eq!(code, 4, "{name}: {text}");
        assert!(text.contains(says), "{name}: {text}");
    }
}

#[test]
fn the_audit_leaves_the_host_machinery_alone() {
    let (code, text) = run(&["audit", fixture("lost_wakeup.dg").to_str().unwrap(), "--brief"]);
    assert_eq!(code, 0, "{text}");
    assert!(!text.contains("__host") && !text.contains("__w"), "{text}");
}

#[test]
fn the_interpreter_writes_through_a_reference_to_a_whole_list() {
    // `&mut g[..]` reached a copy of the list in the interpreter, so a write through it was lost
    // and the interpreter's answer differed from the compiled checker's.
    let file = scratch(
        "slice.dg",
        "fn set(h: &mut [u64], t: usize) { h[t] = 1; }\nshared m: Mutex<[u64; 2]> = [0; 2];\nproc a { lock g = m { set(&mut g[..], 1); } }\ninvariant ok: !a.done() || m[1] == 1;\n",
    );
    let (code, text) = run(&["check", file.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
}
