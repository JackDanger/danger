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
fn a_gated_lock_notifies_its_condition_variable_after_each_release() {
    expectations_hold("gated.dg");
    // Without the gate the same holder never notifies, and the waiter is lost.
    let source = std::fs::read_to_string(fixture("gated.dg")).unwrap().replace(" gated by part_free", "");
    let file = scratch("ungated.dg", &source);
    let (code, text) = run(&["check", file.to_str().unwrap(), "--brief"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("part_free_lost_wakeup"), "{text}");
    let cases = [
        ("gated_nocv.dg", "shared m: Mutex<u64> level 2 gated by free = 0; condvar other; proc p { lock g = m { *g = 1; } }", "`m` is `gated by free`, and there is no `condvar free;`"),
        ("gated_break.dg", "shared m: Mutex<u64> level 2 gated by free = 0; condvar free; proc p { loop { lock g = m { *g = 1; break; } } }", "a `break` out of its block would release it with no notify after"),
        ("gated_wait.dg", "shared m: Mutex<u64> level 2 gated by free = 0; condvar free; proc p { lock g = m { wait free until *g == 0; } }", "a `wait` in its block releases it with no notify"),
        ("gated_sem.dg", "shared s: Semaphore level 2 gated by free = 2; condvar free; proc p { acquire s { } }", "only a `Mutex` or an array of them is `gated by`"),
        ("gated_by.dg", "shared m: Mutex<u64> level 2 gated = 0; condvar free; proc p { lock g = m { *g = 1; } }", "`gated by CV` names the condition variable"),
    ];
    for (name, source, says) in cases {
        let file = scratch(name, source);
        let (code, text) = run(&["check", file.to_str().unwrap(), "--brief"]);
        assert_eq!(code, 4, "{name}: {text}");
        assert!(text.contains(says), "{name}: {text}");
    }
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
fn a_callback_without_an_argument_is_proved_afresh_for_every_size() {
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/server_slice.dg");
    let file = scratch("server_slice_afresh.dg", &std::fs::read_to_string(example).unwrap());
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    assert_eq!(code, 0, "{text}");
    for claim in ["`panic`", "`overflow`", "`counted`", "`capacity`", "`installs`"] {
        let said = format!("{claim}: proved for runs of every length, for every value of the params where LANES >= 1 and NP >= 2\n");
        assert!(text.contains(&said), "{claim}: {text}");
    }
}

#[test]
fn a_keeper_leader_lock_hands_over_at_expiry_through_the_watch() {
    expectations_hold("keeper.dg");
    let (code, text) = run(&["audit", fixture("keeper.dg").to_str().unwrap(), "--brief"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains(r#""outcome":"strong""#), "{text}");
}

#[test]
fn a_convoy_behind_a_lock_held_across_a_slow_request_is_bounded_in_ticks() {
    expectations_hold("convoy.dg");
    let (code, text) = run(&["check", fixture("convoy.dg").to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("COVERED: convoy"), "{text}");
    let parse_states = |json: &str| -> u64 {
        let rest = json.split("\"states\":").nth(1).expect("states field");
        rest.chars().take_while(|c| c.is_ascii_digit()).collect::<String>().parse().unwrap()
    };
    let branch_states = parse_states(&text);
    // `blocking for exactly D` removes the D+1 duration branch and cuts convoy.dg's states by >2x.
    let exact_src = std::fs::read_to_string(fixture("convoy.dg"))
        .unwrap()
        .replace("blocking for ", "blocking for exactly ");
    let exact_file = scratch("convoy_exact.dg", &exact_src);
    let (code, test_out) = run(&["test", exact_file.to_str().unwrap()]);
    assert_eq!(code, 0, "{test_out}");
    assert!(test_out.contains(" matched, 0 failed"), "{test_out}");
    let (code, exact_json) = run(&["check", exact_file.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "{exact_json}");
    let exact_states = parse_states(&exact_json);
    assert!(
        exact_states * 10 <= branch_states * 6,
        "expected `blocking for exactly D` to cut convoy.dg states by >=40%: exact={exact_states}, branch={branch_states}"
    );
    // At REQUEST = 4, `blocking for exactly D` more than halves the state space.
    let big_branch = scratch(
        "convoy_big_branch.dg",
        &std::fs::read_to_string(fixture("convoy.dg"))
            .unwrap()
            .replace("param REQUEST: u64 = 2;", "param REQUEST: u64 = 4;"),
    );
    let big_exact = scratch(
        "convoy_big_exact.dg",
        &std::fs::read_to_string(&big_branch)
            .unwrap()
            .replace("blocking for ", "blocking for exactly "),
    );
    let (code, b4) = run(&["check", big_branch.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "{b4}");
    let (code, e4) = run(&["check", big_exact.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "{e4}");
    assert!(
        parse_states(&e4) * 2 <= parse_states(&b4),
        "expected >2x reduction at REQUEST=4: exact={}, branch={}",
        parse_states(&e4),
        parse_states(&b4)
    );
}

#[test]
fn a_timed_acquire_of_a_semaphore_gives_up_at_its_deadline() {
    expectations_hold("timed_acquire.dg");
}

#[test]
fn a_join_under_a_leveled_lock_waits_for_jobs_below_it() {
    expectations_hold("join_locked.dg");
}

#[test]
fn time_under_a_leveled_lock_and_the_holder_claims_say_where_they_go_wrong() {
    let keeper = "spec K { var z: u64 = 0; action multi() { z = z + 1; } }";
    let cases = [
        ("sleep_under.dg", "clock; shared m: Mutex<u64> level 5 = 0; proc p { lock g = m { sleep for 2; } }".to_string(), "declare `m` with `held across sleep"),
        ("timed_under.dg", "clock; shared a: Mutex<u64> level 5 = 0; shared m: Mutex<bool> level 2 = false; condvar c; proc p { lock x = a { lock g = m { wait c until *g for 1; } } }".to_string(), "declare `a` with `held across sleep"),
        ("untimed_under.dg", "shared a: Mutex<u64> level 5 = 0; shared m: Mutex<bool> level 2 = false; condvar c; proc p { lock x = a { lock g = m { wait c until *g; } } }".to_string(), "this waits (`wait` without a timeout"),
        ("busy_clock.dg", format!("{keeper} effect e() by K.multi blocking for 2; proc p {{ e(); }}"), "need the model clock"),
        ("busy_under.dg", format!("clock; {keeper} effect e() by K.multi blocking for 2; shared m: Mutex<u64> level 5 = 0; proc p {{ lock g = m {{ e(); }} }}"), "declare `m` with `held across e"),
        ("one_step.dg", format!("{keeper} effect e() by K.multi blocking; proc p {{ e(); }} invariant i: !p.in_effect(e);"), "is one step of the model"),
        ("units.dg", "shared lanes: Semaphore level 3 = 1; proc p { acquire lanes { } } invariant i: !lanes.held();".to_string(), "its units have no holder"),
        ("no_holder.dg", "shared m: Mutex<u64> = 0; proc p { lock g = m { } } invariant i: !m.held_by(q);".to_string(), "`q` is no process"),
        (
            "join_same.dg",
            "pool q threads 1 queue 1; shared part: Mutex<u64> level 6 = 0; job j(x: u64) on q { lock g = part { } } proc p { lock g = part { submit j(0); join q; } }".to_string(),
            "a job of `q` takes `part` (level 6), not below `part`",
        ),
        (
            "join_waits.dg",
            "pool q threads 1 queue 1; shared part: Mutex<u64> level 6 = 0; shared m: Mutex<bool> level 2 = false; condvar c; job j(x: u64) on q { lock g = m { wait c until *g; } } proc p { lock g = part { submit j(0); join q; } }".to_string(),
            "waits without a timeout",
        ),
    ];
    for (name, source, says) in cases {
        let file = scratch(name, &source);
        let (code, text) = run(&["check", file.to_str().unwrap(), "--brief"]);
        assert_eq!(code, 4, "{name}: {text}");
        assert!(text.contains(says), "{name}: {says} in {text}");
    }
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

#[test]
fn arithmetic_on_references_is_checked_as_on_numbers() {
    let source = |last: &str| {
        format!(
            "fn total(all: &[u8; 3]) -> u8 {{ let mut sum = 0; for x in all.iter() {{ sum += x; }} sum }}\nshared m: Mutex<[u8; 3]> = [1, 2, {last}];\nshared t: u8 = 0;\nproc a {{ lock g = m {{ let found: Option<usize> = g.iter().position(|&x| x + 1 == 3); let sorted: bool = (0..3).all(|l| (0..1).all(|k| g[(l * 1 + k) as usize] >= (-k + 1) as u8)); assert!(sorted); let most: Option<u8> = g.iter().map(|x| x - 1).max(); assert!(found == Some(1) && most == Some({last} - 1)); store t = total(&g); }} }}\ninvariant ok: !a.done() || t == 7;\ninvariant counted: (0..3).filter(|k| k % 2 == 0).all(|k| k + 1 <= t + 3) && (if t > 0 {{ 1 }} else {{ 0 }}) + (if t > 1 {{ 1 }} else {{ 0 }}) <= t;\n"
        )
    };
    let (code, text) = run(&["check", scratch("references.dg", &source("4")).to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    let (code, text) = run(&["check", scratch("references_over.dg", &source("254")).to_str().unwrap()]);
    assert!(code != 0 && text.contains("attempt to add with overflow"), "{code} {text}");
}

#[test]
fn a_deadline_that_passes_while_the_waiter_is_awake_ends_its_next_wait() {
    // Before the fix the waiter went back to sleep without its timer: a deadlock.
    expectations_hold("deadline.dg");
}

#[test]
fn prove_reads_the_host_forms_and_proves_a_lost_wakeup_away() {
    expectations_hold("proved.dg");
    // A copy, so that the proof the run saves stays out of the fixtures.
    let file = scratch("proved.dg", &std::fs::read_to_string(fixture("proved.dg")).unwrap());
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("invariant `ready_cv_lost_wakeup`: proved for runs of every length"), "{text}");
    // The notify that comes first breaks it in a real run.
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh", "--variant", "notify_early"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("`ready_cv_lost_wakeup`") && text.contains("a run reaches a state that violates it"), "{text}");
}

#[test]
fn a_pools_accounting_is_proved_with_the_model_for_every_number_of_threads() {
    expectations_hold("pool_lanes.dg");
    let file = scratch("pool_lanes.dg", &std::fs::read_to_string(fixture("pool_lanes.dg")).unwrap());
    let (_, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    for claim in ["lemma `work_busy_counted`", "lemma `work_queue_fits`", "invariant `loss_releases`"] {
        assert!(text.contains(&format!("{claim}: proved for runs of every length and every LANES, T,")), "{claim}: {text}");
    }
}

#[test]
fn a_jobs_argument_is_kept_whole_and_its_where_is_proved_for_every_number_of_threads() {
    // Before, a job's argument shared a word with its kind, so one at or above 2^56 lost its top bits.
    expectations_hold("pool_jobs.dg");
    let file = scratch("pool_jobs.dg", &std::fs::read_to_string(fixture("pool_jobs.dg")).unwrap());
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    assert_eq!(code, 0, "{text}");
    for claim in ["lemma `work_queued_jobs`", "lemma `work_add_argument`", "invariant `small`", "invariant `whole`"] {
        assert!(text.contains(&format!("{claim}: proved for runs of every length and every T")), "{claim}: {text}");
    }
    assert!(text.contains("`panic`: proved for runs of every length") && text.contains("`overflow`: proved for runs of every length"), "{text}");
}

#[test]
fn prove_counts_ticks_only_when_every_fair_process_waits() {
    // Time passes only when the rest wait, so the busy process's three steps come first, for every
    // SLEEP of at least one tick.
    let source = std::fs::read_to_string(fixture("clock.dg")).unwrap().replace("param SLEEP: u64 = 2;", "param SLEEP: u64 = 2;\nmodel { constraint SLEEP >= 1; }");
    let file = scratch("clock_proved.dg", &source);
    let (_, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    assert!(text.contains("invariant `zero_time`: proved for runs of every length and every SLEEP where SLEEP >= 1"), "{text}");
}

#[test]
fn host_forms_run_in_the_interpreter_and_agree_with_compiled() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/host_exec");
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .filter_map(|e| {
            let p = e.ok()?.path();
            if p.extension()? == "dg" {
                Some(p.file_name()?.to_str()?.to_owned())
            } else {
                None
            }
        })
        .collect();
    names.sort();
    assert!(!names.is_empty());
    let strip_timing = |s: &str| {
        s.lines()
            .map(|l| match l.split_once(" (") {
                Some((head, tail)) if head.starts_with("RESULT:") && tail.ends_with("s)") => head.to_owned(),
                _ => l.to_owned(),
            })
            .collect::<Vec<_>>()
            .join("\n")
    };
    for name in names {
        let base = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("host-interp-{}-{}", name.trim_end_matches(".dg"), std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let src = format!(
            "{}\nconst HOST_INTERP_RUN: u64 = {};\n",
            std::fs::read_to_string(dir.join(&name)).unwrap(),
            std::process::id()
        );
        let file = base.join(&name);
        std::fs::write(&file, src).unwrap();
        let run_with = |target: &str, checker: &str| {
            let out = start::danger()
                .args(["check", file.to_str().unwrap()])
                .env("DANGER_TARGET_DIR", base.join(target))
                .env("DANGER_CHECKER", checker)
                .output()
                .unwrap();
            (out.status.code(), strip_timing(&String::from_utf8_lossy(&out.stdout)))
        };
        let interpreted = run_with("interp", "");
        let compiled = run_with("compiled", "compiled");
        assert_eq!(interpreted, compiled, "{name}: interpreter disagreed with compiled checker");
        // Confirm the interpreter actually ran it (did not fall back to building a checker crate).
        let built_interp = base.join("interp").join("quick").exists()
            && std::fs::read_dir(base.join("interp").join("quick"))
                .map(|mut d| d.next().is_some())
                .unwrap_or(false);
        assert!(!built_interp, "{name}: fell back to compiled checker instead of interpreting");
        let _ = std::fs::remove_dir_all(&base);
    }
}

#[test]
fn a_request_that_may_fail_is_retried_with_its_identity() {
    expectations_hold("faults.dg");
    let file = scratch("faults.dg", &std::fs::read_to_string(fixture("faults.dg")).unwrap());
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    assert_eq!(code, 0, "{text}");
    for claim in ["created_once", "same_identity", "released"] {
        assert!(text.contains(&format!("invariant `{claim}`: proved for runs of every length and every TRIES")), "{claim}: {text}");
    }
    // A retry with a fresh identity after a reply that was lost creates the row a second time.
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh", "--variant", "fresh_id"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("`created_once` is not proved: a run reaches a state that violates it"), "{text}");
    // `faults` is the call's result: no `-> R` of its own.
    let bad = scratch("faults_ret.dg", "spec K { var z: u64 = 0; action multi() { z = z + 1; } } effect e() -> u64 by K.multi faults; proc p { let x: bool = e(); }");
    let (code, text) = run(&["check", bad.to_str().unwrap(), "--brief"]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("gives no `-> R` or `returns VAR` of its own"), "{text}");
    // With a clock, a call that may fail takes its ticks whatever its outcome, and a lost reply is still a run.
    let timed = scratch("faults_timed.dg", "clock;\nspec K { var z: u64 = 0; action multi() { z = z + 1; } }\n\
        effect e() by K.multi blocking for 2 faults(unknown);\nshared ok: bool = false;\n\
        proc p { let got: bool = e(); store ok = got; }\n\
        invariant effect_taken: !p.done() || K.z == 1;\ncover reply_lost: p.done() && !ok;\n");
    let (code, text) = run(&["check", timed.to_str().unwrap(), "--brief"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("\"outcome\":\"pass\"") && text.contains("\"covered\":[\"reply_lost\"]"), "{text}");
}

#[test]
fn prove_follows_the_starts_of_the_scenario_a_model_selects() {
    let source = "param SCEN: u64 = 0;\nmodel one { SCEN = 1; }\nmodel two { SCEN = 2; }\nshared m: Mutex<u64> level 5 = 0;\n\
                  proc a dormant { lock g = m { *g += 1; } }\nproc b dormant { label bumped; lock g = m { *g += 5; } }\n\
                  proc main { if SCEN == 1 { start a; } if SCEN == 2 { start b; } }\n\
                  invariant small: SCEN != 1 || *m <= 1;\nproperty settles: SCEN != 1 || true leads_to SCEN != 1 || a.done();\n";
    let file = scratch("scenarios.dg", source);
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh", "--model", "one"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("invariant `small`: proved for runs of every length, only with SCEN = 1"), "{text}");
    // `b`, which no `start` of this scenario runs, never reaches its label, and a claim may not count on it.
    let more = format!("{source}property never: SCEN != 1 || true leads_to SCEN != 1 || b.at(bumped);\n");
    let file = scratch("scenarios_b.dg", &more);
    let (_, text) = run(&["prove", file.to_str().unwrap(), "--fresh", "--model", "one"]);
    assert!(text.contains("`settles`: proved for runs of every length, only with SCEN = 1") && !text.contains("`never`: proved"), "{text}");
    // A start that the state decides is not the model's to settle.
    let file = scratch("scenarios_state.dg", "shared go: bool = false;\nproc a dormant { }\nproc main { if load go { start a; } }\ninvariant i: true;\n");
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    assert_eq!(code, 3, "{text}");
    assert!(text.contains("the dormant process `a`: the prover follows a `start`"), "{text}");
}

/// What a starter does before `start p` happens before p's first step in a proof, as in the explorer: in
/// model `early` the store comes first and the claim is proved, where the prover used to find a run that
/// breaks it; in model `late` p's store may come first, and it does.
#[test]
fn prove_starts_a_dormant_process_after_what_its_starter_did_first() {
    expectations_hold("start_order.dg");
    let file = scratch("start_order.dg", &std::fs::read_to_string(fixture("start_order.dg")).unwrap());
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh", "--model", "early"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("invariant `last_write_wins`: proved for runs of every length, only with SCEN = 1"), "{text}");
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh", "--model", "late"]);
    assert_eq!(code, 1, "{text}");
}

/// `p.after(LABEL)` holds at the label and wherever every path from p's start passes it, the same in the
/// explorer and the prover; an `if` that the scenario's params decide has only its one branch.
#[test]
fn after_a_label_holds_where_every_path_passes_it() {
    expectations_hold("after_label.dg");
    expectations_hold("after_scenario.dg");
    let file = scratch("after_label.dg", &std::fs::read_to_string(fixture("after_label.dg")).unwrap());
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("invariant `past_one`: proved for runs of every length") && text.contains("invariant `join_is_not_after`: proved"), "{text}");
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh", "--variant", "reset"]);
    assert_eq!(code, 1, "{text}");
    // Where the branches join, p need not have passed `inside`: a claim that it has breaks, in both.
    let wrong = std::fs::read_to_string(fixture("after_label.dg")).unwrap().replace("expect [reset] => violates past_one;\n", "").replace("expect [] => pass;", "invariant wrong: !p.at(joined) || p.after(inside);\nexpect [] => violates wrong;");
    let file = scratch("after_wrong.dg", &wrong);
    let (code, text) = run(&["test", file.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh", "--only", "wrong"]);
    assert_ne!(code, 0, "{text}");
    let scenario = scratch("after_scenario.dg", &std::fs::read_to_string(fixture("after_scenario.dg")).unwrap());
    let (code, text) = run(&["prove", scenario.to_str().unwrap(), "--fresh", "--model", "one"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("invariant `before_set`: proved for runs of every length, only with SCEN = 1"), "{text}");
}

#[test]
fn prove_reads_who_holds_a_lock_and_who_is_inside_a_request() {
    let source = std::fs::read_to_string(fixture("convoy.dg")).unwrap().replace("param REQUEST: u64 = 2;", "param REQUEST: u64 = 2;\nmodel { constraint REQUEST < 1000; }");
    let file = scratch("convoy_proved.dg", &source);
    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("invariant `request_under_lock`: proved for runs of every length and every REQUEST"), "{text}");
    assert!(text.contains("invariant `reader_never_holds_in_request`: proved for runs of every length and every REQUEST"), "{text}");
    // The request's ticks are a wait for the clock, which the lock ranks allow.
    assert!(text.contains("`deadlock`: no set of processes waits for one another") && text.contains("or for the clock"), "{text}");
}

#[test]
fn a_timed_acquire_keeps_the_units_of_its_semaphore() {
    let file = scratch("timed_acquire.dg", &std::fs::read_to_string(fixture("timed_acquire.dg")).unwrap());
    let (_, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    assert!(text.contains("lemma `lanes_conserved`: proved for runs of every length and every WAIT"), "{text}");
}

#[test]
fn a_job_and_a_callback_get_every_bit_of_their_argument() {
    // The queue kept an argument above the job's number in one word, so the high 8 bits were lost and
    // a claim that no job saw them was proved.
    let forms = [("job", "pool work threads 1 queue 2;", "job take(x: u64) on work", "submit"), ("callback", "events keeper capacity 2;", "callback take(x: u64) on keeper", "fire")];
    for (form, host, item, hand) in forms {
        for arg in ["72057594037927936", "18446744073709551615"] {
            let source = format!("{host}\nshared got: u64 = 7;\n{item} {{ store got = x; }}\nproc p {{ {hand} take({arg}); {hand} take(3); }}\ninvariant small: got < 8;\ninvariant kept: got == 7 || got == {arg} || got == 3;\n");
            let file = scratch(&format!("{form}_argument.dg"), &source);
            let (code, text) = run(&["check", file.to_str().unwrap()]);
            assert_eq!(code, 1, "{form} {arg}: {text}");
            assert!(text.contains("INVARIANT VIOLATED: `small`") && !text.contains("VIOLATED: `kept`"), "{form} {arg}: {text}");
            let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
            assert_eq!(code, 1, "{form} {arg}: {text}");
            assert!(!text.contains("`small`: proved"), "{form} {arg}: {text}");
        }
        // A smaller argument shares the word of its job's number, and its largest value fits.
        let source = format!("{host}\nshared got: u64 = 7;\n{} {{ store got = x as u64; }}\nproc p {{ {hand} take(4294967295); }}\ninvariant kept: got == 7 || got == 4294967295;\ninvariant unseen: got == 7;\n", item.replace("u64", "u32"));
        let file = scratch(&format!("{form}_argument_32.dg"), &source);
        let (code, text) = run(&["check", file.to_str().unwrap()]);
        assert_eq!(code, 1, "{form}: {text}");
        assert!(text.contains("INVARIANT VIOLATED: `unseen`") && !text.contains("VIOLATED: `kept`"), "{form}: {text}");
    }
}

#[test]
fn jobs_with_and_without_an_argument_run_in_the_order_they_were_queued() {
    // Five entries in a queue of two, so that its words are used again.
    let forms = [("job", "pool work threads 1 queue 2;", "on work", "submit"), ("callback", "events keeper capacity 2;", "on keeper", "fire")];
    for (form, host, on, hand) in forms {
        let plain = if form == "job" { "plain()" } else { "plain" };
        let source = format!(
            "{host}\nshared next: Mutex<u64> = 0;\nshared wrong: u64 = 0;\n\
             {form} take(x: u64) {on} {{ lock n = next {{ if !((*n == 0 && x == 18446744073709551615) || (*n == 2 && x == 72057594037927936) || (*n == 3 && x == 5)) {{ store wrong = 1; }} *n += 1; }} }}\n\
             {form} plain {on} {{ lock n = next {{ if *n != 1 && *n != 4 {{ store wrong = 1; }} *n += 1; }} }}\n\
             proc p {{\n    {hand} take(18446744073709551615);\n    {hand} {plain};\n    lock n = next until *n >= 2 {{ }}\n    {hand} take(72057594037927936);\n    {hand} take(5);\n    \
             lock n = next until *n >= 4 {{ }}\n    {hand} {plain};\n}}\ninvariant in_order: wrong == 0;\ninvariant never_all: *next < 5;\n"
        );
        let file = scratch(&format!("{form}_order.dg"), &source);
        let (code, text) = run(&["check", file.to_str().unwrap()]);
        assert_eq!(code, 1, "{form}: {text}");
        assert!(text.contains("INVARIANT VIOLATED: `never_all`") && !text.contains("VIOLATED: `in_order`"), "{form}: {text}");
    }
}

#[test]
fn a_word_of_the_host_names_at_most_255_jobs_or_condition_variables() {
    // The 256th would have the number 256, of which an entry keeps 0: it would run as no job at all.
    for (form, host, on, hand) in [("job", "pool work threads 1 queue 1;", "on work", "submit"), ("callback", "events keeper capacity 1;", "on keeper", "fire")] {
        for count in [255, 256] {
            let plain = if form == "job" { "()" } else { "" };
            let items: String = (1..=count).map(|k| format!("{form} j{k} {on} {{ store got = {k}; }}\n")).collect();
            let file = scratch(&format!("{form}_{count}.dg"), &format!("{host}\nshared got: u64 = 0;\n{items}proc p {{ {hand} j{count}{plain}; }}\ninvariant unseen: got == 0;\ninvariant right: got == 0 || got == {count};\n"));
            let (code, text) = run(&["check", file.to_str().unwrap()]);
            if count == 255 {
                assert_eq!(code, 1, "{form}: {text}");
                assert!(text.contains("INVARIANT VIOLATED: `unseen`") && !text.contains("VIOLATED: `right`"), "{form}: {text}");
            } else {
                assert_eq!(code, 4, "{form}: {text}");
                assert!(text.contains("more than 255") && text.contains("`j256` is one too many"), "{form}: {text}");
            }
        }
    }
    let variables: String = (1..=256).map(|k| format!("condvar c{k};\n")).collect();
    let file = scratch("condvars_256.dg", &format!("{variables}shared m: Mutex<bool> = false;\nproc w {{ lock g = m {{ wait c256 until *g; }} }}\n"));
    let (code, text) = run(&["check", file.to_str().unwrap()]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("`c256` is one too many"), "{text}");
}

#[test]
fn a_lost_wakeup_is_seen_beside_a_process_that_never_stops() {
    // The clock's stall finds a lost wakeup only where a run comes to rest, which a busy daemon and a
    // timer that is armed for ever both prevent.
    let busy = [("", "proc bg daemon { loop { store y = 1; } }"), ("clock;\n", "proc bg daemon { loop { sleep for 5; } }")];
    let programs = [
        (
            "gate",
            "free",
            "condvar free;\nshared st: Mutex<bool> level 10 = false;\nshared part: Mutex<u64> level 20 gated by free = 0;\nproc holder { HOLD }\nproc waiter { lock s = st { wait free until *s; } }\n",
            "lock p = part { *p = 1; } lock s = st { *s = true; }",
            "lock p = part { *p = 1; lock s = st { *s = true; } }",
        ),
        (
            "set",
            "c",
            "condvar c;\nshared part: [Mutex<u64>; 2] level 20 = [0; 2];\nproc holder { HOLD }\nproc waiter[i in 0..2] { lock g = part[i] { wait c until *g > i as u64; } }\n",
            "notify_all c; for k in 0..2usize { lock g = part[k] { *g = 2; } }",
            "for k in 0..2usize { lock g = part[k] { *g = 2; } } notify_all c;",
        ),
        ("stop", "w", "stop sd;\ncell w { var f: u64 = 0; transition fire() HOLD { f = 1; } wait ch() until f != 0 unless sd; }\nproc watcher { let ok: bool = w.wait_ch(); }\nproc x { w.fire(); }\n", "", "notifies all"),
    ];
    for (k, (clock, bg)) in busy.iter().enumerate() {
        for (name, cv, source, lost, told) in programs {
            let claim = format!("{cv}_lost_wakeup");
            for (hold, broken) in [(lost, true), (told, false)] {
                let source = format!("{clock}shared y: u64 = 0;\n{bg}\n{}", source.replace("HOLD", hold));
                let file = scratch(&format!("lost_beside_{name}_{k}_{broken}.dg"), &source);
                let (code, text) = run(&["check", file.to_str().unwrap()]);
                assert_eq!(text.contains(&format!("INVARIANT VIOLATED: `{claim}`")), broken, "{name} {k} {broken}: {text}");
                assert_eq!(code, i32::from(broken), "{name} {k} {broken}: {text}");
                if name == "gate" && !broken {
                    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
                    assert_eq!(code, 0, "{name} {k}: {text}");
                }
                if broken {
                    let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
                    assert_ne!(code, 0, "{name} {k}: {text}");
                    assert!(!text.contains(&format!("`{claim}`: proved")), "{name} {k}: {text}");
                }
            }
        }
    }
}

#[test]
fn a_job_a_task_or_a_callback_that_never_ends_is_a_deadlock() {
    // The threads that run them are daemons, and a daemon that waits for ever was no deadlock, also in
    // the middle of a job.
    let stuck = [
        ("job_joins_its_pool.dg", "pool work threads 1 queue 1;\nshared merged: bool = false;\njob merge on work { join work; store merged = true; }\nproc statement { submit merge(); }\n"),
        (
            "pool_starved.dg",
            "pool work threads 1 queue 1;\nshared m: Mutex<bool> level 5 = false;\ncondvar c;\njob merge on work { lock g = m { wait c until *g; } }\njob tell on work { lock g = m { *g = true; } notify_all c; }\nproc s { submit merge(); let ok: bool = submit tell(); }\n",
        ),
        ("task_joins.dg", "pool work threads 1 queue 1;\nshared done: u64 = 0;\njob wait_t on work { deactivate t; store done = 1; }\ntask t { join work; }\nproc s { schedule t; submit wait_t(); }\n"),
        ("callback_waits.dg", "events keeper capacity 2;\nshared m: Mutex<bool> level 5 = false;\ncallback watch on keeper { lock g = m until *g { } }\nproc s { fire watch; }\n"),
        ("job_calls_a_wait.dg", "pool work threads 1 queue 1;\nshared ready: u64 = 0;\nfn until_ready() { let r = load ready until |r| r == 1; }\njob part on work { until_ready(); }\nproc s { submit part(); }\n"),
    ];
    for (name, source) in stuck {
        let file = scratch(name, &format!("{source}shared zero: u64 = 0;\ninvariant kept: zero == 0;\n"));
        let (code, text) = run(&["check", file.to_str().unwrap()]);
        assert_eq!(code, 1, "{name}: {text}");
        assert!(text.contains("DEADLOCK"), "{name}: {text}");
        let (code, text) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
        assert_ne!(code, 0, "{name}: {text}");
        assert!(!text.contains("`deadlock`: proved") && !text.contains("no set of processes waits"), "{name}: {text}");
    }
    // A worker that waits for its next job, and jobs that end, are no deadlock.
    let ends = [
        ("pool_serves.dg", "pool work threads 2 queue 1;\nshared m: Mutex<bool> level 5 = false;\ncondvar c;\njob merge on work { lock g = m { wait c until *g; } }\nproc s { submit merge(); lock g = m { *g = true; } notify_all c; }\n"),
        ("callback_ends.dg", "events keeper capacity 2;\nshared m: Mutex<bool> level 5 = false;\ncallback watch on keeper { lock g = m until *g { } }\nproc s { fire watch; lock g = m { *g = true; } fire watch; }\n"),
        ("job_gets_units.dg", "pool work threads 2 queue 2;\nshared lanes: Semaphore level 4 = 1;\njob part on work { acquire lanes { } }\nproc s { submit part(); submit part(); }\n"),
    ];
    for (name, source) in ends {
        let file = scratch(name, source);
        let (code, text) = run(&["check", file.to_str().unwrap()]);
        assert_eq!(code, 0, "{name}: {text}");
    }
}

#[test]
fn a_lost_wakeup_that_a_loop_of_notifies_hides_is_undecided() {
    // `pinger` never tells of `n`, but its loop has no last notify, and `bg` keeps every run from its rest.
    let model = |setter: &str, pinger: &str, bg: &str, more: &str| {
        format!(
            "condvar c;\nshared y: u64 = 0;\nshared n: Mutex<u64> level 10 = 0;\nshared q: Mutex<u64> level 20 = 0;\n{bg}\n\
             proc setter {{ {setter} }}\n{pinger}\nproc waiter {{ lock g = n {{ wait c until *g > 0; }} }}\n{more}\n"
        )
    };
    let (lost, told) = ("notify_all c; lock g = n { *g = 1; }", "lock g = n { *g = 1; } notify_all c;");
    let endless = "proc pinger daemon { loop { lock g = q until *g > 0 { *g = 0; } notify_all c; } }";
    let worker = "pool pinger threads 1 queue 1;\njob tell on pinger { notify_all c; }";
    let (queued, early) = ("lock g = n { *g = 1; } submit tell();", "submit tell(); lock g = n { *g = 1; }");
    let ends = "proc pinger { for k in 0u64..2 { notify_all c; } }";
    let busy = "proc bg daemon { loop { store y = 1; } }";
    let accept = "accept c_lost_wakeup: \"the pinger tells again\";";
    let cases = [
        ("lost", model(lost, endless, busy, ""), 2, Some(2)),
        ("told", model(told, endless, busy, ""), 2, Some(2)),
        ("accepted", model(told, endless, busy, accept), 0, Some(0)),
        ("last", model(told, ends, busy, ""), 0, None),
        // A loop that waits at each turn may go on, too, as far as its text says.
        ("turns", model(told, endless, "", ""), 2, Some(2)),
        ("worker", model(queued, worker, busy, ""), 2, None),
        // Workers alone come to rest, and then the stall sees all.
        ("rest", model(queued, worker, "", ""), 0, None),
        ("rest_lost", model(early, worker, "", ""), 1, Some(1)),
    ];
    for (name, source, check, prove) in cases {
        let file = scratch(&format!("notifies_for_ever_{name}.dg"), &source);
        let path = file.to_str().unwrap();
        let (code, text) = run(&["check", path]);
        assert_eq!(code, check, "{name}: {text}");
        let settled = text.contains("ok        c_lost_wakeup");
        assert_eq!(settled, matches!(name, "last" | "rest"), "{name}: {text}");
        if check == 2 {
            let (who, goes) = match name {
                "turns" => ("pinger", "which may go on for ever"),
                "worker" => ("pinger_worker", "and `bg` may go on for ever"),
                _ => ("pinger", "and `bg` may go on for ever"),
            };
            assert!(text.contains(&format!("`{who}` notifies it in a loop without an end, {goes}")), "{name}: {text}");
        }
        // None: what is left to prove there is no matter of this test.
        let Some(prove) = prove else { continue };
        for more in [&["--fresh"][..], &[], &["--check"], &["--only", "c_lost_wakeup"]] {
            // A claim that a run breaks has no saved proof to check.
            let prove = if more == ["--check"] && prove == 1 { 2 } else { prove };
            let (code, text) = run(&[&["prove", path], more].concat());
            assert_eq!(code, prove, "{name} {more:?}: {text}");
            assert!(!text.contains("`c_lost_wakeup`: proved") && !text.contains("`c_lost_wakeup` is proved"), "{name} {more:?}: {text}");
        }
    }
}
