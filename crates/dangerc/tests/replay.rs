//! `danger replay FILE.dg --trace TRACE.jsonl [--spec S]`: a trace an adapter recorded, checked
//! natively against the program's functions and its spec's actions.
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::Output;

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/replay").join(name)
}

fn replay(trace: &str, extra: &[&str]) -> (i32, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("replay");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(format!("t{:x}.jsonl", trace.len() * 31 + trace.bytes().map(u64::from).sum::<u64>() as usize));
    std::fs::write(&file, trace).unwrap();
    let env = fixture("env.dg");
    let mut args = vec!["replay", env.to_str().unwrap(), "--trace", file.to_str().unwrap()];
    args.extend_from_slice(extra);
    let Output { status, stdout, stderr } = start::danger().args(&args).output().expect("danger runs");
    (status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr)))
}

#[test]
fn a_trace_that_the_model_agrees_with_replays_and_the_bug_is_found_where_it_differs() {
    let good = std::fs::read_to_string(fixture("good.jsonl")).unwrap();
    let (code, text) = replay(&good, &["--spec", "Store"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("REPLAYED: 5 steps, no divergence"), "{text}");
    // The env whose ack moves the version twice differs at the first ack, in the word that moved.
    let (code, text) = replay(&good, &["--spec", "Store", "--variant", "late_ack"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("DIVERGED: line 4: action ack: after.ver: trace 1, model 2"), "{text}");
}

#[test]
fn each_kind_of_divergence_is_named() {
    let cases = [
        (r#"{"call": "ex_put", "args": [[0, 0, 0], 1, 7], "result": [0, 7, 1]}"#, "result[2]: trace 1, model 0"),
        (r#"{"action": "ack"}"#, "its guard is false in the state before it"),
        (r#"{"call": "ex_put", "args": [[0, 0, 0], 5, 7]}"#, "the model panics: key outside the world"),
        (r#"{"action": "put", "args": [3]}"#, "`k` = 3 is outside its domain"),
        (r#"{"action": "put", "args": [1], "after": {"pending": 2}}"#, "after.pending: trace 2, model 1"),
    ];
    for (line, said) in cases {
        let (code, text) = replay(&format!("{line}\n"), &["--spec", "Store"]);
        assert_eq!(code, 1, "{line}: {text}");
        assert!(text.contains(said), "{line}: {text}");
    }
    let (code, text) = replay("{\"call\": \"ex_put\", \"args\": [[0, 0, 0], 1, 7], \"result\": [0, 7, 1]}\n", &["--json"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains(r#""command":"replay""#) && text.contains(r#""outcome":"diverged""#) && text.contains(r#""line":1"#), "{text}");
}

#[test]
fn a_trace_it_cannot_read_is_invalid_not_a_divergence() {
    for (line, said) in [
        (r#"{"call": "nope"}"#, "no function `nope`"),
        (r#"{"action": "ack"}"#, "needs --spec"),
        (r#"{"call": "ex_put", "args": [[0, 0], 1, 7]}"#, "an array of 2, where the model's has 3"),
        (r#"{"call": "ex_put""#, "INVALID: line 1"),
        (r#"{"action": "put", "args": [1], "before": {"nothing": 1}}"#, "has no variable `nothing`"),
    ] {
        let spec: &[&str] = if line.contains("nothing") { &["--spec", "Store"] } else { &[] };
        let (code, text) = replay(&format!("{line}\n"), spec);
        assert_eq!(code, 4, "{line}: {text}");
        assert!(text.contains(said), "{line}: {text}");
    }
}

#[test]
fn a_counterexample_of_check_names_its_arguments_and_replays_under_its_model() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("replay-check");
    std::fs::create_dir_all(&dir).unwrap();
    let trace = dir.join("picked.jsonl");
    let _ = std::fs::remove_file(&trace);
    let picked = fixture("picked.dg");
    let file = picked.to_str().unwrap();
    let out = start::danger().args(["check", file, "--spec", "Pick", "--model", "double"]).env("DANGER_TRACE_JSONL", &trace).output().expect("danger runs");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(text.contains("BROKEN") && text.contains("small"), "{text}");
    // Each step names the values the action took, not only the action.
    assert!(text.contains("1. put(s = "), "{text}");
    let lines = std::fs::read_to_string(&trace).unwrap();
    let first = lines.lines().next().unwrap_or_default();
    assert!(first.starts_with(r#"{"action": "put", "args": ["#) && first.contains(r#""before": {"x": 0"#), "{lines}");
    let replayed = |extra: &[&str]| {
        let mut args = vec!["replay", file, "--spec", "Pick", "--trace", trace.to_str().unwrap()];
        args.extend_from_slice(extra);
        let Output { status, stdout, stderr } = start::danger().args(&args).output().expect("danger runs");
        (status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr)))
    };
    let (code, text) = replayed(&["--model", "double"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("no divergence"), "{text}");
    // Under the file's own params the same steps move `x` half as far.
    let (code, text) = replayed(&[]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("DIVERGED: line 1: action put: after.x"), "{text}");
    let (code, text) = replayed(&["--model", "nope"]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("no `model nope"), "{text}");
}

fn replay_codec(trace: &str) -> (i32, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("replay-codec");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(format!("t{:x}.jsonl", trace.len() * 31 + trace.bytes().map(u64::from).sum::<u64>() as usize));
    std::fs::write(&file, trace).unwrap();
    let codec = fixture("codec.dg");
    let Output { status, stdout, stderr } = start::danger().args(["replay", codec.to_str().unwrap(), "--trace", file.to_str().unwrap()]).output().expect("danger runs");
    (status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr)))
}

#[test]
fn strings_records_enums_and_results_cross_a_trace_as_json() {
    let golden = std::fs::read_to_string(fixture("codec.jsonl")).unwrap();
    let (code, text) = replay_codec(&golden);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("REPLAYED: 6 steps, no divergence"), "{text}");
    let cases = [
        // A field of a struct in a Result, named by its path.
        (r#"{"call": "parse_part_name", "args": ["all_1_5_2"], "result": {"Ok": {"level": 3}}}"#, 1, "result.Ok.level: trace 3, model 2"),
        (r#"{"call": "parse_part_name", "args": ["all_1_5"], "result": {"Ok": {"level": 3}}}"#, 1, "result.Ok: the model has no such field"),
        (r#"{"call": "format_part_name", "args": [{"partition": "p", "min_block": 1, "max_block": 2, "level": 0}], "result": "p_1_2_1"}"#, 1, "trace \"p_1_2_1\", model \"p_1_2_0\""),
        (r#"{"call": "kinds", "args": [3], "result": ["Wide", "Compact", {"Packed": 9}]}"#, 1, "result[2].Packed: trace 9, model 2"),
        // What no value of the type is: the trace is wrong, not the model.
        (r#"{"call": "widest", "args": [[[1, "Huge"]]]}"#, 4, "is no `Kind`: a variant's name, or an object of one (Wide, Compact, Packed, Ranged)"),
        (r#"{"call": "format_part_name", "args": [7]}"#, 4, "is no `PartName`, an object of its fields"),
    ];
    // Every JSON escape is the character it stands for.
    let escapes = r#"{"call": "format_part_name", "args": [{"partition": "a\b\f\n\r\t\"\\\/\u000c\u00e9\ud83d\ude00", "min_block": 1, "max_block": 2, "level": 0}], "result": "a\u0008\u000c\n\r\t\"\\/\f\u00e9\ud83d\ude00_1_2_0"}"#;
    let (code, text) = replay_codec(&format!("{escapes}\n"));
    assert_eq!(code, 0, "{text}");
    let (code, text) = replay_codec("{\"call\": \"format_part_name\", \"args\": [{\"partition\": \"\\q\"}]}\n");
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("\\q is no JSON escape"), "{text}");
    for (line, want, said) in cases {
        let (code, text) = replay_codec(&format!("{line}\n"));
        assert_eq!(code, want, "{line}: {text}");
        assert!(text.contains(said), "{line}: {text}");
    }
}

fn history(dg: &str, file: &Path, extra: &[&str]) -> (i32, String) {
    let dg = fixture(dg);
    let mut args = vec!["replay", dg.to_str().unwrap(), "--spec", "Reg", "--history", file.to_str().unwrap()];
    args.extend_from_slice(extra);
    let Output { status, stdout, stderr } = start::danger().args(&args).output().expect("danger runs");
    (status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr)))
}

#[test]
fn a_concurrent_history_is_linearizable_when_some_order_within_its_times_gives_every_result() {
    let (code, text) = history("register.dg", &fixture("register_ok.jsonl"), &[]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("LINEARIZABLE: the 7 ops") && text.contains("with 1 of its pending ops taking effect"), "{text}");
    // A lost write: the read after the second write sees the first. The core is that write and the
    // read: from the first state, even without the first write, no order gives the read its 1.
    let (code, text) = history("register.dg", &fixture("register_lost.jsonl"), &["--json"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains(r#""outcome":"unlinearizable""#), "{text}");
    let core = text.split(r#""core":"#).nth(1).unwrap_or_default();
    for id in [r#""id": "w2""#, r#""id": "r2""#] {
        assert!(core.contains(id), "{id}: {text}");
    }
    assert!(!core.contains(r#""id": "w1""#) && !core.contains(r#""id": "r1""#) && !core.contains(r#""id": "r3""#), "{text}");
    // One document of ops with named arguments, outcomes, a parameter read from the result, and float times.
    let (code, text) = history("register.dg", &fixture("register_doc_ok.json"), &[]);
    assert_eq!(code, 0, "{text}");
    let (code, text) = history("register.dg", &fixture("register_doc_lost.json"), &[]);
    assert_eq!(code, 1, "{text}");
    // An op whose effect may come after it returns: the later write may land after the read.
    let (code, text) = history("register.dg", &fixture("register_doc_lost.json"), &["--unbounded", "set"]);
    assert_eq!(code, 0, "{text}");
    // A history it cannot read is invalid, and a search that runs out says so.
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("history");
    std::fs::create_dir_all(&dir).unwrap();
    let bad = dir.join("bad.jsonl");
    std::fs::write(&bad, "{\"effect\": \"reg_write\", \"args\": [1], \"invoke\": 5, \"complete\": 2}\n").unwrap();
    let (code, text) = history("register.dg", &bad, &[]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("it completes before it is invoked"), "{text}");
    let (code, text) = history("register.dg", &fixture("register_ok.jsonl"), &["--budget", "2"]);
    assert_eq!(code, 2, "{text}");
}

#[test]
fn ten_thousand_ops_with_eight_in_flight_are_searched_and_a_lost_write_among_them_is_found() {
    // A register's history: each op takes effect at a point inside its interval, about eight overlap.
    let mut seed: u64 = 7;
    let mut next = |n: u64| { seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); (seed >> 33) % n };
    let mut ops: Vec<(u64, usize, bool, u64, u64, u64)> = Vec::new();
    let mut t = 0;
    for i in 0..10_000 {
        t += 1 + next(3);
        let point = t + next(11);
        ops.push((point, i, next(2) == 0, next(4), t, point + next(11)));
    }
    ops.sort();
    let (mut v, mut lines) = (0u64, Vec::new());
    for &(_, i, write, x, invoke, complete) in &ops {
        if write { v = x; }
        let (name, args, result) = if write { ("reg_write", format!("[{x}]"), x) } else { ("reg_read", "[]".to_string(), v) };
        lines.push((invoke, format!(r#"{{"id": {i}, "effect": "{name}", "args": {args}, "result": {result}, "invoke": {invoke}, "complete": {complete}}}"#)));
    }
    lines.sort();
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("history");
    std::fs::create_dir_all(&dir).unwrap();
    let good = dir.join("10k.jsonl");
    std::fs::write(&good, lines.iter().map(|l| l.1.clone() + "\n").collect::<String>()).unwrap();
    let (code, text) = history("register.dg", &good, &[]);
    assert_eq!(code, 0, "{text}");
    // A write, then a read in quiet time that sees what was there before it.
    let end = t + 100;
    let mut planted = lines.clone();
    planted.push((end, format!(r#"{{"id": "lost", "effect": "reg_write", "args": [{}], "result": {}, "invoke": {end}, "complete": {}}}"#, (v + 1) % 4, (v + 1) % 4, end + 1)));
    planted.push((end + 2, format!(r#"{{"id": "stale", "effect": "reg_read", "args": [], "result": {v}, "invoke": {}, "complete": {}}}"#, end + 2, end + 3)));
    let bad = dir.join("10k-lost.jsonl");
    std::fs::write(&bad, planted.iter().map(|l| l.1.clone() + "\n").collect::<String>()).unwrap();
    let (code, text) = history("register.dg", &bad, &["--json"]);
    assert_eq!(code, 1, "{text}");
    let core = text.split(r#""core":"#).nth(1).unwrap_or_default();
    assert!(core.contains(r#""id": "lost""#) && core.contains(r#""id": "stale""#), "{text}");
    assert!(core.matches(r#""id""#).count() < 40, "{text}");
}

/// The shape of a soak's history: rounds of two dozen writes in flight at once on keys apart, hundreds
/// of writes that never return and that nothing reads, and in each round a write invoked first that
/// has to take effect after a clear invoked later, which returns sooner. Searched in the order the ops
/// were invoked, the first write goes first, and every order of the others under it is searched before
/// it moves; the op that has to take effect soonest goes first instead. The bound on the states is
/// what keeps it so: about one a step, not one per order.
#[test]
fn a_soak_history_with_many_writes_in_flight_and_many_that_never_return_decides_in_few_states() {
    let mut seed: u64 = 11;
    let mut next = |n: u64| { seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); (seed >> 33) % n };
    let (mut ops, mut t, mut id) = (Vec::new(), 0u64, 0u64);
    let mut op = |action: &str, args: String, invoke: u64, complete: Option<u64>, result: String| {
        id += 1;
        let (complete, outcome) = complete.map_or(("null".to_string(), "info"), |c| (c.to_string(), "ok"));
        ops.push(format!(r#"{{"id": {id}, "action": "{action}", "args": {{{args}}}, "invoke": {invoke}, "complete": {complete}, "outcome": "{outcome}", "result": {result}}}"#));
    };
    for round in 0..40u64 {
        let x = 100 + round;
        // Written first and returned last, it lands after the clear.
        op("put", format!(r#""k": 0, "x": {x}"#), t, Some(t + 400), "null".into());
        op("clear", r#""k": 0"#.into(), t + 1, Some(t + 50), "null".into());
        for k in 1..25u64 {
            op("put", format!(r#""k": {k}, "x": {}"#, x + k), t + 2 + k, Some(t + 100 + next(250)), "null".into());
        }
        for _ in 0..15 {
            op("put", format!(r#""k": {}, "x": {}"#, 25 + next(7), 1_000_000 + next(1000)), t + 2 + next(300), None, "null".into());
        }
        t += 500;
        for k in 0..25u64 {
            op("get", format!(r#""k": {k}"#), t + k, Some(t + k + 1), format!(r#"{{"out": {}}}"#, if k == 0 { x } else { x + k }));
        }
        t += 50;
    }
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("history");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("soak.json");
    std::fs::write(&file, format!("{{\"format\": \"a soak\", \"ops\": [\n{}\n]}}\n", ops.join(",\n"))).unwrap();
    let dg = fixture("keys.dg");
    let Output { status, stdout, .. } = start::danger().args(["replay", dg.to_str().unwrap(), "--spec", "Keys", "--history", file.to_str().unwrap()]).output().expect("danger runs");
    let text = String::from_utf8_lossy(&stdout);
    assert_eq!(status.code(), Some(0), "{text}");
    let states: usize = text.split(" states searched").next().and_then(|t| t.rsplit('(').next()).and_then(|n| n.parse().ok()).unwrap_or_else(|| panic!("{text}"));
    assert!(states < 20_000, "{states} states for {} ops: {text}", ops.len());
}

#[test]
fn a_function_that_takes_a_struct_or_a_vec_of_structs_is_called_from_a_trace() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("replay-args");
    std::fs::create_dir_all(&dir).unwrap();
    let run = |name: &str, trace: &str| -> (i32, String) {
        let file = dir.join(name);
        std::fs::write(&file, trace).unwrap();
        let Output { status, stdout, stderr } = start::danger().args(["replay", fixture("args.dg").to_str().unwrap(), "--trace", file.to_str().unwrap()]).output().expect("danger runs");
        (status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr)))
    };
    let good = concat!(
        "{\"call\":\"h\",\"args\":[{\"a\":\"x\",\"n\":1}],\"result\":1}\n",
        "{\"call\":\"total\",\"args\":[[{\"a\":\"x\",\"n\":1},{\"a\":\"y\",\"n\":41}]],\"result\":42}\n",
        "{\"call\":\"total\",\"args\":[[]],\"result\":0}\n",
        "{\"call\":\"names\",\"args\":[[{\"a\":\"x\",\"n\":1},{\"a\":\"y\",\"n\":2}]],\"result\":\"x,y\"}\n",
    );
    let (code, text) = run("good.jsonl", good);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("REPLAYED: 4 steps"), "{text}");
    let (code, text) = run("bad.jsonl", "{\"call\":\"total\",\"args\":[[{\"a\":\"x\",\"n\":1}]],\"result\":2}\n");
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("DIVERGED: line 1"), "{text}");
    // A field the struct does not have is no `E`: the trace is invalid, not a divergence.
    let (code, text) = run("invalid.jsonl", "{\"call\":\"h\",\"args\":[{\"a\":\"x\"}],\"result\":1}\n");
    assert_eq!(code, 4, "{text}");
}

#[test]
fn write_fills_missing_outputs_and_leaves_target_untouched_on_divergence() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("replay-write");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let env_dg = fixture("env.dg");
    let env_s = env_dg.to_str().unwrap();
    let input = dir.join("in.jsonl");
    let out = dir.join("out.jsonl");
    let raw = concat!(
        "{\"trace\": 1}\n",
        "{\"call\": \"ex_put\", \"args\": [[0, 0, 0], 1, 7]}\n",
        "{\"call\": \"ex_put\", \"args\": [[0, 7, 0], 0, 3], \"result\": [3, 7, 0]}\n",
        "{\"action\": \"put\", \"args\": [1]}\n",
        "{\"action\": \"ack\"}\n",
    );
    std::fs::write(&input, raw).unwrap();
    let run_cmd = |args: &[&str]| {
        let Output { status, stdout, stderr } = start::danger().args(args).output().expect("danger runs");
        (status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr)))
    };
    let (code, text) = run_cmd(&["replay", env_s, "--trace", input.to_str().unwrap(), "--spec", "Store", "--write", out.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("REPLAYED: 4 steps, no divergence"), "{text}");
    let written = std::fs::read_to_string(&out).unwrap();
    assert!(written.starts_with("{\"trace\": 1}\n"), "{written}");
    assert!(written.contains("\"result\": [0, 7, 0]"), "{written}");
    assert!(written.contains("\"after\": {"), "{written}");
    let (code, text) = run_cmd(&["replay", env_s, "--trace", out.to_str().unwrap(), "--spec", "Store"]);
    assert_eq!(code, 0, "{text}");
    let inplace = dir.join("inplace.jsonl");
    std::fs::write(&inplace, "{\"action\": \"put\", \"args\": [1]}\n{\"action\": \"ack\"}\n").unwrap();
    let (code, text) = run_cmd(&["replay", env_s, "--trace", inplace.to_str().unwrap(), "--spec", "Store", "--write"]);
    assert_eq!(code, 0, "{text}");
    let (code, text) = run_cmd(&["replay", env_s, "--trace", inplace.to_str().unwrap(), "--spec", "Store"]);
    assert_eq!(code, 0, "{text}");
    let (code, text) = run_cmd(&["replay", env_s, "--trace", inplace.to_str().unwrap(), "--spec", "Store", "--variant", "late_ack"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("after.ver: trace 1, model 2"), "{text}");
    let bad = dir.join("bad.jsonl");
    let untouched = dir.join("untouched.jsonl");
    std::fs::write(&bad, "{\"call\": \"ex_put\", \"args\": [[0, 0, 0], 1, 7], \"result\": [0, 7, 9]}\n").unwrap();
    let (code, text) = run_cmd(&["replay", env_s, "--trace", bad.to_str().unwrap(), "--write", untouched.to_str().unwrap()]);
    assert_eq!(code, 1, "{text}");
    assert!(!untouched.exists(), "diverging replay must not write output");
    let (code, text) = run_cmd(&["replay", env_s, "--spec", "Store", "--history", input.to_str().unwrap(), "--write", untouched.to_str().unwrap()]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("--write goes with --trace"), "{text}");
    let (code, text) = run_cmd(&["replay", env_s, "--trace", input.to_str().unwrap(), "--trace", inplace.to_str().unwrap(), "--write"]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("takes one --trace file"), "{text}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn spec_vars_and_action_params_of_structs_and_enums_replay_and_check_history() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("replay-typed-spec");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dg = dir.join("typed.dg");
    std::fs::write(&dg, r#"
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Mode { Idle, Active(u64) }

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Entry { key: u64, mode: Mode }

spec State {
    var entry: Entry = Entry { key: 0, mode: Mode::Idle };
    action set(e: Entry in [Entry { key: 1, mode: Mode::Active(2) }, Entry { key: 2, mode: Mode::Idle }]) {
        entry = e;
    }
    action switch(m in [Mode::Idle, Mode::Active(2)]) when entry.key > 0 {
        entry.mode = m;
    }
    invariant key_small: entry.key <= 2;
}
"#).unwrap();
    let run = |args: &[&str]| {
        let Output { status, stdout, stderr } = start::danger().args(args).output().expect("danger runs");
        (status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr)))
    };
    let ok = dir.join("ok.jsonl");
    std::fs::write(&ok, concat!(
        r#"{"action": "set", "args": [{"key": 1, "mode": {"Active": 2}}], "after": {"entry": {"key": 1, "mode": {"Active": 2}}}}"#, "\n",
        r#"{"action": "switch", "args": ["Idle"], "after": {"entry": {"key": 1, "mode": "Idle"}}}"#, "\n",
    )).unwrap();
    let (code, text) = run(&["replay", dg.to_str().unwrap(), "--spec", "State", "--trace", ok.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("REPLAYED: 2 steps, no divergence"), "{text}");

    let bad_dom = dir.join("bad_dom.jsonl");
    std::fs::write(&bad_dom, r#"{"action": "set", "args": [{"key": 9, "mode": "Idle"}]}"#).unwrap();
    let (code, text) = run(&["replay", dg.to_str().unwrap(), "--spec", "State", "--trace", bad_dom.to_str().unwrap()]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("outside its domain"), "{text}");

    let bad_after = dir.join("bad_after.jsonl");
    std::fs::write(&bad_after, r#"{"action": "set", "args": [{"key": 1, "mode": {"Active": 2}}], "after": {"entry": {"key": 1, "mode": "Idle"}}}"#).unwrap();
    let (code, text) = run(&["replay", dg.to_str().unwrap(), "--spec", "State", "--trace", bad_after.to_str().unwrap()]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("DIVERGED: line 1: action set: after.entry.mode"), "{text}");

    let hist = dir.join("hist.jsonl");
    std::fs::write(&hist, concat!(
        r#"{"id": 1, "action": "set", "args": [{"key": 1, "mode": {"Active": 2}}], "invoke": 1, "complete": 2, "after": {"entry": {"key": 1, "mode": {"Active": 2}}}}"#, "\n",
        r#"{"id": 2, "action": "switch", "args": ["Idle"], "invoke": 3, "complete": 4, "after": {"entry": {"key": 1, "mode": "Idle"}}}"#, "\n",
    )).unwrap();
    let (code, text) = run(&["replay", dg.to_str().unwrap(), "--spec", "State", "--history", hist.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("LINEARIZABLE"), "{text}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn dg_abstract_mapping_and_cli_override_translate_concrete_states() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("replay-abstract");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dg = dir.join("abs.dg");
    std::fs::write(&dg, r#"
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct ConcreteSnap { raw_count: u64, flag: bool }

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct ModelView { count: u64, armed: bool }

fn snap_to_model(s: &ConcreteSnap) -> ModelView {
    ModelView { count: s.raw_count / 2, armed: s.flag }
}

spec Counter {
    var count: u64 = 0;
    var armed: bool = false;
    action arm() { armed = true; }
    action tick() when armed && count < 5 { count += 1; }
    invariant bounded: count <= 5;
}

abstract Counter(raw: ConcreteSnap) {
    count: raw.raw_count / 2,
    armed: raw.flag,
}
"#).unwrap();
    let run = |args: &[&str]| {
        let Output { status, stdout, stderr } = start::danger().args(args).output().expect("danger runs");
        (status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr)))
    };
    let (code, text) = run(&["check", dg.to_str().unwrap(), "--spec", "Counter"]);
    assert_eq!(code, 0, "{text}");

    let raw_trace = dir.join("raw.jsonl");
    std::fs::write(&raw_trace, concat!(
        r#"{"action": "arm", "concrete_before": {"raw_count": 4, "flag": false}, "concrete_after": {"raw_count": 4, "flag": true}}"#, "\n",
        r#"{"action": "tick", "before": {"raw_count": 4, "flag": true}, "after": {"raw_count": 6, "flag": true}}"#, "\n",
        r#"{"action": "tick", "after": {"count": 4, "armed": true}}"#, "\n",
    )).unwrap();
    let (code, text) = run(&["replay", dg.to_str().unwrap(), "--spec", "Counter", "--trace", raw_trace.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("REPLAYED: 3 steps, no divergence"), "{text}");

    let bad_trace = dir.join("bad.jsonl");
    std::fs::write(&bad_trace, r#"{"action": "arm", "concrete_before": {"raw_count": 4, "flag": false}, "concrete_after": {"raw_count": 6, "flag": true}}"#).unwrap();
    let (code, text) = run(&["replay", dg.to_str().unwrap(), "--spec", "Counter", "--trace", bad_trace.to_str().unwrap()]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("after.count: trace 3, model 2"), "{text}");

    let bad_typo = dir.join("typo.jsonl");
    std::fs::write(&bad_typo, r#"{"action": "arm", "before": {"raw_typo": 1}}"#).unwrap();
    let (code, text) = run(&["replay", dg.to_str().unwrap(), "--spec", "Counter", "--trace", bad_typo.to_str().unwrap()]);
    assert_eq!(code, 4, "{text}");

    let cli_trace = dir.join("cli.jsonl");
    std::fs::write(&cli_trace, r#"{"action": "arm", "before": {"raw_count": 2, "flag": false}, "after": {"raw_count": 2, "flag": true}}"#).unwrap();
    let (code, text) = run(&["replay", dg.to_str().unwrap(), "--spec", "Counter", "--abstract", "snap_to_model", "--trace", cli_trace.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");

    let hist = dir.join("hist.jsonl");
    std::fs::write(&hist, concat!(
        r#"{"id": 1, "action": "arm", "invoke": 1, "complete": 2, "concrete_after": {"raw_count": 0, "flag": true}}"#, "\n",
        r#"{"id": 2, "action": "tick", "invoke": 3, "complete": 4, "concrete_after": {"raw_count": 2, "flag": true}}"#, "\n",
    )).unwrap();
    let (code, text) = run(&["replay", dg.to_str().unwrap(), "--spec", "Counter", "--history", hist.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("LINEARIZABLE"), "{text}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn invalid_abstract_declarations_are_rejected() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("replay-abstract-bad");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for (decl, reason) in [
        ("abstract Missing(s: Snap) { x: s.v }", "no spec of that name"),
        ("abstract S(s: Snap) { nope: s.v }", "has no variable `nope`"),
        ("abstract S(s: Snap) { x: s.v }\nabstract S(s: Snap) { x: s.v }", "two `abstract` mappings"),
    ] {
        let dg = dir.join("bad.dg");
        std::fs::write(&dg, format!(r#"
struct Snap {{ v: u64 }}
spec S {{
    var x: u64 = 0;
    action inc() {{ x += 1; }}
}}
{decl}
"#)).unwrap();
        let Output { status, stderr, stdout } = start::danger().args(["check", dg.to_str().unwrap(), "--spec", "S"]).output().expect("danger runs");
        let text = format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr));
        assert_ne!(status.code(), Some(0), "{decl}: {text}");
        assert!(text.contains(reason), "{decl}: {text}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
