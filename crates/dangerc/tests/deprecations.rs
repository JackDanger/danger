#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::Output;

fn run(args: &[&str]) -> (i32, String, String) {
    let Output { status, stdout, stderr } = start::danger().args(args).output().expect("danger runs");
    (
        status.code().unwrap_or(-1),
        String::from_utf8_lossy(&stdout).into_owned(),
        String::from_utf8_lossy(&stderr).into_owned(),
    )
}

fn temp_dir(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("deprecations-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn deprecated_syntax_still_works_and_warns_in_stderr_json_brief_and_sarif() {
    let dir = temp_dir("legacy");

    let replay_dg = dir.join("legacy_replay.dg");
    std::fs::write(
        &replay_dg,
        r#"
struct Snap { v: u64 }
struct ModelView { x: u64 }
fn snap_to(s: &Snap) -> ModelView { ModelView { x: s.v } }
spec Counter {
    var x: u64 = 0;
    action inc() when x < 3 { x += 1; }
    invariant bounded: x <= 3;
}
abstract Counter(raw: Snap) {
    x: raw.v,
}
"#,
    )
    .unwrap();
    let trace = dir.join("trace.jsonl");
    std::fs::write(
        &trace,
        r#"{"action":"inc","concrete_before":{"v":0},"concrete_after":{"v":1}}"#,
    )
    .unwrap();
    let (code, out, err) = run(&[
        "replay",
        replay_dg.to_str().unwrap(),
        "--spec",
        "Counter",
        "--abstract",
        "snap_to",
        "--trace",
        trace.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(code, 0, "stdout:\n{out}\nstderr:\n{err}");
    assert!(err.contains("deprecated") && err.contains("project"), "{err}");
    assert!(err.contains("--abstract") && err.contains("--project"), "{err}");
    assert!(out.contains("\"deprecations\":[") && out.contains("\"replacement\":\"project\"") && out.contains("\"replacement\":\"--project\""), "{out}");

    let normal_dg = dir.join("legacy_normal.dg");
    std::fs::write(
        &normal_dg,
        r#"
fn canon(a: &[u64; 2]) -> [u64; 2] { let mut b = *a; b.sort(); b }
spec S {
    normal canon;
    var w: [u64; 2] = [0, 0];
    action a0() when w[0] < 2 { w[0] += 1; }
    invariant ok: w[0] <= 2;
}
"#,
    )
    .unwrap();
    let (code, out, err) = run(&["check", normal_dg.to_str().unwrap(), "--spec", "S", "--json"]);
    assert_eq!(code, 0, "stdout:\n{out}\nstderr:\n{err}");
    assert!(err.contains("canonicalize"), "{err}");
    assert!(out.contains("\"old\":\"normal\"") && out.contains("\"replacement\":\"canonicalize\""), "{out}");

    let net_dg = dir.join("legacy_net.dg");
    std::fs::write(
        &net_dg,
        r#"
spec Net {
    var got: u64 = 0;
    var sent: bool = false;
    mailbox net(v: bool, peers 2, capacity 1) partial_sync 1 lossy_before_gst byzantine 1 forge in [false, true] {
        let _ = (to, from, v);
        if got < 1 { got += 1; }
    }
    fault late op(k: u64, capacity 1) budget 1 {
        let _ = k;
    }
    action send_one() when !sent && can_send_net() && !is_faulty_net(0) && can_defer_op() {
        sent = true;
        send_net(0, 1, true);
        defer_op(1);
    }
    invariant ok: net_pending.len() <= 1 && op_pending.len() <= 1 && op_faults <= 1 && max_age_net() <= 1 && faulty_count_net() <= 1 && (!has_pending_net() || net_pending.len() > 0) && (net_stable || !net_stable) && (net_dropped || !net_dropped) && (net_faulty == net_faulty);
}
"#,
    )
    .unwrap();
    let (code, out, err) = run(&["check", net_dg.to_str().unwrap(), "--spec", "Net", "--json"]);
    assert_eq!(code, 0, "stdout:\n{out}\nstderr:\n{err}");
    for expected in [
        "network",
        "net.send(..)",
        "net.can_send()",
        "net.has_pending()",
        "net.max_age()",
        "net.is_faulty(..)",
        "net.faulty_count()",
        "net.pending",
        "net.stable",
        "net.dropped",
        "net.faulty",
        "op.can_defer()",
        "op.defer(..)",
        "op.pending",
        "op.faults",
    ] {
        assert!(out.contains(expected), "missing deprecation replacement `{expected}` in:\n{out}\nstderr:\n{err}");
    }

    let lint_dg = dir.join("legacy_lint.dg");
    std::fs::write(
        &lint_dg,
        "shape NR: u64 = 3 prod 64;\n#[model_only] fn env_helper(x: u64) -> bool { x < 3 }\nshared s: u64 = 0;\nproc p { if env_helper(0) { store s = 1; } }\n",
    )
    .unwrap();
    let (code, out, err) = run(&["lint", lint_dg.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "stdout:\n{out}\nstderr:\n{err}");
    assert!(err.contains("#[model_only]") && err.contains("#[not_shape]"), "{err}");
    assert!(out.contains("\"old\":\"#[model_only]\"") && out.contains("\"replacement\":\"#[not_shape]\""), "{out}");

    let opaque_rs = dir.join("legacy_fresh.rs");
    std::fs::write(
        &opaque_rs,
        "#[fresh(h)]\n#[requires(slot < 2 && slots[slot] == 0)]\n#[ensures(|r| r[slot] == h)]\npub fn put(mut slots: [u64; 2], slot: usize, h: u64) -> [u64; 2] { slots[slot] = h; slots }\n",
    )
    .unwrap();
    let (code, out, err) = run(&["prove", opaque_rs.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "stdout:\n{out}\nstderr:\n{err}");
    assert!(err.contains("#[fresh(..)]") && err.contains("#[opaque(..)]"), "{err}");
    assert!(out.contains("\"replacement\":\"#[opaque(...)]\""), "{out}");
    let (code, brief, _) = run(&["prove", opaque_rs.to_str().unwrap(), "--brief"]);
    assert_eq!(code, 0, "{brief}");
    assert!(brief.contains("\"deprecations\":["), "{brief}");
    let (code, sarif, _) = run(&["prove", opaque_rs.to_str().unwrap(), "--sarif"]);
    assert_eq!(code, 0, "{sarif}");
    assert!(sarif.contains("danger/deprecated-syntax"), "{sarif}");

    let fence_dg = dir.join("legacy_fence.dg");
    std::fs::write(
        &fence_dg,
        "shared flag: u64 = 0;\nproc p { store@relaxed flag = 1; fence @cta; }\ninvariant ok: flag <= 1;\n",
    )
    .unwrap();
    let (code, out, err) = run(&["check", fence_dg.to_str().unwrap(), "--arch", "ptx", "--json"]);
    assert_eq!(code, 0, "stdout:\n{out}\nstderr:\n{err}");
    assert!(err.contains("fence @cta;") && err.contains("fence@seqcst.cta;"), "{err}");
    assert!(out.contains("\"replacement\":\"fence@seqcst.cta;\""), "{out}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn modern_syntax_and_transition_old_sugar_emit_no_deprecations() {
    let dir = temp_dir("modern");

    let replay_dg = dir.join("modern_replay.dg");
    std::fs::write(
        &replay_dg,
        r#"
struct Snap { v: u64 }
struct ModelView { x: u64 }
fn snap_to(s: &Snap) -> ModelView { ModelView { x: s.v } }
spec Counter {
    var x: u64 = 0;
    action inc() when x < 3 { x += 1; }
    invariant bounded: x <= 3;
}
project Counter(raw: Snap) {
    x: raw.v,
}
"#,
    )
    .unwrap();
    let trace = dir.join("trace.jsonl");
    std::fs::write(&trace, r#"{"action":"inc","concrete_before":{"v":0},"concrete_after":{"v":1}}"#).unwrap();
    let (code, out, err) = run(&["replay", replay_dg.to_str().unwrap(), "--spec", "Counter", "--project", "snap_to", "--trace", trace.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "stdout:\n{out}\nstderr:\n{err}");
    assert!(!err.contains("deprecated") && !out.contains("\"deprecations\""), "stdout:\n{out}\nstderr:\n{err}");

    let lint_dg = dir.join("modern_lint.dg");
    std::fs::write(
        &lint_dg,
        "shape NR: u64 = 3 prod 64;\n#[not_shape] fn env_helper(x: u64) -> bool { x < 3 }\nshared s: u64 = 0;\nproc p { if env_helper(0) { store s = 1; } }\n",
    )
    .unwrap();
    let (code, out, err) = run(&["lint", lint_dg.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "stdout:\n{out}\nstderr:\n{err}");
    assert!(!err.contains("deprecated") && !out.contains("\"deprecations\""), "stdout:\n{out}\nstderr:\n{err}");

    let opaque_rs = dir.join("modern_opaque.rs");
    std::fs::write(
        &opaque_rs,
        "#[opaque(h)]\n#[requires(slot < 2 && slots[slot] == 0)]\n#[ensures(|r| r[slot] == h)]\npub fn put(mut slots: [u64; 2], slot: usize, h: u64) -> [u64; 2] { slots[slot] = h; slots }\n",
    )
    .unwrap();
    let (code, out, err) = run(&["prove", opaque_rs.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "stdout:\n{out}\nstderr:\n{err}");
    assert!(!err.contains("deprecated") && !out.contains("\"deprecations\""), "stdout:\n{out}\nstderr:\n{err}");

    let trans_dg = dir.join("modern_trans.dg");
    std::fs::write(
        &trans_dg,
        r#"
shared count: u64 = 0;
proc p {
    let v: u64 = load count;
    if v < 3 {
        store count = v + 1;
    }
    fence@seqcst.cta;
}
transition grows: old(count) <= count;
invariant bounded: count <= 3;
"#,
    )
    .unwrap();
    let (code, out, err) = run(&["check", trans_dg.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "stdout:\n{out}\nstderr:\n{err}");
    assert!(!err.contains("deprecated") && !out.contains("\"deprecations\""), "stdout:\n{out}\nstderr:\n{err}");

    let (code, out, err) = run(&["prove", trans_dg.to_str().unwrap(), "--fresh", "--json"]);
    assert_eq!(code, 0, "stdout:\n{out}\nstderr:\n{err}");
    assert!(!err.contains("deprecated") && !out.contains("\"deprecations\""), "stdout:\n{out}\nstderr:\n{err}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn parser_guardrails_guide_common_agent_mistakes() {
    let dir = temp_dir("guardrails");
    let cases = [
        ("shared x: u64 = 0;\nproc p { store(relaxed) x = 1; }\n", "store@relaxed"),
        ("shared x: std::sync::atomic::AtomicU64 = 0;\nproc p {}\n", "write `u64` instead of `AtomicU64`"),
        ("shared x: u64 = 0;\nproc p {}\nproperty q[i in 0..2]: eventually x == i;\n", "property q for i in 0..N"),
        ("variant v;\nshared x: u64 = 0;\nproc p {}\ninvariant ok[v]: x == 0;\n", "invariant [VARIANT] ok"),
        ("shared x: u64 = 0;\nproc p {}\nexpect [] => panic;\n", "=> assertion;"),
    ];
    for (idx, (src, needle)) in cases.iter().enumerate() {
        let dg = dir.join(format!("bad_{idx}.dg"));
        std::fs::write(&dg, src).unwrap();
        let (code, out, err) = run(&["check", dg.to_str().unwrap()]);
        assert_ne!(code, 0, "{src}: expected error");
        let combined = format!("{out}{err}");
        assert!(combined.contains(needle), "{src}\nexpected `{needle}` in:\n{combined}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
