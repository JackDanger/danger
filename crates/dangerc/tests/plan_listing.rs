use std::{fs, path::PathBuf, process::Command};

const EXECUTOR: &str = include_str!("../../../docs/listing-example/executor.dg");
const INSTALL: &str = include_str!("../../../docs/listing-example/install.trace");
const GC: &str = include_str!("../../../docs/listing-example/gc.trace");
const FINAL: &str = include_str!("../../../docs/listing-example/final.trace");

struct Test(PathBuf);
impl Drop for Test {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
impl Test {
    fn new(name: &str) -> Self {
        let t = Self(std::env::temp_dir().join(format!("listing-{name}-{}", std::process::id())));
        fs::create_dir(&t.0).unwrap();
        t.write("executor.dg", EXECUTOR);
        t
    }
    fn write(&self, name: &str, text: &str) {
        fs::write(self.0.join(name), text).unwrap();
    }
    fn run(&self, args: &[&str], code: i32, expected: &str) -> String {
        let out = Command::new(env!("CARGO_BIN_EXE_danger"))
            .current_dir(&self.0)
            .args(["plan", "executor.dg"])
            .args(args)
            .output()
            .unwrap();
        let msg = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.status.code(), Some(code), "{msg}");
        assert!(msg.contains(expected), "expected {expected}: {msg}");
        msg
    }
    fn trace(&self, key: &str, trace: &str, code: i32, expected: &str) -> String {
        self.write("run", trace);
        self.run(&["--trace", key, "run"], code, expected)
    }
}

#[test]
fn asynchronous_refill_and_conformance() {
    let t = Test::new("install");
    let result = t.trace("install", INSTALL, 0, r#""statement":"s""#);
    assert!(result.contains(r#""parameters":{"n":3,"p":2,"w":2}"#));
    t.run(
        &["--trace", "install", "run", "--statement", "other"],
        4,
        "statement",
    );
    for (from, to, reason) in [
        ("begin install", "begin sync", "wrong value"),
        ("s done 1", "other done 1", "wrong statement"),
        ("q,p", "p,p", "duplicate"),
        ("b,a", "a,a", "duplicate"),
        ("s acquire 2\ns start 2 keeper.parts q -\n", "", "active"),
        ("s start 3 s3.list p a", "s done 2 a", "active"),
        ("3 s3.list p a", "4 s3.load p a", "not ready"),
        ("3 s3.list p a", "3 s3.load p a", "wrong resource"),
        ("3 s3.list p a", "3 s3.list q a", "identity"),
        ("3 s3.list p a", "3 s3.list p b", "identity"),
        ("s done 3 -", "s done 3 a", "reply kind"),
        (
            "s done 8 -",
            "s done 8 -\ns done 8 -",
            "unexpected completion",
        ),
        ("s done 6 -\n", "", "unexpected installed"),
        ("end s", "end s\nextra", "expected begin VALUE STATEMENT"),
        ("s done 1 b,a", "s done 1 b,a 2", "invalid event"),
    ] {
        t.trace("install", &INSTALL.replace(from, to), 4, reason);
    }
    t.trace("install", "", 4, "no statements");
    t.trace("install", &INSTALL.repeat(2), 4, "repeated");
    let empty = "begin install x\nx start 0 keeper.partitions - -\nx done 0 -\nend x\n";
    let out = t.trace(
        "install",
        &format!("{INSTALL}{empty}"),
        0,
        r#""parameters":{"n":0,"p":0,"w":2}"#,
    );
    assert_eq!(out.matches(r#""trace":true"#).count(), 2);
}

const HOLD: &str = "hold lane(8) until install capacity(16) blocked(1) pool(8);";

#[test]
fn partition_lifetime_and_admission() {
    let t = Test::new("lanes");
    t.trace("install", INSTALL, 0, r#""hold":{"resource":"lane","until":"install","limit":8,"capacity":16,"blocked":1,"pool":8}"#);
    for (from, to, reason) in [
        ("s done 1 b,a", "s release 1", "early release"),
        ("s done 4 -", "s release 1", "early release"),
        ("s release 1", "s release 2", "unexpected release"),
        ("s release 1\n", "", "incomplete"),
        ("s release 1", "s release 3", "unexpected release"),
        ("s release 1", "s release 01", "noncanonical"),
    ] {
        t.trace("install", &INSTALL.replace(from, to), 4, reason);
    }
    for (from, to, reason) in [
        ("s acquire 1\n", "", "missing acquire"),
        ("s acquire 1", "s acquire 2", "immediately"),
        ("s acquire 1", "s acquire 1\ns acquire 1", "immediately"),
        ("s acquire 2", "s acquire 2\ns done 1 b,a", "immediately"),
        ("s start 0", "s acquire 0\ns start 0", "unexpected acquire"),
        ("s start 3", "s acquire 3\ns start 3", "unexpected acquire"),
        ("s installed 2\n", "", "early release"),
        ("s installed 2", "s installed 1", "unexpected installed"),
        ("s installed 2", "s installed 2\ns installed 2", "unexpected installed"),
    ] {
        t.trace("install", &INSTALL.replace(from, to), 4, reason);
    }
    let legacy = INSTALL.replace("s acquire 1\n", "").replace("s acquire 2\n", "")
        .replace("s installed 2\n", "").replace("s installed 1\n", "")
        .replace("s release 2\ns release 1\n", "");
    t.write("executor.dg", &EXECUTOR.replace(HOLD, ""));
    assert!(!t.trace("install", &legacy, 0, "pass").contains("\"hold\""));
    for marker in ["acquire", "installed", "release"] {
        t.trace("install", &legacy.replace("end s", &format!("s {marker} 1\nend s")), 4, "unexpected");
    }

    let run = "begin install s\ns start 0 keeper.partitions - -\ns done 0 p,q\n\
               s acquire 1\ns start 1 keeper.parts p -\ns done 1 a\ns start 3 s3.list p a\n\
               s done 3 -\ns start 4 s3.load p a\ns done 4 -\ns installed 1\ns release 1\n\
               s acquire 2\ns start 2 keeper.parts q -\ns done 2 -\ns installed 2\ns release 2\nend s\n";
    t.write("executor.dg", &EXECUTOR.replace("lane(8)", "lane(1)"));
    t.trace("install", run, 0, "pass");
    t.trace("install", &run.replace("s installed 2\n", ""), 4, "early release");
    // Multi-statement trace: missing `installed` points to the exact file and 1-based line
    // of the premature `release` in the second statement.
    let second = run
        .replace("begin install s\n", "begin install s2\n")
        .replace("\ns ", "\ns2 ")
        .replace("\nend s\n", "\nend s2\n")
        .replace("s2 installed 2\n", "");
    let multi = format!("{run}{second}");
    let premature_line = multi
        .lines()
        .position(|l| l == "s2 release 2")
        .expect("s2 release 2 line")
        + 1;
    t.trace(
        "install",
        &multi,
        4,
        &format!("run:{premature_line}: statement s2: early release 2: missing installed 2"),
    );
    t.trace("install", &run.replace("s done 2 -", "s installed 2"), 4, "unexpected installed");
    for event in ["s done 1 a", "s done 4 -", "s installed 1"] {
        let bad = run.replace(event, &format!("{event}\ns acquire 2\ns start 2 keeper.parts q -"));
        t.trace("install", &bad, 4, "statement s: held:");
    }
    t.trace(
        "install",
        &run.replace("s release 2\n", ""),
        4,
        "incomplete",
    );
    t.write("executor.dg", EXECUTOR);
    t.trace("install", run, 4, "active:");
    let bypass = INSTALL
        .replace("q,p", "q,p,r")
        .replace("s start 3 s3.list p a", "s acquire 3\ns start 3 keeper.parts r -");
    t.trace("install", &bypass, 4, "child priority");
}

#[test]
fn exact_hold_bounds() {
    let t = Test::new("hold-proof");
    for (from, to, reason) in [
        ("lane(8)", "lane(0)", "lane limit"),
        ("capacity(16)", "capacity(7)", "capacity"),
        ("pool(8)", "pool(7)", "exceeds pool"),
        (
            "blocked(1)",
            "blocked(2305843009213693952)",
            "18446744073709551616 exceeds pool",
        ),
        ("items s3.list", "fold s3.list", "plain items"),
    ] {
        t.write("executor.dg", &EXECUTOR.replace(from, to));
        t.run(&["--all-n"], 4, reason);
    }
    t.write(
        "executor.dg",
        &EXECUTOR.replace("blocked(1) pool(8)", "blocked(0) pool(0)"),
    );
    t.run(&["--all-n"], 0, "pass");
}

#[test]
fn ragged_batches_and_actual_merge_outputs() {
    let t = Test::new("packing");
    t.trace("gc", GC, 0, r#""parameters":{"n":4,"p":2,"pages":3,"w":2}"#);
    t.trace("gc", &GC.replace("p a,b", "p a,c"), 4, "identity");
    t.trace(
        "gc",
        &GC.replace("5 s3.delete_batch p c", "1 keeper.dead p -"),
        4,
        "repeated",
    );
    let out = t.trace(
        "optimize",
        FINAL,
        0,
        r#""survivors":{"p":"result","q":"a"}"#,
    );
    assert!(out.contains(r#""groups":4,"levels":3,"n":6"#));
    for (from, to, reason) in [
        ("p a,b", "p a,e", "identity"),
        ("p x,y", "p x,x", "identity"),
        ("done 5 z", "done 5 a", "duplicate"),
        ("done 6 result", "done 6 -", "reply kind"),
        ("f start 6 merge p z,e\nf done 6 result\n", "", "incomplete"),
    ] {
        t.trace("optimize", &FINAL.replace(from, to), 4, reason);
    }
}

const RECLAIM: &str = include_str!("../../../docs/reclaim-example/executor.dg");

#[test]
fn full_fold_and_local_page_join() {
    let t = Test::new("reclaim");
    t.write("executor.dg", RECLAIM);
    let drop = include_str!("../../../docs/reclaim-example/drop.trace");
    let gc = include_str!("../../../docs/reclaim-example/gc.trace");
    let out = t.trace("drop", drop, 0, r#""mode":"fold","size":0"#);
    assert!(out.contains(r#""parameters":{"n":3,"p":2,"w":2}"#));
    t.trace("drop", &drop.replace("a,b,c", "a,b"), 4, "identity");
    t.trace(
        "drop",
        &drop.replace("3 keeper.commit p a,b,c", "1 keeper.parts p -"),
        4,
        "repeated",
    );
    let out = t.trace(
        "gc",
        gc,
        0,
        r#""mode":"item_pages","size":2,"item_stages":2"#,
    );
    assert!(out.contains(r#""parameters":{"n":3,"p":1,"pages":2,"w":2}"#));
    for (from, to, reason) in [
        ("g start 4 s3.list p b\n", "", "active"),
        ("7 s3.list p c", "6 keeper.remove p a,b", "not ready"),
        ("6 keeper.remove p a,b", "6 keeper.remove p a,c", "identity"),
    ] {
        t.trace("gc", &gc.replace(from, to), 4, reason);
    }
}

#[test]
fn reclaim_induction_checks_both_sides_of_join() {
    let t = Test::new("reclaim-proof");
    t.write("executor.dg", RECLAIM);
    t.run(&["--all-n"], 0, r#""all_n":true"#);
    for (from, to) in [
        ("commit] == p", "commit] == n"),
        ("delete] == n", "delete] == pages"),
        ("remove] == pages", "remove] == n"),
        ("depth <= 5", "depth <= 4"),
    ] {
        t.write("executor.dg", &RECLAIM.replace(from, to));
        t.run(&[], 4, "all_n");
    }
    t.write("executor.dg", &RECLAIM.replace("pages(2)", "pages(0)"));
    t.run(&[], 4, "invalid page size");
}

#[test]
fn universal_gate_refuses_sample_only_claims() {
    let t = Test::new("symbolic");
    for (from, to, expected_ce) in [
        ("== n;", "== 6;", "n=0"),
        ("2 + levels", "5", "levels=4"),
        ("== pages;", "== n;", "n=2, p=1, pages=1"),
        ("packed(2)", "packed(1)", "fan-in"),
    ] {
        t.write("executor.dg", &EXECUTOR.replace(from, to));
        let msg = t.run(
            &[],
            4,
            if to == "packed(1)" { "fan-in" } else { "all_n" },
        );
        assert!(msg.contains(expected_ce), "expected {expected_ce}: {msg}");
    }
    t.write(
        "executor.dg",
        include_str!("../../../docs/plan-example/executor.dg"),
    );
    let cost = include_str!("../../../docs/plan-example/cost.dg");
    t.write("cost.dg", cost);
    t.run(&["--all-n"], 0, r#""all_n":true"#);
    t.write("cost.dg", &cost.replace("== n;", "== min(n,3);"));
    t.run(&[], 0, "pass");
    t.run(&["--all-n"], 4, "n=4, w=1");
}

#[test]
fn universal_gate_handles_shared_resources_and_affine_bounds() {
    let t = Test::new("shared-affine");
    t.write(
        "executor.dg",
        "plan shared_listing(w: Width) {\n\
             listing s3.list, s3.list;\n\
             items s3.list, s3.load;\n\
             schedule work_conserving(w);\n\
         }\n\
         claim shared_listing_cost over shared_listing {\n\
             work[s3.list] == 1 + p + n;\n\
             work[s3.load] == n;\n\
             depth <= 4;\n\
             depth[s3.list] <= 3;\n\
             whenever ready > 0 { active == min(w, ready) }\n\
         }\n\
         plan affine_static(a: u64, b: u64, w: Width) {\n\
             let p1[a] = effect s3.io;\n\
             let p2[2 * b + 1] = effect s3.io;\n\
             let done[a] = effect s3.io after p1[i], p2[0];\n\
             let tail[1] = effect s3.meta after done[*];\n\
             schedule work_conserving(2 * w);\n\
         }\n\
         claim affine_static_cost over affine_static {\n\
             work[s3.io] == 2 * a + 2 * b + 1;\n\
             work[s3.meta] == 1;\n\
             depth <= 3;\n\
             depth[s3.io] <= 2;\n\
             whenever ready > 0 { active == min(2 * w, ready) }\n\
         }\n\
         executor Store {\n\
             let sl = shared_listing(2);\n\
             let af = affine_static(2, 1, 2);\n\
             gate sl checks shared_listing_cost;\n\
             gate af checks affine_static_cost;\n\
             expect [serial] sl => violates shared_listing_cost.active;\n\
             expect [serial] af => violates affine_static_cost.active;\n\
         }\n",
    );
    t.run(&["--all-n"], 0, r#""all_n":true"#);
    t.write(
        "executor.dg",
        &fs::read_to_string(t.0.join("executor.dg"))
            .unwrap()
            .replace("depth[s3.list] <= 3;", "depth[s3.list] <= 2;"),
    );
    t.run(&["--all-n"], 4, "depth[s3.list]");

    t.write(
        "executor.dg",
        "plan bad_sub(n: u64, m: u64, w: Width) {\n\
             let a[(n - m) + m] = effect s3.list;\n\
             schedule work_conserving(w);\n\
         }\n\
         claim bad_sub_cost over bad_sub {\n\
             work[s3.list] == n;\n\
             depth <= 1;\n\
             whenever ready > 0 { active == min(w, ready) }\n\
         }\n\
         executor Store {\n\
             let s = bad_sub(2, 1, 2);\n\
             gate s checks bad_sub_cost;\n\
             expect [serial] s => violates bad_sub_cost.active;\n\
         }\n",
    );
    t.run(&["--all-n"], 4, "underflow");

    t.write(
        "executor.dg",
        "plan dup(n: u64, w: Width) {\n\
             let x[2] = effect s3.meta;\n\
             let a[n] = effect s3.list;\n\
             let b[n] = effect s3.load after a[i], a[*];\n\
             schedule work_conserving(w);\n\
         }\n\
         claim dup_cost over dup {\n\
             work[s3.meta] == 2;\n\
             work[s3.list] == n;\n\
             work[s3.load] == n;\n\
             depth <= 2;\n\
             whenever ready > 0 { active == min(w, ready) }\n\
         }\n\
         executor Store {\n\
             let d = dup(0, 2);\n\
             gate d checks dup_cost;\n\
             expect [serial] d => violates dup_cost.active;\n\
         }\n",
    );
    let msg = t.run(&["--all-n"], 4, "duplicate dependency");
    assert!(msg.contains("n=1, w=1"), "{msg}");
}

#[test]
fn ragged_segment_joins_and_conformance() {
    let t = Test::new("segments");
    let spec = "\
plan seg_only(w: Width) {
    listing keeper.partitions, keeper.dead;
    segments s3.delete_seg, keeper.remove;
    schedule work_conserving(w);
}
claim seg_only_cost over seg_only {
    work[keeper.partitions] == 1;
    work[keeper.dead] == p;
    work[s3.delete_seg] == segments;
    work[keeper.remove] == segments;
    depth <= 4;
    depth[keeper.remove] <= 1;
    whenever ready > 0 { active == min(w, ready) }
}
plan item_seg(w: Width) {
    listing keeper.partitions, keeper.dead;
    items s3.list, s3.delete;
    segments keeper.remove;
    schedule work_conserving(w);
}
claim item_seg_cost over item_seg {
    work[keeper.partitions] == 1;
    work[keeper.dead] == p;
    work[s3.list] == n;
    work[s3.delete] == n;
    work[keeper.remove] == segments;
    depth <= 5;
    depth[keeper.remove] <= 1;
    whenever ready > 0 { active == min(w, ready) }
}
executor Store {
    let seg = seg_only(2);
    let iseg = item_seg(2);
    gate seg checks seg_only_cost;
    gate iseg checks item_seg_cost;
    expect [serial] seg => violates seg_only_cost.active;
    expect [serial] iseg => violates item_seg_cost.active;
}
";
    t.write("executor.dg", spec);
    let seg_trace = "\
begin seg s
s start 0 keeper.partitions - -
s done 0 q,r,p
s start 1 keeper.dead p -
s start 2 keeper.dead q -
s done 1 a-b:x,a:y,a-b:z
s start 3 keeper.dead r -
s done 3 -
s start 4 s3.delete_seg p a:y
s done 2 s1:x
s start 6 s3.delete_seg p a-b:x,a-b:z
s done 4 -
s start 5 keeper.remove p a:y
s done 5 -
s start 8 s3.delete_seg q s1:x
s done 6 -
s start 7 keeper.remove p a-b:x,a-b:z
s done 8 -
s start 9 keeper.remove q s1:x
s done 7 -
s done 9 -
end s
";
    let out = t.trace("seg", seg_trace, 0, r#""mode":"segments","size":0"#);
    assert!(out.contains(r#""parameters":{"n":4,"p":3,"segments":3,"w":2}"#), "{out}");

    let iseg_trace = "\
begin iseg g
g start 0 keeper.partitions - -
g done 0 p
g start 1 keeper.dead p -
g done 1 s2:c,s1:b,s1:a
g start 2 s3.list p s1:a
g start 4 s3.list p s1:b
g done 2 -
g start 3 s3.delete p s1:a
g done 4 -
g start 5 s3.delete p s1:b
g done 3 -
g start 7 s3.list p s2:c
g done 5 -
g start 6 keeper.remove p s1:a,s1:b
g done 6 -
g done 7 -
g start 8 s3.delete p s2:c
g done 8 -
g start 9 keeper.remove p s2:c
g done 9 -
end g
";
    let out = t.trace(
        "iseg",
        iseg_trace,
        0,
        r#""mode":"item_segments","size":0,"item_stages":2"#,
    );
    assert!(out.contains(r#""parameters":{"n":3,"p":1,"segments":2,"w":2}"#), "{out}");

    for (from, to, reason) in [
        ("s2:c", "s2c", "segment:item"),
        ("s2:c", ":c", "invalid segment"),
        ("s2:c", "s2:", "invalid segment"),
        ("s2:c", "s2:c:d", "invalid segment"),
        ("s2:c", "-:c", "invalid segment"),
        ("s2:c", "s2:-", "invalid segment"),
        ("s1:b", "s1:a", "duplicate"),
        ("s2:c", "s2:a", "duplicate"),
        ("6 keeper.remove p s1:a,s1:b", "6 keeper.remove p s1:a,s2:c", "wrong resource or identity"),
        ("7 s3.list p s2:c", "6 keeper.remove p s1:a,s1:b", "not ready"),
        ("g start 4 s3.list p s1:b\n", "", "active"),
    ] {
        t.trace("iseg", &iseg_trace.replace(from, to), 4, reason);
    }

    let held = spec.replace("schedule work_conserving", &format!("{HOLD}\n    schedule work_conserving"));
    t.write("executor.dg", &held);
    let joined = iseg_trace.replace("g start 1 ", "g acquire 1\ng start 1 ")
        .replace("end g", "g installed 1\ng release 1\nend g");
    t.trace("iseg", &joined, 0, r#""hold":{"resource":"lane""#);
    t.trace("iseg", &joined.replace("g done 9 -", "g release 1"), 4, "early release");
    let direct = "begin seg s\ns start 0 keeper.partitions - -\ns done 0 p\ns acquire 1\ns start 1 keeper.dead p -\ns done 1 a:x,a:y\ns start 2 s3.delete_seg p a:x,a:y\ns done 2 -\ns start 3 keeper.remove p a:x,a:y\ns done 3 -\ns installed 1\ns release 1\nend s\n";
    t.trace("seg", direct, 0, r#""mode":"segments""#);
    t.trace("seg", &direct.replace("s done 3 -", "s release 1"), 4, "early release");
}

#[test]
fn ragged_segment_induction_and_shared_resources() {
    let t = Test::new("segments-proof");
    let spec = "\
plan shared_seg(w: Width) {
    listing keeper.partitions, keeper.dead;
    items s3.io;
    segments s3.io, keeper.remove;
    schedule work_conserving(w);
}
claim shared_seg_cost over shared_seg {
    work[keeper.partitions] == 1;
    work[keeper.dead] == p;
    work[s3.io] == n + segments;
    work[keeper.remove] == segments;
    depth <= 5;
    depth[s3.io] <= 2;
    depth[keeper.remove] <= 1;
    whenever ready > 0 { active == min(w, ready) }
}
executor Store {
    let ss = shared_seg(2);
    gate ss checks shared_seg_cost;
    expect [serial] ss => violates shared_seg_cost.active;
}
";
    t.write("executor.dg", spec);
    t.run(&["--all-n"], 0, r#""all_n":true"#);
    for (from, to, expected) in [
        ("remove] == segments", "remove] == n", "n=2, p=1, segments=1"),
        ("remove] == segments", "remove] == p", "n=0, p=1, segments=0"),
        ("n + segments", "2 * segments", "n=2, p=1, segments=1"),
        ("depth <= 5", "depth <= 4", "depth"),
        ("depth[s3.io] <= 2", "depth[s3.io] <= 1", "depth[s3.io]"),
    ] {
        t.write("executor.dg", &spec.replace(from, to));
        let msg = t.run(&["--all-n"], 4, "all_n");
        assert!(msg.contains(expected), "expected {expected}: {msg}");
    }
}

#[test]
#[cfg(target_os = "linux")]
fn cpp_runtime_segments_to_checker() {
    let t = Test::new("abi-segments");
    t.write(
        "executor.dg",
        "\
plan item_seg(w: Width) {
    listing keeper.partitions, keeper.dead;
    items s3.list, s3.delete;
    segments keeper.remove;
    schedule work_conserving(w);
}
claim item_seg_cost over item_seg {
    work[keeper.partitions] == 1;
    work[keeper.dead] == p;
    work[s3.list] == n;
    work[s3.delete] == n;
    work[keeper.remove] == segments;
    depth <= 5;
    depth[keeper.remove] <= 1;
    whenever ready > 0 { active == min(w, ready) }
}
executor Store {
    let seg = item_seg(2);
    gate seg checks item_seg_cost;
    expect [serial] seg => violates item_seg_cost.active;
}
",
    );
    t.write(
        "runtime.rs",
        &t.run(&["--emit-runtime"], 0, "danger_plan_next"),
    );
    t.write(
        "danger_plan.h",
        include_str!("../../../docs/listing-example/danger_plan.h"),
    );
    t.write(
        "driver.cpp",
        r#"
#include "danger_plan.h"
#include <iostream>
#include <deque>
#include <string>
#include <cassert>
int main() {
    auto *h=danger_plan_open("seg");
    assert(h);
    std::deque<size_t> outstanding;
    std::cout << "begin seg test\n";
    for (;;) {
        std::string s=danger_plan_next(h);
        if (s=="end") break;
        if (s!="wait") {
            std::cout << "test start " << s << '\n';
            outstanding.push_back(std::stoul(s));
            continue;
        }
        auto id=outstanding.front(); outstanding.pop_front();
        auto reply=id==0 ? "q,p" : id==1 ? "s2:c,s1:b,s1:a" : id==2 ? "x:d" : "-";
        std::cout << "test done " << id << ' ' << reply << '\n';
        assert(!danger_plan_done(h,id,reply));
    }
    std::cout << "end test\n";
    danger_plan_close(h);
}
"#,
    );
    for (bin, args) in [
        (
            "rustc",
            vec!["--edition=2021", "--crate-type=cdylib", "runtime.rs"],
        ),
        (
            "c++",
            vec![
                "-std=c++17",
                "driver.cpp",
                "-L.",
                "-lruntime",
                "-Wl,-rpath,$ORIGIN",
                "-o",
                "driver",
            ],
        ),
    ] {
        assert!(Command::new(bin)
            .args(args)
            .current_dir(&t.0)
            .status()
            .unwrap()
            .success());
    }
    let out = Command::new(t.0.join("driver")).output().unwrap();
    assert!(out.status.success());
    let msg = t.trace(
        "seg",
        &String::from_utf8(out.stdout).unwrap(),
        0,
        r#""parameters":{"n":4,"p":2,"segments":3,"w":2}"#,
    );
    assert!(msg.contains(r#""mode":"item_segments","size":0,"item_stages":2"#), "{msg}");
}

#[test]
#[cfg(target_os = "linux")]
fn cpp_runtime_to_checker() {
    let t = Test::new("abi");
    let with_policy = |p| EXECUTOR.replace("executor Store {", &format!("executor Store {{ {p}"));
    t.write("executor.dg", &with_policy("policy test(a) = b;"));
    t.run(&["--emit-runtime"], 4, "unknown policy argument");
    t.write(
        "executor.dg",
        &with_policy(r#"policy test(a,b,c) = !a or b and c; policy tag = "x" or "a b";"#),
    );
    t.write(
        "runtime.rs",
        &t.run(&["--emit-runtime"], 0, "danger_plan_next"),
    );
    t.write(
        "danger_plan.h",
        include_str!("../../../docs/listing-example/danger_plan.h"),
    );
    t.write(
        "driver.cpp",
        r#"
#include "danger_plan.h"
#include <iostream>
#include <deque>
#include <string>
#include <cassert>
#include <mutex>
#include <thread>
void sink(void *ctx, const char *line) {
    assert(line && std::string(line).find_first_of("\r\n")==std::string::npos);
    auto &trace=*static_cast<std::string *>(ctx);
    trace+=line;
    trace+='\n';
}

DangerPlan *open_plan(std::string &trace) {
    auto *h=danger_plan_open("install");
    assert(h && !danger_plan_trace(h,"test",sink,&trace));
    assert(danger_plan_status(h)==0);
    return h;
}

DangerPlan *held(std::string &trace) {
    auto *h=open_plan(trace);
    assert(std::stoul(danger_plan_next(h))==0);
    assert(std::string(danger_plan_next(h))=="wait");
    assert(!danger_plan_done(h,0,"q,p"));
    assert(std::stoul(danger_plan_next(h))==1);
    assert(std::stoul(danger_plan_next(h))==2);
    assert(std::string(danger_plan_next(h))=="wait");
    assert(danger_plan_status(h)==0);
    return h;
}

void check_abort(const std::string &trace) {
    auto pos=trace.find("abort test\n");
    assert(pos!=std::string::npos && trace.substr(pos)=="abort test\n");
    assert(trace.find("end test")==std::string::npos);
}

void cancellation(bool issued) {
    std::string trace;
    auto *h=held(trace);
    if (issued) {
        assert(!danger_plan_done(h,1,"-"));
        assert(std::string(danger_plan_next(h))=="install 1");
    }
    std::string expected=issued ? "request:2 install:1 held:1 held:2"
                                : "request:1 request:2 held:1 held:2";
    assert(danger_plan_cancel(h)==expected);
    assert(danger_plan_status(h)==2);
    check_abort(trace);
    assert(danger_plan_cancel(h)==expected);
    assert(!danger_plan_next(h));
    assert(danger_plan_done(h,2,"-"));
    assert(danger_plan_release(h,1));
    assert(danger_plan_status(h)==2);
    danger_plan_close(h);
    check_abort(trace);
}

void failure(size_t id, const char *reply, bool release=false) {
    std::string trace;
    auto *h=held(trace);
    assert(release ? danger_plan_release(h,id) : danger_plan_done(h,id,reply));
    assert(danger_plan_status(h)==-1);
    auto *message=danger_plan_last_error(h);
    assert(message && *message);
    std::string error=message;
    check_abort(trace);
    assert(!danger_plan_next(h));
    std::string snapshot=danger_plan_cancel(h);
    assert(snapshot.find("request:2 held:1 held:2")!=std::string::npos);
    assert(danger_plan_cancel(h)==snapshot);
    assert(danger_plan_status(h)==-1 && danger_plan_last_error(h)==error);
    danger_plan_close(h);
    check_abort(trace);
}

struct Pool {
    DangerPlan *h;
    int mode;
    int listings=0, installs=0, effects=0;
    bool assisting=false;
    std::mutex mutex;
    std::unique_lock<std::mutex> lock{mutex};
};

int submit(void *ctx, const char *event, int held) {
    auto &p=*static_cast<Pool *>(ctx);
    std::string s=event;
    if (s.rfind("install ",0)==0) {
        assert(!held && p.assisting);
        auto id=std::stoul(s.substr(8));
        assert(id==++p.installs);
        assert(!danger_plan_release(p.h,id));
    } else {
        auto id=std::stoul(s);
        if (!id) {
            assert(!held);
            assert(!danger_plan_done(p.h,0,"q,p"));
            assert(danger_plan_dispatch(p.h,0,submit,ctx)==(p.mode ? -1 : 0));
        } else if (id<=2) {
            assert(held==1 && !p.assisting && id==++p.listings);
            assert(!danger_plan_run_inline(p.h,id)); // Even after the first release.
            if (p.mode==1) return 7;
            if (p.mode==2) { danger_plan_cancel(p.h); return 0; }
            if (p.mode==3) {
                p.lock.unlock();
                std::thread([&p] {
                    std::lock_guard guard(*p.lock.mutex());
                    assert(std::string(danger_plan_cancel(p.h))=="request:1 request:2 held:1 held:2");
                }).join();
                p.lock.lock();
                assert(s==event && danger_plan_status(p.h)==2);
                return 0;
            }
            // The other listing must already be active, but stay buffered
            // while this worker runs its effects and install inline.
            assert(!danger_plan_done(p.h,id,id==1 ? "a" : "-"));
            p.assisting=true;
            assert(!danger_plan_dispatch(p.h,1,submit,ctx));
            p.assisting=false;
            assert(p.installs==p.listings);
        } else {
            assert(!held && p.assisting);
            ++p.effects;
            assert(!danger_plan_done(p.h,id,"-"));
        }
    }
    assert(s==event);
    return 0;
}

void dispatch_tests() {
    std::string single_trace;
    auto *single=open_plan(single_trace);
    auto inline_submit=[](void *ctx, const char *event, int held) {
        auto *h=static_cast<DangerPlan *>(ctx);
        std::string s=event;
        if (s.rfind("install ",0)==0) {
            assert(!held && !danger_plan_run_inline(h,1));
            return danger_plan_release(h,std::stoul(s.substr(8)));
        }
        auto id=std::stoul(s);
        assert(held==(id==1));
        assert(danger_plan_run_inline(h,id)==held);
        return danger_plan_done(h,id,!id ? "p" : held ? "a" : "-");
    };
    assert(!danger_plan_dispatch(single,0,inline_submit,single));
    assert(danger_plan_status(single)==1);
    danger_plan_close(single);

    for (int mode : {0,1,2,3}) {
        std::string trace;
        Pool p{open_plan(trace),mode};
        auto callback=submit;
        assert(danger_plan_dispatch(p.h,0,callback,&p)==(mode ? -1 : 0));
        if (mode) {
            assert(danger_plan_status(p.h)==(mode==1 ? -1 : 2));
            assert(danger_plan_dispatch(p.h,0,callback,&p)==-1);
            assert(p.listings==1);
            assert(std::string(danger_plan_cancel(p.h))=="request:1 request:2 held:1 held:2");
            assert(std::string(danger_plan_cancel_queued(p.h))=="request:1 queued:request:2 held:1 held:2");
            check_abort(trace);
        } else {
            assert(p.effects>0 && p.installs==2 && danger_plan_status(p.h)==1);
            assert(!danger_plan_dispatch(p.h,0,callback,&p));
        }
        danger_plan_close(p.h);
    }
    // Fallible trace sink: a failing write stops dispatch without reentering
    // or calling the broken sink again, while cancel still returns outstanding work.
    {
        struct FailSink { int fail_after; int calls = 0; };
        auto fsink = [](void *ctx, const char *) -> int {
            auto &f = *static_cast<FailSink *>(ctx);
            return (++f.calls > f.fail_after) ? 1 : 0;
        };
        auto *h = danger_plan_open("install");
        FailSink f{3}; // allow begin + root start + root done, fail on partition 1 acquire
        assert(h && !danger_plan_trace_fallible(h, "f1", fsink, &f));
        auto fsub = [](void *ctx, const char *event, int) -> int {
            auto *h = static_cast<DangerPlan *>(ctx);
            auto id = std::stoul(event);
            if (id == 0) return danger_plan_done(h, 0, "q,p");
            return 0;
        };
        assert(danger_plan_dispatch(h, 0, fsub, h) == -1);
        assert(danger_plan_status(h) == -1);
        assert(std::string(danger_plan_last_error(h)) == "trace sink failed");
        int calls_after_fail = f.calls;
        assert(std::string(danger_plan_cancel(h)) == "request:1 held:1");
        assert(f.calls == calls_after_fail);
        danger_plan_close(h);
        assert(f.calls == calls_after_fail);
    }
}

extern "C" bool danger_policy_test(bool, bool, bool);
extern "C" bool danger_policy_tag(const char *, std::size_t);
int main() {
    assert(danger_policy_test(false,false,false));
    assert(!danger_policy_test(true,true,false));
    assert(danger_policy_test(true,true,true));
    assert(danger_policy_tag("a b",3) && danger_policy_tag("x",1));
    assert(!danger_policy_tag("x\0",2) && !danger_policy_tag(nullptr,0));
    dispatch_tests();
    assert(!danger_plan_open("absent"));
    cancellation(false);
    cancellation(true);
    failure(1,nullptr);
    failure(1,"\xff");
    failure(99,"-");
    failure(1,"a,a");
    failure(1,nullptr,true);
    std::string unfinished;
    danger_plan_close(held(unfinished));
    check_abort(unfinished);

    std::string trace;
    auto *h=open_plan(trace);
    std::deque<size_t> outstanding;
    for (;;) {
        std::string s=danger_plan_next(h);
        if (s=="end") break;
        if (s.rfind("install ",0)==0) {
            assert(!danger_plan_release(h,std::stoul(s.substr(8))));
            continue;
        }
        if (s!="wait") {
            outstanding.push_back(std::stoul(s));
            continue;
        }
        assert(!outstanding.empty());
        auto id=outstanding.front(); outstanding.pop_front();
        auto reply=id==0 ? "q,p" : id==1 ? "a,b,c" : id==2 ? "d" : "-";
        assert(!danger_plan_done(h,id,reply));
    }
    assert(danger_plan_status(h)==1);
    danger_plan_close(h);
    std::cout << trace;
}
"#,
    );
    for (bin, args) in [
        (
            "rustc",
            vec!["--edition=2021", "--crate-type=cdylib", "-Cpanic=abort", "runtime.rs"],
        ),
        (
            "c++",
            vec![
                "-std=c++17",
                "-pthread",
                "driver.cpp",
                "-L.",
                "-lruntime",
                "-Wl,-rpath,$ORIGIN",
                "-o",
                "driver",
            ],
        ),
    ] {
        assert!(Command::new(bin)
            .args(args)
            .current_dir(&t.0)
            .status()
            .unwrap()
            .success());
    }
    let out = Command::new(t.0.join("driver")).output().unwrap();
    assert!(out.status.success());
    t.trace(
        "install",
        &String::from_utf8(out.stdout).unwrap(),
        0,
        r#""parameters":{"n":4,"p":2,"w":2}"#,
    );
}

/// The cost claims' monitor of `--emit-runtime`: counts of each claimed resource, a claim that a run
/// breaks named by danger_plan_over, and a panic that names it in a build with debug assertions.
#[test]
#[cfg(target_os = "linux")]
fn the_runtime_counts_what_each_cost_claim_bounds_and_names_one_a_run_breaks() {
    let t = Test::new("monitor");
    // Drains `gc` to its end: two partitions of three dead items each, in pages of two.
    let driver = r#"
#[cfg(test)]
mod monitor {
    use super::*;
    fn run() -> (Vec<u64>, Option<String>) {
        unsafe {
            let h = danger_plan_open(c"gc".as_ptr());
            assert!(!h.is_null());
            let mut issued: Vec<(usize, String)> = Vec::new();
            loop {
                let next = CStr::from_ptr(danger_plan_next(h)).to_str().unwrap().to_owned();
                if next == "end" { break; }
                if next == "wait" {
                    let (id, resource) = issued.remove(0);
                    let reply = match resource.as_str() { "keeper.partitions" => "q,p", "keeper.dead" => "a,b,c", _ => "-" };
                    let reply = std::ffi::CString::new(reply).unwrap();
                    assert_eq!(danger_plan_done(h, id, reply.as_ptr()), 0, "{}", CStr::from_ptr(danger_plan_last_error(h)).to_str().unwrap());
                    continue;
                }
                let mut words = next.split(' ');
                let id: usize = words.next().unwrap().parse().unwrap();
                issued.push((id, words.next().unwrap().to_owned()));
            }
            let counts = ["keeper.partitions", "keeper.dead", "s3.delete_batch", "keeper.remove"]
                .map(|r| danger_plan_count(h, std::ffi::CString::new(r).unwrap().as_ptr()))
                .to_vec();
            let over = danger_plan_over(h);
            let over = (!over.is_null()).then(|| CStr::from_ptr(over).to_str().unwrap().to_owned());
            danger_plan_close(h);
            (counts, over)
        }
    }
    #[test]
    fn counts() {
        let (counts, over) = run();
        println!("counts {counts:?} over {over:?}");
    }
}
"#;
    let build = |name: &str, opt: &[&str]| {
        let mut args = vec!["--edition=2021", "--test", "-o", name, "all.rs"];
        args.extend_from_slice(opt);
        assert!(Command::new("rustc").args(&args).current_dir(&t.0).status().unwrap().success());
        let out = Command::new(t.0.join(name)).args(["--nocapture"]).output().unwrap();
        (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    t.write("all.rs", &format!("{}\n{driver}", t.run(&["--emit-runtime"], 0, "danger_plan_count")));
    let (ok, said) = build("kept", &["-O"]);
    assert!(ok && said.contains("counts [1, 2, 4, 4] over None"), "{said}");
    // A runtime whose bound is one page fewer than the plan does (a claim the check refuses to emit).
    let runtime = t.run(&["--emit-runtime"], 0, "danger_plan_count");
    let bound = r#"("gc", "s3.delete_batch") => Some(("gc_cost", env.get("pages").copied())),"#;
    assert!(runtime.contains(bound), "{runtime}");
    let fewer = r#"("gc", "s3.delete_batch") => Some(("gc_cost", __dg_bin("-", env.get("pages").copied(), Some(1u64)))),"#;
    t.write("all.rs", &format!("{}\n{driver}", runtime.replace(bound, fewer)));
    let (ok, said) = build("broken", &["-O"]);
    assert!(ok && said.contains(r#"over Some("gc_cost.work[s3.delete_batch]: "#), "{said}");
    let (ok, said) = build("debug", &["-Cdebug-assertions=on"]);
    assert!(!ok && said.contains("danger plan: a cost claim is broken: gc_cost.work[s3.delete_batch]: "), "{said}");
}

/// `ensures` in the runtime: a statement of `gc` that returns with no run of user `insert` begun and
/// ended inside it is named by danger_plan_broken and counted, and a build with debug assertions
/// panics there, naming it; one with such a run inside it, or that an `unless` excuses, owes nothing.
#[test]
#[cfg(target_os = "linux")]
fn the_runtime_judges_each_ensures_at_the_return() {
    let t = Test::new("ensures");
    let small = "hold lane(2) until install capacity(3) blocked(1) pool(3);";
    let shared = "    share lane capacity(3) pool(3);\n    user insert lane(1) blocked(0);\n    ensures swept on return of gc { runs insert } unless { p == 7 };\n    gate install checks install_cost;";
    let executor = EXECUTOR.replace(HOLD, small).replace("    gate install checks install_cost;", shared);
    t.write("executor.dg", &executor);
    let driver = r#"
#[cfg(test)]
mod judged {
    use super::*;
    /// Drains `gc`; with `inside`, a run of `insert` begins after it and ends before it returns.
    fn run(inside: bool) -> (Option<String>, u64) {
        unsafe {
            let h = danger_plan_open(c"gc".as_ptr());
            assert!(!h.is_null());
            if inside {
                let began = danger_plan_user_begin(c"insert".as_ptr());
                assert_eq!(danger_plan_user_end(c"insert".as_ptr(), began), 0);
            }
            let mut issued: Vec<(usize, String)> = Vec::new();
            loop {
                let next = CStr::from_ptr(danger_plan_next(h)).to_str().unwrap().to_owned();
                if next == "end" { break; }
                if next == "wait" {
                    let (id, resource) = issued.remove(0);
                    let reply = match resource.as_str() { "keeper.partitions" => "q,p", "keeper.dead" => "a,b,c", _ => "-" };
                    let reply = std::ffi::CString::new(reply).unwrap();
                    assert_eq!(danger_plan_done(h, id, reply.as_ptr()), 0);
                    continue;
                }
                let mut words = next.split(' ');
                let id: usize = words.next().unwrap().parse().unwrap();
                issued.push((id, words.next().unwrap().to_owned()));
            }
            let broken = danger_plan_broken(h);
            let broken = (!broken.is_null()).then(|| CStr::from_ptr(broken).to_str().unwrap().to_owned());
            danger_plan_close(h);
            (broken, danger_plan_broken_count())
        }
    }
    #[test]
    fn kept() {
        let (broken, count) = run(true);
        println!("kept {broken:?} {count}");
    }
    #[test]
    fn broken() {
        let (broken, count) = run(false);
        println!("broken {broken:?} {count}");
    }
}
"#;
    let runtime = t.run(&["--emit-runtime"], 0, "danger_plan_broken");
    let build = |name: &str, runtime: &str, opt: &[&str]| {
        t.write("all.rs", &format!("{runtime}\n{driver}"));
        let mut args = vec!["--edition=2021", "--test", "-o", name, "all.rs"];
        args.extend_from_slice(opt);
        assert!(Command::new("rustc").args(&args).current_dir(&t.0).status().unwrap().success());
    };
    let said = |name: &str, test: &str| {
        let out = Command::new(t.0.join(name)).args(["--nocapture", "--exact", &format!("judged::{test}")]).output().unwrap();
        (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    build("release", &runtime, &["-O"]);
    let (ok, out) = said("release", "kept");
    assert!(ok && out.contains("kept None 0"), "{out}");
    let (ok, out) = said("release", "broken");
    assert!(ok && out.contains("broken Some(\"ensures swept: a statement of gc returned, and no statement of insert began and ended inside it\") 1"), "{out}");
    build("debug", &runtime, &["-Cdebug-assertions=on"]);
    let (ok, out) = said("debug", "broken");
    assert!(!ok && out.contains("danger plan: ensures swept: a statement of gc returned"), "{out}");
    // An `unless` that holds at the return excuses it: `gc` listed two partitions.
    build("excused", &runtime.replace("p == 7", "p == 2").replace(r#"env.get("p").copied()? == 7u64"#, r#"env.get("p").copied()? == 2u64"#), &["-Cdebug-assertions=on"]);
    let (ok, out) = said("excused", "broken");
    assert!(ok && out.contains("broken None 0"), "{out}");
}

/// `--emit-tests cpp|rust`: each policy's value at every input, from the model, agrees with the
/// runtime's; and a runtime that answers otherwise fails the test.
#[test]
#[cfg(target_os = "linux")]
fn policy_tests_in_cpp_and_rust_agree_with_the_runtime() {
    let t = Test::new("policytests");
    let with_policy = |p| EXECUTOR.replace("executor Store {", &format!("executor Store {{ {p}"));
    t.write("executor.dg", &with_policy(r#"policy test(a,b,c) = !a or b and c; policy tag = "x" or "a b";"#));
    let runtime = t.run(&["--emit-runtime"], 0, "danger_plan_next");
    let rust = t.run(&["--emit-tests", "rust"], 0, "fn test_agrees_with_the_model");
    assert!(rust.contains("([true, false, false], false)") && rust.contains("(\"a b\", true)") && rust.contains("(\"xx\", false)"), "{rust}");
    let cpp = t.run(&["--emit-tests", "cpp"], 0, "int danger_policy_tests()");
    t.write("all.rs", &format!("{runtime}\n{rust}"));
    t.write("policies.cpp", &cpp);
    let build = |bin: &str, args: &[&str]| assert!(Command::new(bin).args(args).current_dir(&t.0).status().unwrap().success(), "{bin} {args:?}");
    build("rustc", &["--edition=2021", "--test", "-o", "rust_tests", "all.rs"]);
    assert!(Command::new(t.0.join("rust_tests")).output().unwrap().status.success());
    t.write("runtime.rs", &runtime);
    build("rustc", &["--edition=2021", "--crate-type=staticlib", "-Cpanic=abort", "-o", "libruntime.a", "runtime.rs"]);
    build("c++", &["-std=c++17", "policies.cpp", "-L.", "-lruntime", "-pthread", "-ldl", "-o", "policies"]);
    let out = Command::new(t.0.join("policies")).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    // A runtime whose policy answers otherwise at one input fails the C++ test there.
    t.write("runtime.rs", &runtime.replace("!_a0 || _a1 && _a2", "!_a0 || _a1"));
    build("rustc", &["--edition=2021", "--crate-type=staticlib", "-Cpanic=abort", "-o", "libruntime.a", "runtime.rs"]);
    build("c++", &["-std=c++17", "policies.cpp", "-L.", "-lruntime", "-pthread", "-ldl", "-o", "policies"]);
    let out = Command::new(t.0.join("policies")).output().unwrap();
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("test(a=1, b=1, c=0): the model says 0"), "{}", String::from_utf8_lossy(&out.stderr));
    t.run(&["--emit-tests", "go"], 4, "cpp or rust");
}

/// `--emit-runtime --emit staticlib`: the same runtime as a freestanding object, which a C host links
/// with `cc` alone, giving it an allocator; its run passes the checker as the Rust build's does.
#[test]
#[cfg(target_os = "linux")]
fn c_runtime_object_to_checker() {
    if cfg!(target_arch = "aarch64") && !Command::new("rustup").args(["run", "nightly", "rustc", "-V"]).output().is_ok_and(|o| o.status.success()) {
        eprintln!("no nightly rustc for the aarch64 object's BTI: the plan object is not built");
        return;
    }
    let t = Test::new("cobject");
    t.run(&["--emit-runtime", "--emit", "staticlib", "-o", "libplan.a"], 0, "libplan.a");
    let header = fs::read_to_string(t.0.join("libplan.a.h")).unwrap();
    assert!(header.contains("void *danger_plan_alloc(size_t size, size_t align);"), "{header}");
    let exports = fs::read_to_string(t.0.join("libplan.a.exports")).unwrap();
    let mut exports: Vec<&str> = exports.lines().collect();
    exports.sort();
    assert_eq!(exports, ["danger_plan_close", "danger_plan_count", "danger_plan_done", "danger_plan_next", "danger_plan_open", "danger_plan_over", "danger_plan_release"]);
    t.write(
        "driver.c",
        r#"
#include "libplan.a.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static size_t live;
void *danger_plan_alloc(size_t size, size_t align) {
    void *p = NULL;
    if (posix_memalign(&p, align < sizeof(void *) ? sizeof(void *) : align, size ? size : 1)) return NULL;
    live++;
    return p;
}
void danger_plan_free(void *p, size_t size, size_t align) { (void)size; (void)align; live--; free(p); }
int main(void) {
    assert(!danger_plan_open("absent"));
    DangerPlan *h = danger_plan_open("install");
    assert(h);
    size_t outstanding[64], head = 0, tail = 0;
    printf("begin install test\n");
    for (;;) {
        const char *s = danger_plan_next(h);
        assert(s);
        if (!strcmp(s, "end")) break;
        if (!strncmp(s, "install ", 8)) {
            size_t id = strtoul(s + 8, NULL, 10);
            printf("test installed %zu\n", id);
            assert(!danger_plan_release(h, id));
            printf("test release %zu\n", id);
            continue;
        }
        if (strcmp(s, "wait")) {
            size_t id = strtoul(s, NULL, 10);
            if (id == 1 || id == 2) printf("test acquire %zu\n", id);
            printf("test start %s\n", s);
            outstanding[tail++ % 64] = id;
            continue;
        }
        size_t id = outstanding[head++ % 64];
        const char *reply = id == 0 ? "q,p" : id == 1 ? "a,b,c" : id == 2 ? "d" : "-";
        printf("test done %zu %s\n", id, reply);
        assert(!danger_plan_done(h, id, reply));
    }
    printf("end test\n");
    danger_plan_close(h);
    assert(live == 0);
    return 0;
}
"#,
    );
    let out = Command::new("cc").current_dir(&t.0).args(["-std=c11", "-D_POSIX_C_SOURCE=200809L", "-Wall", "-Werror", "driver.c", "libplan.a", "-o", "driver"]).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let undefined = Command::new("nm").args(["-u", "--format=just-symbols", "libplan.a"]).current_dir(&t.0).output().unwrap();
    let undefined = String::from_utf8_lossy(&undefined.stdout).into_owned();
    let allowed = ["memcpy", "memmove", "memset", "memcmp", "bcmp", "strlen", "danger_plan_alloc", "danger_plan_free"];
    assert!(undefined.lines().filter(|l| !l.is_empty() && !l.ends_with(':')).all(|s| allowed.contains(&s)), "{undefined}");
    let out = Command::new(t.0.join("driver")).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    t.trace("install", &String::from_utf8(out.stdout).unwrap(), 0, r#""parameters":{"n":4,"p":2,"w":2}"#);
}

#[test]
fn statements_share_one_set_of_lanes() {
    let t = Test::new("share");
    let small = "hold lane(2) until install capacity(3) blocked(1) pool(3);";
    let shared = "    share lane capacity(3) pool(3);\n    user insert lane(1) blocked(0);\n    gate install checks install_cost;";
    let executor = EXECUTOR.replace(HOLD, small).replace("    gate install checks install_cost;", shared);
    t.write("executor.dg", &executor);
    let first = INSTALL.lines().collect::<Vec<_>>();
    let second: Vec<String> = first
        .iter()
        .map(|l| match *l {
            "begin install s" => "begin install t".into(),
            "end s" => "end t".into(),
            l => l.replacen("s ", "t ", 1),
        })
        .collect();
    // `s` keeps one lane, the user `insert` takes one, and `t` holds one and waits with a free
    // slot for the third until `insert` releases it.
    let cut = first.iter().position(|l| *l == "s release 2").unwrap() + 1;
    let wait = second.iter().position(|l| l == "t acquire 2").unwrap();
    let mut lines: Vec<String> = first[..cut].iter().map(|l| l.to_string()).collect();
    lines.extend(["begin insert i".into(), "i acquire".into()]);
    lines.extend(second[..wait].iter().cloned());
    lines.extend(["i release".into(), "end i".into()]);
    lines.extend(second[wait..].iter().cloned());
    lines.extend(first[cut..].iter().map(|l| l.to_string()));
    let joint = lines.join("\n") + "\n";
    t.write("joint", &joint);
    let out = t.run(&["--shared", "joint"], 0, r#""concurrent":3,"max_held":3,"max_blocked":3"#);
    assert!(out.contains(r#""demand":3"#), "{out}");
    // Alone, `t` would have taken its second lane at once: its wait is underfill.
    t.write("alone", &(second.join("\n") + "\n"));
    t.run(&["--trace", "install", "alone"], 0, r#""statement":"t""#);
    for (from, to, reason) in [
        // The user still holds its lane when `t` takes a third.
        ("i release\nend i\nt acquire 2\nt start 2 keeper.parts q -\n", "t acquire 2\nt start 2 keeper.parts q -\ni release\nend i\n", "joint:33: statement t: shared: partition 2 exceeds the 3 lanes"),
        // A lane is free and `t` completes instead of taking it.
        ("i release\nend i\nt acquire 2\nt start 2 keeper.parts q -\nt done 1 b,a\n", "i release\nend i\nt done 1 b,a\nt acquire 2\nt start 2 keeper.parts q -\n", "active: idle lane before completion 1"),
        ("i release\nend i\n", "end i\n", "statement i: incomplete statement"),
        ("i acquire\n", "i acquire\ni acquire\n", "holds more than its 1 lanes"),
        ("begin insert i", "begin delete i", "not a held plan value or a user"),
        ("t done 0 q,p", "s done 0 q,p", "unexpected completion"),
    ] {
        assert!(joint.contains(from), "{from}");
        t.write("joint", &joint.replace(from, to));
        t.run(&["--shared", "joint"], 4, reason);
    }
    // Each plan fits the pool alone, but three shared lanes block three threads of two.
    t.write("executor.dg", &executor.replace("pool(3)", "pool(2)"));
    t.run(&[], 1, "share.lane.pool: 3 shared lanes * 1 blocked = 3 exceeds pool 2");
    t.write("executor.dg", &executor.replace("share lane capacity(3) pool(3)", "share lane capacity(3) pool(4)"));
    t.run(&[], 4, "but the executor shares capacity(3) pool(4)");
    t.write("executor.dg", &executor.replace("lane(1) blocked(0)", "lane(4) blocked(0)"));
    t.run(&[], 4, "user `insert` needs 0 < lane <= capacity(3)");
    t.write("executor.dg", &executor.replace("    share lane capacity(3) pool(3);\n", ""));
    t.run(&[], 4, "no `share lane`");
    // Each `install` owes an `insert` inside it: `s` has `i`, and `t` began after `i` did.
    let owes = "    ensures syncs on return of install { runs insert };\n";
    t.write("joint", &joint);
    t.write("executor.dg", &executor.replace("    share lane", &format!("{owes}    share lane")));
    let out = t.run(&["--shared", "joint"], 1, "ensures syncs: statement t of install returns, and no statement of insert began and ended inside it");
    assert!(out.contains(r#""ensures":[{"name":"syncs","value":"install","runs":"insert","returned":2,"kept":1,"excused":0}]"#), "{out}");
    // An `unless` over the plan's parameters excuses a return: each `install` lists two partitions.
    t.write("executor.dg", &executor.replace("    share lane", &format!("{}    share lane", owes.replace("};", "} unless { p == 2 };"))));
    let out = t.run(&["--shared", "joint"], 0, r#""ensures":[{"name":"syncs","value":"install","runs":"insert","returned":2,"kept":0,"excused":2}]"#);
    assert!(!out.contains("began and ended inside it"), "{out}");
    t.write("executor.dg", &executor.replace("    share lane", &format!("{}    share lane", owes.replace("};", "} unless { parts == 3 };"))));
    t.run(&["--shared", "joint"], 4, "ensures syncs: `unless { parts == 3 }`: unknown parameter `parts`");
    t.write("executor.dg", &executor.replace("    share lane", &format!("{}    share lane", owes.replace("of install", "of insert").replace("runs insert", "runs install").replace("};", "} unless { p == 3 };"))));
    t.run(&["--shared", "joint"], 4, "ensures syncs: `insert` is a user of the shared lanes, which has no parameters for an `unless` to read");
    t.write("executor.dg", &executor.replace("    share lane", &format!("{}    share lane", owes.replace("runs insert", "runs delete"))));
    t.run(&["--shared", "joint"], 4, "ensures syncs: `delete` is not a held plan value or a user");
    t.write("executor.dg", &executor.replace("    share lane", &format!("{}    share lane", owes.replace("runs insert", "runs install"))));
    t.run(&[], 4, "a statement cannot run itself inside itself");
    t.write("executor.dg", EXECUTOR);
    assert!(!t.run(&[], 0, "pass").contains(r#""share""#));
    t.run(&["--shared", "joint"], 4, "needs a `share lane`");
}

/// `danger locks MODEL.dg --plan EXECUTOR.dg` counts the statements of a plan whose `share lane`
/// names the model's semaphore among the semaphore's users.
#[test]
fn a_plan_that_names_the_models_semaphore_is_one_of_its_users() {
    let t = Test::new("semaphore");
    let small = "hold lane(2) until install capacity(3) blocked(1) pool(3);";
    let shared = "    share lane capacity(3) pool(3) semaphore(lanes);\n    user insert lane(1) blocked(0);\n    gate install checks install_cost;";
    let executor = EXECUTOR.replace(HOLD, small).replace("    gate install checks install_cost;", shared);
    t.write("executor.dg", &executor);
    t.run(&[], 0, r#""semaphore":"lanes""#);
    // The model lives apart from the plan's closed world of files.
    let model_dir = t.0.with_extension("model");
    fs::create_dir_all(&model_dir).unwrap();
    let model = model_dir.join("server.dg");
    let text = "shared lanes: Semaphore level 40 = 3;\nproc insert[i in 0..2] { acquire lanes { } }\n";
    fs::write(&model, text).unwrap();
    let locks = |model: &PathBuf| {
        let out = Command::new(env!("CARGO_BIN_EXE_danger")).args(["locks", model.to_str().unwrap(), "--plan", t.0.join("executor.dg").to_str().unwrap(), "--json"]).output().unwrap();
        (out.status.code(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    let (code, out) = locks(&model);
    assert_eq!(code, Some(0), "{out}");
    // Two processes of one unit, and the plan's statements, which may hold all three.
    assert!(out.contains(r#""capacity":"3","demand":5,"contended":true"#), "{out}");
    assert!(out.contains(r#""plans":[{"executor":"#) && out.contains(r#""holds":3,"held":[{"value":"install","lanes":2,"blocked":1},"#), "{out}");
    fs::write(&model, text.replace("= 3;", "= 4;")).unwrap();
    let (code, out) = locks(&model);
    assert_ne!(code, Some(0), "{out}");
    assert!(out.contains("its lanes have capacity(3), and the model's `lanes` has 4"), "{out}");
    fs::write(&model, text.replace("lanes", "slots")).unwrap();
    let (_, out) = locks(&model);
    assert!(out.contains("`semaphore(lanes)`, and the model has no `Semaphore` of that name"), "{out}");
    let _ = fs::remove_dir_all(&model_dir);
}

#[test]
fn fallible_trace_sink_and_queued_cancellation_snapshot() {
    let t = Test::new("fallible-queued");
    t.write("executor.dg", EXECUTOR);
    let runtime = t.run(&["--emit-runtime"], 0, "danger_plan_trace_fallible");
    assert!(runtime.contains("danger_plan_cancel_queued"), "{runtime}");
    let driver = format!(
        r#"{runtime}

fn cstr(p: *const std::ffi::c_char) -> String {{
    assert!(!p.is_null());
    unsafe {{ std::ffi::CStr::from_ptr(p).to_str().unwrap().to_owned() }}
}}

unsafe extern "C" fn fail_after_3(ctx: *mut core::ffi::c_void, _line: *const std::ffi::c_char) -> i32 {{
    let calls = &mut *(ctx as *mut usize);
    *calls += 1;
    if *calls > 3 {{ 1 }} else {{ 0 }}
}}

unsafe extern "C" fn fail_immediately(ctx: *mut core::ffi::c_void, _line: *const std::ffi::c_char) -> i32 {{
    let calls = &mut *(ctx as *mut usize);
    *calls += 1;
    1
}}

unsafe extern "C" fn submit_root_then_reject(
    ctx: *mut core::ffi::c_void,
    event: *const std::ffi::c_char,
    _held: i32,
) -> i32 {{
    let h = ctx as *mut Handle;
    let s = cstr(event);
    let id: usize = s.split_whitespace().next().unwrap().parse().unwrap();
    if id == 0 {{
        let reply = std::ffi::CString::new("q,p").unwrap();
        assert_eq!(danger_plan_done(h, 0, reply.as_ptr()), 0);
        0
    }} else {{
        // Partition 1 is delivered to submit; partition 2 is still buffered in `pending`.
        assert_eq!(id, 1);
        1
    }}
}}

unsafe extern "C" fn submit_root_only(
    ctx: *mut core::ffi::c_void,
    event: *const std::ffi::c_char,
    _held: i32,
) -> i32 {{
    let h = ctx as *mut Handle;
    let s = cstr(event);
    let id: usize = s.split_whitespace().next().unwrap().parse().unwrap();
    if id == 0 {{
        let reply = std::ffi::CString::new("q,p").unwrap();
        assert_eq!(danger_plan_done(h, 0, reply.as_ptr()), 0);
    }}
    0
}}

fn main() {{
    unsafe {{
        let plan = std::ffi::CString::new("install").unwrap();
        let sid = std::ffi::CString::new("s1").unwrap();

        // 1. Queued cancellation snapshot distinguishes buffered work while keeping danger_plan_cancel intact.
        let h = danger_plan_open(plan.as_ptr());
        assert!(!h.is_null());
        assert_eq!(danger_plan_dispatch(h, 0, Some(submit_root_then_reject), h.cast()), -1);
        assert_eq!(danger_plan_status(h), -1);
        assert_eq!(cstr(danger_plan_cancel(h)), "request:1 request:2 held:1 held:2");
        assert_eq!(cstr(danger_plan_cancel_queued(h)), "request:1 queued:request:2 held:1 held:2");
        danger_plan_close(h);

        // 2. Fallible trace sink failing mid-dispatch stops dispatch, does not re-invoke sink, and cancel works.
        let h = danger_plan_open(plan.as_ptr());
        let mut calls: usize = 0;
        assert_eq!(danger_plan_trace_fallible(h, sid.as_ptr(), Some(fail_after_3), (&mut calls as *mut usize).cast()), 0);
        assert_eq!(danger_plan_dispatch(h, 0, Some(submit_root_only), h.cast()), -1);
        assert_eq!(danger_plan_status(h), -1);
        assert_eq!(cstr(danger_plan_last_error(h)), "trace sink failed");
        let after_fail = calls;
        assert_eq!(after_fail, 4);
        assert_eq!(cstr(danger_plan_cancel(h)), "request:1 held:1");
        assert_eq!(calls, after_fail);
        danger_plan_close(h);
        assert_eq!(calls, after_fail);

        // 3. Fallible trace sink failing on `begin` fails cleanly without calling sink again.
        let h = danger_plan_open(plan.as_ptr());
        let mut calls0: usize = 0;
        assert_eq!(danger_plan_trace_fallible(h, sid.as_ptr(), Some(fail_immediately), (&mut calls0 as *mut usize).cast()), -1);
        assert_eq!(danger_plan_status(h), -1);
        assert_eq!(cstr(danger_plan_last_error(h)), "trace sink failed");
        assert_eq!(calls0, 1);
        danger_plan_close(h);
        assert_eq!(calls0, 1);
    }}
}}
"#
    );
    t.write("driver.rs", &driver);
    let status = Command::new("rustc")
        .args(["--edition=2021", "driver.rs", "-o", "driver"])
        .current_dir(&t.0)
        .status()
        .unwrap();
    assert!(status.success(), "rustc failed on emitted runtime");
    let run = Command::new(t.0.join("driver")).output().unwrap();
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
}
