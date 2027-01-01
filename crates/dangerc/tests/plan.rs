use std::{fs, path::PathBuf, process::Command};

const ROOT: &str = include_str!("../../../docs/plan-example/executor.dg");
const COST: &str = include_str!("../../../docs/plan-example/cost.dg");
const TRACE: &str = include_str!("../../../docs/plan-example/run.trace");

struct Fixture(PathBuf);
impl Fixture {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("plan-{name}-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let f = Self(dir);
        f.write("executor.dg", ROOT);
        f.write("cost.dg", COST);
        f
    }
    fn write(&self, path: &str, text: &str) {
        fs::write(self.0.join(path), text).unwrap();
    }
    fn run(&self, args: &[&str], code: i32, reason: &str) -> String {
        let out = Command::new(env!("CARGO_BIN_EXE_danger"))
            .current_dir(&self.0)
            .args(["plan", "executor.dg", "--json"])
            .args(args)
            .output()
            .unwrap();
        let msg = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.status.code(), Some(code), "{msg}");
        assert!(msg.contains(reason), "expected {reason}: {msg}");
        msg
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn dag_and_schedule_are_separate_obligations() {
    let f = Fixture::new("dag");
    let report = f.run(&[], 0, "\"pass\":true");
    for part in [
        "\"depth\":2",
        "\"depth\":0",
        "\"after\":[2]",
        "\"rounds\":[[0, 1], [2, 3], [4, 5]]",
        "cost.active: round 0",
        "\"work\":{\"s3.list\":3,\"s3.load\":3}",
    ] {
        assert!(report.contains(part), "{report}");
    }
    f.write("run", TRACE);
    let trace = ["--trace", "small", "run"];
    f.run(&trace, 0, "\"trace\":true");
    f.write(
        "run",
        "0:s3.list\n1:s3.list\n2:s3.list\n3:s3.load\n4:s3.load\n5:s3.load",
    );
    f.run(&trace, 1, "\"failures\":[\"cost.active:");
    for (events, error) in [
        ("0:s3.list 3:s3.load", "not ready"),
        ("0:s3.list 0:s3.list", "repeated"),
        ("0:s3.load", "wrong resource"),
        ("0:s3.list 2:s3.list", "incomplete"),
        ("0:s3.list 1:s3.list 2:s3.list", "exceeds width"),
    ] {
        f.write("run", events);
        f.run(&trace, 4, error);
    }
}

#[test]
fn false_dependencies_and_serialization() {
    let f = Fixture::new("edges");
    for (from, to, code, error) in [
        (" after list[i]", "", 1, "cost.paired"),
        ("list[i]", "list[*]", 1, "cost.paired"),
        ("list[i]", "load[i]", 4, "earlier effect"),
        ("list[i]", "list[i], list[i]", 4, "duplicate dependency"),
        ("list[i]", "list[3]", 4, "invalid dependency"),
        ("load[n]", "load[n + 1]", 4, "cardinality"),
        ("work_conserving(w)", "work_conserving(1)", 1, "cost.width"),
        ("install(3, 2)", "install(3, 1)", 1, "plant survived"),
    ] {
        f.write("executor.dg", &ROOT.replace(from, to));
        f.run(&[], code, error);
    }
}

#[test]
fn exact_work_and_claim_validation() {
    let f = Fixture::new("claims");
    for (from, to, code, error) in [
        (
            "s3.load] == n",
            "s3.load] == n + 1",
            1,
            "cost.work[s3.load]",
        ),
        ("s3.load", "s3.lost", 4, "exact work"),
        ("s3.load", "s3.list", 4, "duplicate"),
        ("depth <= 2", "depth <= 1", 1, "cost.depth"),
        (
            "depth[s3.list] <= 1",
            "depth[s3.list] <= 0",
            1,
            "cost.depth[s3.list]",
        ),
        ("depth[s3.list]", "depth[s3]", 4, "unknown depth"),
        ("== n;", "<= n;", 4, "expected `==`"),
        ("min(w, ready)", "min(w, active)", 4, "expected `ready`"),
        ("min(w, ready)", "min(x, ready)", 4, "unknown parameter"),
        ("over install", "over other", 4, "not over"),
    ] {
        f.write("cost.dg", &COST.replace(from, to));
        f.run(&[], code, error);
    }
}

#[test]
fn checked_expressions_and_rebinding() {
    let f = Fixture::new("math");
    f.write(
        "executor.dg",
        &ROOT
            .replace("[n]", "[ceil_div(n * 2 + 0, 2)]")
            .replace("work_conserving(w)", "work_conserving((w - 1) + 1)"),
    );
    f.run(&["--bind", "small", "8,3"], 0, "\"s3.list\":8");
    f.run(
        &["--bind", "small", "18446744073709551615,2"],
        4,
        "overflow",
    );
    f.run(&["--bind", "small", "2,0"], 4, "positive");
    for (expr, reason) in [
        ("1 / 0", "zero divisor"),
        ("0 - 1", "overflow"),
        ("0", "positive"),
        ("n +", "decimal"),
        ("w()", "expected"),
    ] {
        f.write(
            "executor.dg",
            &ROOT.replace("work_conserving(w)", &format!("work_conserving({expr})")),
        );
        f.run(&[], 4, reason);
    }
}

#[test]
fn manifest_is_closed_recursively() {
    let f = Fixture::new("manifest");
    for (from, to, reason) in [
        ("gate empty checks cost;", "", "one gate"),
        (
            "expect [serial] small => violates cost.active;",
            "",
            "serial plant",
        ),
        ("cost.active", "other.active", "target"),
        ("include \"cost.dg\";", "", "unreferenced"),
        (
            "gate small checks cost;",
            "gate small checks other;",
            "unknown claim",
        ),
    ] {
        f.write("executor.dg", &ROOT.replace(from, to));
        f.run(&[], 4, reason);
    }
    f.write("executor.dg", ROOT);
    fs::create_dir(f.0.join("nested")).unwrap();
    f.write(
        "nested/unused.dg",
        &COST.replace("claim cost", "claim spare"),
    );
    f.run(&[], 4, "unreferenced .dg file `nested/unused.dg`");
    f.write(
        "executor.dg",
        &ROOT.replace("include", "include \"nested/unused.dg\"; include"),
    );
    f.run(&[], 4, "claim `spare`");
    f.write(
        "nested/unused.dg",
        "plan hidden() {let a[1] = effect local; schedule work_conserving(2);}",
    );
    f.run(&[], 4, "ungated plan");
}

#[test]
fn parametric_plan_families_prove_and_refute_without_materializing() {
    let f = Fixture::new("prove");
    let proved = f.run(&["--prove"], 0, "\"status\":\"proved\"");
    assert!(proved.contains("\"pass\":true") && proved.contains("\"counterexample\":null"), "{proved}");

    let pipe_f = Fixture::new("pipe");
    let _ = fs::remove_file(pipe_f.0.join("cost.dg"));
    pipe_f.write(
        "executor.dg",
        "plan pipeline(n: u64, batch: Width, w: Width) {\n\
             let marker[1] = effect coord.mark;\n\
             let list[ceil_div(n, batch)] = effect s3.list;\n\
             let load[ceil_div(n, batch)] = effect s3.load after list[i], marker[0];\n\
             let commit[1] = effect coord.commit after load[*];\n\
             schedule work_conserving(w);\n\
         }\n\
         claim pipe_cost over pipeline {\n\
             work[coord.mark] == 1;\n\
             work[s3.list] == ceil_div(n, batch);\n\
             work[s3.load] == ceil_div(n, batch);\n\
             work[coord.commit] == 1;\n\
             depth <= 3;\n\
             depth[s3.list] <= 1;\n\
             whenever ready > 0 { active == min(w, ready) }\n\
         }\n\
         executor Store {\n\
             let sample = pipeline(4, 2, 2);\n\
             gate sample checks pipe_cost;\n\
             expect [serial] sample => violates pipe_cost.active;\n\
         }\n",
    );
    let pipe = pipe_f.run(&["--prove"], 0, "\"status\":\"proved\"");
    assert!(pipe.contains("\"pass\":true"), "{pipe}");

    f.write("executor.dg", &ROOT.replace(" after list[i]", ""));
    let missing = f.run(&["--prove"], 1, "\"status\":\"broken\"");
    assert!(
        missing.contains("cost.paired") && missing.contains(r#""counterexample":{"n":2,"w":1}"#),
        "{missing}"
    );

    f.write("executor.dg", &ROOT.replace("load[n]", "load[n + 1]"));
    let card = f.run(&["--prove"], 1, "\"status\":\"broken\"");
    assert!(card.contains("cardinality mismatch"), "{card}");

    f.write("cost.dg", &COST.replace("paired load after list;\n", ""));
    f.write("executor.dg", &ROOT.replace("after list[i]", "after list[0]"));
    let oob = f.run(&["--prove"], 1, "\"status\":\"broken\"");
    assert!(oob.contains("index out of range") && oob.contains(r#""counterexample":{"n":0,"w":1}"#), "{oob}");

    f.write("executor.dg", ROOT);
    f.write("cost.dg", &COST.replace("s3.load] == n", "s3.load] == n + 1"));
    let bad_work = f.run(&["--prove"], 1, "\"status\":\"broken\"");
    assert!(
        bad_work.contains("cost.work[s3.load]")
            && bad_work.contains(r#""counterexample":{"n":0,"w":1}"#),
        "{bad_work}"
    );

    f.write("cost.dg", &COST.replace("s3.load] == n", "s3.load] == min(n, 3)"));
    let bad_min = f.run(&["--prove"], 1, "\"status\":\"broken\"");
    assert!(
        bad_min.contains("cost.work[s3.load]")
            && bad_min.contains(r#""counterexample":{"n":4,"w":1}"#),
        "{bad_min}"
    );

    f.write("cost.dg", &COST.replace("depth <= 2", "depth <= 1"));
    let bad_depth = f.run(&["--prove"], 1, "\"status\":\"broken\"");
    assert!(
        bad_depth.contains("cost.depth")
            && bad_depth.contains(r#""counterexample":{"n":1,"w":1}"#),
        "{bad_depth}"
    );

    f.write("cost.dg", COST);
    f.write("executor.dg", &ROOT.replace("work_conserving(w)", "work_conserving(w + 1)"));
    let bad_width = f.run(&["--prove"], 1, "\"status\":\"broken\"");
    assert!(
        bad_width.contains("cost.width")
            && bad_width.contains(r#""counterexample":{"n":0,"w":1}"#),
        "{bad_width}"
    );
}

#[test]
fn chain_plan_same_family_predecessor_symbolic_and_proved() {
    let f = Fixture::new("chain");
    let executor = r#"
plan persistent(n: Width, w: Width) {
    let head[w] = effect xz.head;
    let tail[n - 1] = effect xz.tail after head[*], tail[i - 1];
    schedule work_conserving(w);
}

executor Xz {
    include "cost.dg";
    let stream = persistent(4, 2);
    let single = persistent(1, 2);
    gate stream checks chain_cost;
    gate single checks chain_cost;
    expect [serial] stream => violates chain_cost.active;
}
"#;
    let cost = r#"
claim chain_cost over persistent {
    work[xz.head] == w;
    work[xz.tail] == n - 1;
    depth <= n;
    depth[xz.tail] <= n - 1;
    whenever ready > 0 { active == min(w, ready); }
}
"#;
    f.write("executor.dg", executor);
    f.write("cost.dg", cost);
    // Concrete + symbolic all-n check passes.
    let ok = f.run(&[], 0, "\"pass\":true");
    assert!(ok.contains(r#""depth":4,"depth_limit":4"#), "{ok}");
    assert!(ok.contains(r#""rounds":[[0, 1], [2], [3], [4]]"#), "{ok}");
    // SMT --prove proves depth <= n and depth[xz.tail] <= n - 1 for all n >= 1.
    f.run(&["--prove"], 0, "\"status\":\"proved\"");

    // Tightening depth <= n - 1 must fail both concretely and with --prove (chain has depth n).
    f.write("cost.dg", &cost.replace("depth <= n;", "depth <= n - 1;"));
    f.run(&[], 1, "chain_cost.depth: 4 > 3");
    let bad = f.run(&["--prove"], 1, "\"status\":\"broken\"");
    assert!(bad.contains("chain_cost.depth"), "{bad}");

    // Tightening depth[xz.tail] <= 3 passes concretely for n=4, but fails symbolically & with --prove (n=5).
    f.write("cost.dg", &cost.replace("depth[xz.tail] <= n - 1;", "depth[xz.tail] <= 3;"));
    f.run(&[], 0, "\"pass\":true");
    let sym_bad = f.run(&["--prove"], 1, "\"status\":\"broken\"");
    assert!(sym_bad.contains("chain_cost.depth[xz.tail]"), "{sym_bad}");

    // Self-dependency without `[i - 1]` is rejected at parse time.
    f.write("cost.dg", cost);
    f.write("executor.dg", &executor.replace("tail[i - 1]", "tail[i]"));
    f.run(&[], 4, "expected earlier effect (or same-family `[i - 1]`), found `tail`");

    // Duplicate `tail[i - 1]` is rejected when tail has >= 2 members.
    f.write(
        "executor.dg",
        &executor.replace("tail[i - 1]", "tail[i - 1], tail[i - 1]"),
    );
    f.run(&[], 4, "duplicate dependency");

    // The chain carries `--all-n`'s structural induction too.
    f.write("executor.dg", executor);
    f.run(&["--all-n"], 0, "\"all_n\":true");
}

#[test]
fn serial_width_claims_with_the_uniform_gap() {
    let f = Fixture::new("serial");
    let executor = r#"
plan fan(n: u64, w: Width) {
    let encode[n] = effect xz.encode_frag;
    let splice[1] = effect xz.splice after encode[*];
    schedule work_conserving(1);
}

executor Xz {
    include "cost.dg";
    let a = fan(4, 1);
    let b = fan(1, 1);
    gate a checks serial_cost;
    gate b checks serial_cost;
}
"#;
    let parallel = executor.replace("work_conserving(1)", "work_conserving(2)");
    let cost = r#"
claim serial_cost over fan {
    work[xz.encode_frag] == n;
    work[xz.splice] == 1;
    depth <= 2;
    accept uniform: "the route is one worker over a serial chain";
    whenever ready > 0 { active == 1 }
}
"#;
    f.write("executor.dg", executor);
    f.write("cost.dg", cost);
    // The constant width 1 clause checks at the honest dispatch, and proves.
    f.run(&[], 0, "\"pass\":true");
    f.run(&["--prove"], 0, "\"status\":\"proved\"");

    // The min(1, ready) twin of the clause is the same constant-1 claim.
    f.write("cost.dg", &cost.replace("active == 1", "active == min(1, ready)"));
    f.run(&["--prove"], 0, "\"status\":\"proved\"");

    // A parallel schedule violates `active == 1` on its own honest run — no
    // plant needed to catch it.
    f.write("cost.dg", cost);
    f.write("executor.dg", &parallel);
    let caught = f.run(&[], 1, "serial_cost.active");
    assert!(caught.contains("active=2"), "{caught}");

    // The width-1 claim rides no firing serial plant, so an `expect [serial]`
    // row is refused beside the accepted gap, and survives the plant without it.
    let with_serial = executor.replace(
        "gate b checks serial_cost;",
        "gate b checks serial_cost;\n    expect [serial] a => violates serial_cost.active;",
    );
    f.write("executor.dg", &with_serial);
    f.run(&[], 4, "accepted its uniform gap");
    f.write(
        "cost.dg",
        &cost.replace("    accept uniform: \"the route is one worker over a serial chain\";\n", ""),
    );
    f.run(&[], 1, "serial plant survived");

    // With no accept line the missing plant is refused, naming the remedy.
    f.write("executor.dg", executor);
    f.run(&[], 4, "needs a gate and serial plant");
    f.run(&[], 4, "accept uniform");
}

#[test]
fn the_uniform_gap_refuses_parametric_or_wide_clauses() {
    let f = Fixture::new("gap");
    let base = r#"
plan fan(n: u64, w: Width) {
    let encode[n] = effect xz.encode_frag;
    let splice[1] = effect xz.splice after encode[*];
    schedule WORK;
}

executor Xz {
    include "cost.dg";
    let a = fan(4, 2);
    gate a checks serial_cost;
}
"#;
    // A parametric clause can select its own violating widths, so no accept.
    f.write("executor.dg", &base.replace("WORK", "work_conserving(w)"));
    f.write(
        "cost.dg",
        r#"
claim serial_cost over fan {
    work[xz.encode_frag] == n;
    work[xz.splice] == 1;
    depth <= ceil_div(n, w) + 1;
    accept uniform: "no";
    whenever ready > 0 { active == min(w, ready) }
}
"#,
    );
    f.run(&[], 4, "needs the constant width 1");
    // Any other constant width carries a firing serial plant (`expect [serial]`).
    f.write("executor.dg", &base.replace("WORK", "work_conserving(2)"));
    f.write(
        "cost.dg",
        r#"
claim serial_cost over fan {
    work[xz.encode_frag] == n;
    work[xz.splice] == 1;
    depth <= 3;
    accept uniform: "no";
    whenever ready > 0 { active == 2 }
}
"#,
    );
    f.run(&[], 4, "carries a firing serial plant");
    // And a listing keeps its plant; `accept uniform` is for static serial routes.
    f.write("executor.dg", r#"
plan drain(w: Width) {
    listing keeper.partitions, keeper.parts;
    items s3.list, s3.load;
    schedule work_conserving(w);
}

executor Xz {
    include "cost.dg";
    let a = drain(2);
    gate a checks serial_cost;
}
"#);
    f.write(
        "cost.dg",
        r#"
claim serial_cost over drain {
    work[keeper.partitions] == 1;
    work[keeper.parts] == p;
    work[s3.list] == n;
    work[s3.load] == n;
    depth <= 4;
    accept uniform: "no";
    whenever ready > 0 { active == min(w, ready) }
}
"#,
    );
    f.run(&[], 4, "`accept uniform` is for static serial routes");
}

#[test]
fn ceil_div_bounds_prove_in_all_n() {
    let f = Fixture::new("ceil");
    let executor = r#"
plan fan(n: u64, w: Width) {
    let encode[n] = effect xz.encode_frag;
    let splice[1] = effect xz.splice after encode[*];
    schedule work_conserving(w);
}

executor Xz {
    include "cost.dg";
    let a = fan(4, 2);
    let z = fan(0, 3);
    gate a checks staggered_cost;
    gate z checks staggered_cost;
    expect [serial] a => violates staggered_cost.active;
}
"#;
    let cost = r#"
claim staggered_cost over fan {
    work[xz.encode_frag] == n;
    work[xz.splice] == 1;
    depth <= ceil_div(n, w) + 1;
    depth[xz.encode_frag] <= ceil_div(n, w);
    whenever ready > 0 { active == min(w, ready) }
}
"#;
    f.write("executor.dg", executor);
    f.write("cost.dg", cost);
    // The staging bounds are folded to the numerator's floor: at least 1
    // wherever the family is nonempty. --all-n proves them for all bindings.
    f.run(&["--all-n"], 0, "\"all_n\":true");

    // A scaled leaf is the same one floor.
    f.write(
        "cost.dg",
        &cost.replace("depth <= ceil_div(n, w) + 1;", "depth <= 2 * ceil_div(n, w) + 1;"),
    );
    f.run(&["--all-n"], 0, "\"all_n\":true");

    // Dropping the stage from the bound is FALSE: the plan's depth is 2 where
    // the ceiling is 1 (n = 1, w wide). A sampled binding carries that.
    f.write(
        "cost.dg",
        &cost.replace("depth <= ceil_div(n, w) + 1;", "depth <= ceil_div(n, w);"),
    );
    f.run(&["--all-n"], 4, "depth bound exceeded");
    f.run(&["--all-n", "--prove"], 1, "\"status\":\"broken\"");

    // A bound whose floor form decides nothing (ceil(w + 1, w) is 2 at every
    // width, but the floor says 1) refuses all-n and lets --prove take it.
    f.write(
        "cost.dg",
        &cost.replace("depth <= ceil_div(n, w) + 1;", "depth <= ceil_div(w + 1, w);"),
    );
    f.run(&["--all-n"], 4, "does not decide");
    f.run(&["--all-n", "--prove"], 4, "does not decide");
    f.run(&["--prove"], 0, "\"status\":\"proved\"");
}

#[test]
fn all_n_lifts_the_domain_a_subtraction_refuses() {
    // `tail[n - 1]` with `work == n - 1` represents n >= 1: the n = 0 corner
    // underflows and the plan refuses it at every binding. The all-n
    // induction runs over exactly the representable cardinalities.
    let f = Fixture::new("chain-n");
    let executor = r#"
plan persistent(n: u64, w: Width) {
    let head[1] = effect xz.head;
    let tail[n - 1] = effect xz.tail after head[0], tail[i - 1];
    schedule work_conserving(1);
}

executor Xz {
    include "cost.dg";
    let a = persistent(4, 1);
    gate a checks chain_cost;
}
"#;
    let cost = r#"
claim chain_cost over persistent {
    work[xz.head] == 1;
    work[xz.tail] == n - 1;
    depth <= n;
    accept uniform: "the route is one worker over the chunk chain";
    whenever ready > 0 { active == 1 }
}
"#;
    f.write("executor.dg", executor);
    f.write("cost.dg", cost);
    f.run(&[], 0, "\"pass\":true");
    f.run(&["--all-n"], 0, "\"all_n\":true");
    f.run(&["--prove"], 0, "\"status\":\"proved\"");

    // The unrepresentable corner stays refused on a forced bind.
    f.run(&["--bind", "a", "0,1"], 4, "invalid u64 arithmetic");

    // And a claim bound too tight to hold over the lifted domain is broken.
    f.write("cost.dg", &cost.replace("depth <= n;", "depth <= n - 1;"));
    f.run(&["--all-n"], 4, "depth bound exceeded");
    f.run(&["--prove"], 1, "\"status\":\"broken\"");
}
