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
