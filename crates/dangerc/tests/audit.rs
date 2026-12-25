//! `danger audit` through the real command line.
#![cfg(unix)]
use std::path::{Path, PathBuf};
use std::process::Command;

struct Suite(PathBuf);

impl Suite {
    fn new(label: &str) -> Self {
        let path = std::env::temp_dir().join(format!("danger-audit-cli-{label}-{}", std::process::id()));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn run(&self, args: &[&str]) -> (i32, String) {
        let output = Command::new(env!("CARGO_BIN_EXE_danger"))
            .args(args)
            .current_dir(&self.0)
            .env("DANGER_HOME", Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
            .env("DANGER_TARGET_DIR", self.0.join("target"))
            .env("CARGO_NET_OFFLINE", "true")
            .output()
            .unwrap();
        let text = format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
        (output.status.code().unwrap_or(-1), text)
    }

    fn audit(&self, model: &str, more: &[&str]) -> (i32, String) {
        std::fs::write(self.0.join("m.dg"), model).unwrap();
        self.run(&[&["audit", "m.dg"], more].concat())
    }
}

impl Drop for Suite {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const COUNTER: &str = "shared count: u64 = 0;\nproc worker[i in 0..2] {\n    fetch count += 1;\n}\n";
const EXACT: &str = "invariant exact: !(forall p in worker { p.done() }) || count == 2;\n";

#[test]
fn a_weak_claim_gets_a_run_a_value_and_a_line_that_closes_the_gap() {
    let suite = Suite::new("weak");
    let weak = format!("{COUNTER}invariant small: count <= 2;\nexpect [] => pass;\n");
    let (code, text) = suite.audit(&weak, &[]);
    assert_eq!(code, 2, "{text}");
    for part in ["break_worker_split_count  m.dg:3: `fetch count += 1` becomes a load and a separate store", "ends with count = 1, which was only ever 2", "RESULT: WEAK"] {
        assert!(text.contains(part), "{part} is not in {text}");
    }
    let line = text.split("next: add `").nth(1).and_then(|t| t.split('`').next()).unwrap_or_else(|| panic!("{text}"));
    let (code, text) = suite.audit(&format!("{weak}{line}\n"), &[]);
    assert_eq!(code, 0, "{line} leaves {text}");
    assert!(text.contains("RESULT: STRONG"), "{text}");
}

#[test]
fn json_carries_the_same_facts_and_exit_code() {
    let suite = Suite::new("json");
    let (code, text) = suite.audit(&format!("{COUNTER}expect [] => pass;\n"), &["--json"]);
    assert_eq!(code, 2, "{text}");
    for part in ["\"command\":\"audit\"", "\"outcome\":\"weak\",\"exit_code\":2", "\"id\":\"break_worker_split_count\",\"file\":\"m.dg\",\"line\":3", "\"status\":\"unnoticed\"", "\"claim\":\"invariant suggested_1"] {
        assert!(text.contains(part), "{part} is not in {text}");
    }
    let (code, text) = suite.audit("proc {", &["--json"]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("\"outcome\":\"error\",\"exit_code\":4"), "{text}");
}

#[test]
fn an_acceptance_needs_a_gap_and_a_reason() {
    let suite = Suite::new("accept");
    let gaps = "accept break_worker_split_count: \"an estimate is enough\";\naccept break_worker_drop_count: \"an estimate is enough\";\n";
    let (code, text) = suite.audit(&format!("{COUNTER}expect [] => pass;\n{gaps}"), &[]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("accepted  break_worker_split_count") && text.contains("because an estimate is enough"), "{text}");
    let (code, text) = suite.audit(&format!("{COUNTER}{EXACT}expect [] => pass;\n{gaps}"), &[]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("m.dg:7: `accept break_worker_split_count` accepts a gap that is not there: `exact` notices it"), "{text}");
    let (code, text) = suite.audit(&format!("{COUNTER}{EXACT}expect [] => pass;\naccept break_nothing: \"why\";\n"), &[]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("no break has that name"), "{text}");
    let (code, text) = suite.run(&["check", "m.dg"]);
    assert_eq!(code, 0, "a check leaves breaks to the audit: {text}");
}

#[test]
fn a_variant_without_an_expectation_is_a_gap_until_it_is_accepted() {
    let suite = Suite::new("variant");
    let model = format!("variant racy;\n{COUNTER}{EXACT}expect [] => pass;\n");
    let (code, text) = suite.audit(&model, &[]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("`racy`: no `expect` line runs this variant"), "{text}");
    assert_eq!(suite.audit(&format!("{model}accept racy: \"it takes a build host\";\n"), &[]).0, 0);
}

#[test]
fn a_program_that_fails_or_is_refused_is_not_audited() {
    let suite = Suite::new("stopped");
    let (code, text) = suite.audit(&format!("{COUNTER}invariant wrong: count < 2;\nexpect [] => pass;\n"), &[]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("the program itself breaks `wrong`") && text.contains("RESULT: BROKEN"), "{text}");
    let racing = "shared a: u8 = 0;\nshared b: u8 = 0;\nproc p { store@relaxed a = 1; let r: u8 = load@relaxed b; }\nproc q { store@relaxed b = 1; let r: u8 = load@relaxed a; }\nexpect [] => pass;\n";
    let (code, text) = suite.audit(racing, &[]);
    assert_eq!(code, 3, "{text}");
    assert!(text.contains("RESULT: REFUSED"), "{text}");
}

#[test]
fn a_break_that_no_process_can_see_is_left_out_and_an_open_one_is_not_called_noticed() {
    let suite = Suite::new("quiet");
    let unread = "shared turn: u8 = 0;\nproc only { store turn = 0; }\nexpect [] => pass;\n";
    let (code, text) = suite.audit(unread, &[]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("0 noticed, 0 unnoticed, 0 undecided") && text.contains("1 change nothing a process can see"), "{text}");
    let endless = "shared n: u64 = 0;\nproc p { loop { if load n >= 9 { break; } fetch n += 1; } }\nproc q { cas n: 3 => 3; }\ninvariant small: n <= 9;\nexpect [] => pass;\n";
    let (code, text) = suite.audit(endless, &["--max-states", "5"]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("Undecided") && text.contains("RESULT: UNDECIDED") && !text.contains("unnoticed breaks"), "{text}");
}

#[test]
fn danger_test_says_when_claims_are_weak_and_stays_quiet_when_they_are_not() {
    let suite = Suite::new("in-test");
    let (_, _) = suite.audit(&format!("{COUNTER}expect [] => pass;\n"), &[]);
    let (code, text) = suite.run(&["test", "m.dg"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("weak claims: 2 of 2 ways to break this program go unnoticed") && text.contains("next: run `danger audit m.dg`"), "{text}");
    let (_, text) = suite.run(&["test", "m.dg", "--json"]);
    assert!(text.contains("\"audit\":{\"outcome\":\"weak\",\"breaks\":2,\"unnoticed\":[\"break_worker_split_count\",\"break_worker_drop_count\"]"), "{text}");
    std::fs::write(suite.0.join("m.dg"), format!("{COUNTER}{EXACT}expect [] => pass;\n")).unwrap();
    let (code, text) = suite.run(&["test", "m.dg"]);
    assert_eq!(code, 0, "{text}");
    assert!(!text.contains("claims"), "{text}");
}

#[test]
fn the_command_line_is_checked() {
    let suite = Suite::new("usage");
    for (args, said) in [
        (&["audit"][..], "takes one .dg file"),
        (&["audit", "a.dg", "b.dg"], "takes one .dg file"),
        (&["audit", "main.rs"], "is not a .dg file"),
        (&["audit", "a.dg", "--nope"], "unknown option `--nope`"),
        (&["audit", "a.dg", "--max-states", "0"], "takes a positive integer"),
        (&["audit", "a.dg", "--variant"], "--variant takes a name"),
    ] {
        let (code, text) = suite.run(args);
        assert_eq!(code, 4, "{args:?}: {text}");
        assert!(text.contains(said), "{args:?}: {text}");
    }
    let (code, text) = suite.run(&["help", "audit"]);
    assert_eq!(code, 0);
    assert!(text.contains("Usage: danger audit FILE.dg"), "{text}");
}

#[test]
fn a_model_named_audit_is_used_by_audits_and_by_nothing_else() {
    let suite = Suite::new("model");
    let model = "param N: u64 = 9;\nmodel { N = 3; }\nmodel audit { N = 2; }\nshared count: u64 = 0;\nproc worker[i in 0..N] { fetch count += 1; }\nvariant off;\ninvariant exact: !(forall p in worker { p.done() }) || (count == N && !off);\nexpect [] => pass;\nexpect [off] => violates exact;\n";
    let (code, text) = suite.audit(model, &[]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("(model audit)"), "{text}");
    let (code, text) = suite.run(&["test", "m.dg"]);
    assert_eq!(code, 0, "{text}");
    assert!(!text.contains("model audit"), "{text}");
}

#[test]
fn a_file_that_expects_no_pass_has_nothing_to_audit() {
    let suite = Suite::new("nopass");
    let (code, text) = suite.audit(&format!("{COUNTER}invariant wrong: count < 2;\nexpect [] => violates wrong;\n"), &[]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("expects no case to pass"), "{text}");
}

#[test]
fn a_run_past_the_bound_can_notice_a_break_but_never_clears_one() {
    let suite = Suite::new("deep");
    let model = "shared count: u64 = 0;\nshared hint: u64 = 0;\nproc worker[i in 0..3] {\n    for k in 0u64..12 { fetch count += 1; }\n    fetch hint += 1;\n}\ninvariant exact: !(forall p in worker { p.done() }) || count == 36;\nexpect [] => pass;\n";
    let (code, text) = suite.audit(model, &["--max-states", "200", "--json"]);
    assert_eq!(code, 2, "{text}");
    let status = |id: &str| text.split(&format!("\"id\":\"{id}\"")).nth(1).and_then(|t| t.split("\"status\":\"").nth(1)).and_then(|t| t.split('"').next()).map(str::to_string);
    assert_eq!(status("break_worker_drop_count").as_deref(), Some("noticed"), "{text}");
    assert_eq!(status("break_worker_drop_hint").as_deref(), Some("undecided"), "{text}");
}
