//! `danger audit` through the real command line.
#![cfg(unix)]
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};

struct Suite(PathBuf);

impl Suite {
    fn new(label: &str) -> Self {
        static MADE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let number = MADE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("danger-audit-cli-{label}-{}-{number}", std::process::id()));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn run(&self, args: &[&str]) -> (i32, String) {
        let output = start::danger()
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

const BANK: &str = "shared a: Mutex<u8> = 2;\nshared b: Mutex<u8> = 0;\nproc t[i in 0..2] {\n    lock x = a { if *x >= 2 { lock y = b { *x -= 2; *y += 2; } } }\n}\n";

#[test]
fn a_comparison_of_what_a_lock_protects_is_moved_by_one() {
    let suite = Suite::new("bank");
    let weak = format!("{BANK}invariant total: *b <= 2;\nexpect [] => pass;\n");
    let (code, text) = suite.audit(&weak, &[]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("break_t_bound_a  m.dg:4: `>=` becomes `>` in `*x >= 2`"), "{text}");
    let line = text.split("next: add `").nth(1).and_then(|t| t.split('`').next()).unwrap_or_else(|| panic!("{text}"));
    let (code, text) = suite.audit(&format!("{weak}{line}\n"), &[]);
    assert_eq!(code, 0, "{line} leaves {text}");
}

/// The break of a comparison in a claim turns the whole comparison, an `if` on its right included.
#[test]
fn a_claim_that_compares_with_an_if_expression_is_audited() {
    let suite = Suite::new("if");
    let model = format!("{COUNTER}param WIDE: u64 = 1;\ninvariant capped: count <= if WIDE == 1 {{ 2 }} else if WIDE == 2 {{ 4 }} else {{ 6 }};\nexpect [] => pass;\n");
    let (code, text) = suite.audit(&model, &[]);
    assert!(code == 0 || code == 2, "{text}");
    assert!(text.contains("RESULT:") && !text.contains("does not compile"), "{text}");
}

#[test]
fn a_comparison_kept_in_a_local_is_moved_by_one() {
    let suite = Suite::new("kept");
    let kept = "shared a: Mutex<u8> = 2;\nproc t {\n    let mut ok = false;\n    lock x = a { ok = *x >= 2; }\n}\nexpect [] => pass;\n";
    let (_, text) = suite.audit(kept, &["--json"]);
    assert!(text.contains("\"id\":\"break_t_bound_a\""), "{text}");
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
    assert!(text.contains("0 noticed, 0 unnoticed, ") && text.contains("2 make no difference"), "{text}");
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
    assert!(text.contains("weak claims: 2 of 3 ways to break this program go unnoticed") && text.contains("next: run `danger audit m.dg`"), "{text}");
    let (_, text) = suite.run(&["test", "m.dg", "--json"]);
    assert!(text.contains("\"audit\":{\"outcome\":\"weak\",\"breaks\":3,\"unnoticed\":[\"break_worker_split_count\",\"break_worker_drop_count\"]"), "{text}");
    std::fs::write(suite.0.join("m.dg"), format!("{COUNTER}{EXACT}expect [] => pass;\n")).unwrap();
    let (code, text) = suite.run(&["test", "m.dg"]);
    assert_eq!(code, 0, "{text}");
    assert!(!text.contains("claims"), "{text}");
}

#[test]
fn danger_test_audits_a_new_model_without_building_its_broken_programs() {
    let suite = Suite::new("interpreted");
    std::fs::write(suite.0.join("m.dg"), format!("{COUNTER}expect [] => pass;\n")).unwrap();
    let (code, text) = suite.run(&["test", "m.dg"]);
    assert!(code == 0 && text.contains("weak claims: 2 of 3 ways to break this program go unnoticed"), "{text}");
    let built = |dir: &Path| {
        let (mut open, mut found) = (vec![dir.to_path_buf()], Vec::new());
        while let Some(dir) = open.pop() {
            for entry in std::fs::read_dir(dir).unwrap().flatten() {
                match entry.file_type() {
                    Ok(kind) if kind.is_dir() => open.push(entry.path()),
                    _ if entry.file_name().to_string_lossy().contains("-audit-") => found.push(entry.path()),
                    _ => {}
                }
            }
        }
        found
    };
    assert_eq!(built(&suite.0), Vec::<PathBuf>::new());
    suite.run(&["audit", "m.dg"]);
    assert_ne!(built(&suite.0), Vec::<PathBuf>::new(), "the test would not see a build");
}

#[test]
fn every_model_of_a_package_is_audited() {
    let suite = Suite::new("package");
    std::fs::create_dir_all(suite.0.join("app/src")).unwrap();
    let write = |name: &str, text: &str| std::fs::write(suite.0.join("app").join(name), text).unwrap();
    write("Cargo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n");
    write("src/main.rs", "fn main() {}\n");
    let (code, text) = suite.run(&["audit", "app"]);
    assert!(code == 4 && text.contains("contains no .dg models or contracted Rust functions"), "{text}");
    write("src/exact.dg", &format!("{COUNTER}{EXACT}expect [] => pass;\n"));
    let (code, text) = suite.run(&["audit", "app"]);
    assert!(code == 0 && text.contains("PACKAGE: STRONG, 1 of 1 models have strong claims"), "{text}");
    write("src/loose.dg", &format!("{COUNTER}variant twice;\nexpect [] => pass;\naccept twice: \"only named here\";\n"));
    let (code, text) = suite.run(&["audit", "app/Cargo.toml"]);
    assert!(code == 2 && text.contains("PACKAGE: WEAK, 1 of 2 models have strong claims"), "{text}");
    let (code, text) = suite.run(&["audit", "app", "--brief"]);
    assert!(code == 2 && text.contains("\"models\":[") && text.contains("\"claim\":\"break_worker_split_count\"") && text.contains("app/src/loose.dg"), "{text}");
    let (code, text) = suite.run(&["audit", "app", "--variant", "twice", "--json"]);
    assert!(code == 2 && text.contains("loose.dg") && !text.contains("exact.dg"), "{text}");
    write("src/broken.dg", "shared a: u8 = 0;\nproc p { store a = 1; }\ninvariant zero: a == 0;\nexpect [] => pass;\n");
    let (code, text) = suite.run(&["audit", "app", "--json"]);
    assert!(code == 1 && text.contains("\"outcome\":\"broken\",\"exit_code\":1,\"models\""), "{text}");
}

#[test]
fn the_command_line_is_checked() {
    let suite = Suite::new("usage");
    for (args, said) in [
        (&["audit"][..], "takes one .dg file or one Cargo package"),
        (&["audit", "a.dg", "b.dg"], "takes one .dg file or one Cargo package"),
        (&["audit", "main.txt"], "is neither a .dg/.rs file nor a Cargo package"),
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

    assert_eq!(status(&text, "break_worker_drop_count"), "noticed", "{text}");
    assert_eq!(status(&text, "break_worker_drop_hint"), "undecided", "{text}");
}

/// The status that `--json` gives a break.
/// The break lets three counters run that never ran, through more states than the first look takes.
#[test]
fn a_break_that_the_first_look_leaves_open_is_decided_by_the_second() {
    let suite = Suite::new("second");
    let model = "shared go: u8 = 0;\nshared c: [u8; 3] = [0; 3];\nproc p[i in 0..3] {\n    let g = load go;\n    if g > 0 { for n in 0..60u8 { store c[i] = n; } }\n}\nexpect [] => pass;\n";
    let (_, text) = suite.audit(model, &["--json"]);
    assert_eq!(status(&text, "break_p_bound_g"), "unnoticed", "{text}");
    assert!(!text.contains("\"undecided\""), "{text}");
}

fn status(text: &str, id: &str) -> String {
    let found = text.split(&format!("\"id\":\"{id}\"")).nth(1).and_then(|t| t.split("\"status\":\"").nth(1)).and_then(|t| t.split('"').next());
    found.unwrap_or_else(|| panic!("{id} is not in {text}")).to_string()
}

/// A process publishes a value under a flag, and another reads it once the flag is up.
fn published(reader: &str) -> String {
    format!("shared data: u8 = 0;\nshared ready: bool = false;\nproc p {{ store data = 7; store ready = true; }}\nproc c {{\n    load ready until |r| r;\n    {reader}\n}}\ninvariant kept: data <= 7 && (!p[0].done() || data >= 7);\nexpect [] => pass;\n")
}

#[test]
fn a_value_that_is_read_and_never_used_shows_the_break() {
    let suite = Suite::new("publish");
    for reader in ["let d: u8 = load data;", "let d: u8 = load data;\n    label got;\n    let e: bool = load ready;"] {
        let model = published(reader);
        let (code, text) = suite.audit(&model, &["--json"]);
        assert_eq!(code, 2, "{text}");
        for id in ["break_p_reorder_data_ready", "break_c_nowait_ready", "break_c_reorder_ready_data"] {
            assert_eq!(status(&text, id), "unnoticed", "{id}: {text}");
        }
        assert!(text.contains("d = 0, which was only ever 7") && text.contains("reads `data` as 0, where it only ever was 7"), "{text}");
        let (_, text) = suite.audit(&model, &[]);
        let line = text.split("next: add `").nth(1).and_then(|t| t.split('`').next()).unwrap_or_else(|| panic!("{text}"));
        assert!(line.contains("d == 7"), "{line}");
        let place = text.split("next: add `").nth(1).and_then(|t| t.split("` before line ").nth(1)).filter(|_| line.starts_with("aux"));
        let closed = match place.and_then(|t| t.split_whitespace().next()).and_then(|n| n.parse::<usize>().ok()) {
            Some(n) => model.lines().enumerate().map(|(k, l)| if k + 1 == n { format!("{line}\n{l}\n") } else { format!("{l}\n") }).collect(),
            None => format!("{model}{line}\n"),
        };
        let (code, text) = suite.audit(&closed, &[]);
        assert_eq!(code, 0, "{line} leaves {text}");
    }
}

#[test]
fn every_kind_of_read_shows_the_break() {
    let suite = Suite::new("reads");
    let readers = [
        "let r: Result<u8, u8> = cas data: 9 => 8;",
        "let r: u8 = swap data = 7;",
        "let r: u8 = fetch data += 0;",
        "while (load data) > 9 { }",
        "if (load data) > 9 { label never; }",
    ];
    for reader in readers {
        let (code, text) = suite.audit(&published(reader), &["--json"]);
        assert_eq!(code, 2, "{reader}: {text}");
        assert_eq!(status(&text, "break_c_nowait_ready"), "unnoticed", "{reader}: {text}");
    }
    let locked = "struct Pair { a: u8, b: u8 }\nshared m: Mutex<Pair> = Pair { a: 0, b: 0 };\nshared go: bool = false;\nproc p { lock g = m { g.a = 1; } store go = true; }\nproc c { load go until |r| r; lock g = m { if g.a > 5 { g.b = 1; } } }\nexpect [] => pass;\n";
    let (_, text) = suite.audit(locked, &["--json"]);
    assert_eq!(status(&text, "break_c_nowait_go"), "unnoticed", "{text}");
    assert!(text.contains("finds `m.a` as 0, where it only ever was 1"), "{text}");
    let received = "#[derive(Clone, Copy)]\nenum Note { Is(u8) }\nshared x: u8 = 0;\nshared go: bool = false;\nproc w { store x = 1; store go = true; }\nproc p { load go until |g| g; send to c: Note::Is(load x); }\nproc c mailbox<Note> { receive { Note::Is(_) => {} } }\nexpect [] => pass;\n";
    let (_, text) = suite.audit(received, &["--json"]);
    assert_eq!(status(&text, "break_p_nowait_go"), "unnoticed", "{text}");
}

#[test]
fn a_failed_round_of_a_retry_loop_shows_nothing() {
    let suite = Suite::new("retry");
    let model = "shared x: u8 = 0;\nproc p { fetch x += 1; fetch x += 2; store x = 9; }\nproc c { loop { let r: u8 = load x; if r == 9 { break; } } }\ninvariant ends: !p[0].done() || x == 9;\nexpect [] => pass;\n";
    let (_, text) = suite.audit(model, &["--json"]);
    assert_eq!(status(&text, "break_p_drop_x"), "unread", "{text}");
    let stale = "shared x: u8 = 0;\nproc p { store x = 1; store x = 2; }\nproc c { loop { let r: u8 = load x; if r == 2 { break; } } }\ninvariant ends: !p[0].done() || x == 2;\nexpect [] => pass;\n";
    let (_, text) = suite.audit(stale, &["--json"]);
    assert_eq!(status(&text, "break_c_nowait_x"), "unnoticed", "{text}");
}

#[test]
fn what_no_process_reads_and_what_no_claim_can_notice_are_told_apart_and_are_not_strong() {
    let suite = Suite::new("unread");
    let model = "shared x: u8 = 0;\nshared y: u8 = 0;\nproc p { store x = 1; store y = 1; }\ninvariant ends: !p[0].done() || (x == 1 && y == 1);\nexpect [] => pass;\n";
    let (code, text) = suite.audit(model, &["--json"]);
    assert_eq!((code, status(&text, "break_p_reorder_x_y").as_str()), (2, "unread"), "{text}");
    let (_, text) = suite.audit(model, &[]);
    assert!(text.contains("no process reads it") && text.contains("1 unnoticed that no process reads") && text.contains("RESULT: WEAK"), "{text}");
    let (code, text) = suite.audit(&format!("{model}accept break_p_reorder_x_y: \"nobody reads either\";\n"), &[]);
    assert_eq!(code, 0, "{text}");

    let lossy = "#[derive(Clone, Copy)]\nenum Note { Hi }\nshared heard: bool = false;\nproc p { send to c: Note::Hi; }\nproc c mailbox<Note>(lossy) { receive { Note::Hi => { store heard = true; } else => {} } }\ninvariant kept: heard || !heard;\nexpect [] => pass;\n";
    let (code, text) = suite.audit(lossy, &["--json"]);
    assert_eq!((code, status(&text, "break_p_unsent_c").as_str()), (2, "fewer"), "{text}");
    assert!(text.contains("accept break_p_unsent_c"), "{text}");
}

#[test]
fn a_suggested_claim_never_takes_a_name_that_the_file_uses() {
    let suite = Suite::new("names");
    let (_, text) = suite.audit(&format!("{COUNTER}invariant suggested_1: count <= 2;\nexpect [] => pass;\n"), &[]);
    assert!(text.contains("add `invariant suggested_2: "), "{text}");
}

/// Adds the first line that an audit suggests, where it says to, and audits again.
fn closed(suite: &Suite, model: &str) -> (i32, String, String) {
    let (_, text) = suite.audit(model, &[]);
    let line = text.split("next: add `").nth(1).and_then(|t| t.split('`').next()).unwrap_or_else(|| panic!("{text}")).to_string();
    assert!(line.starts_with("invariant "), "{line}");
    let (code, text) = suite.audit(&format!("{model}{line}\n"), &[]);
    (code, line, text)
}

#[test]
fn two_processes_that_never_knew_this_together_show_the_break() {
    let suite = Suite::new("together");
    let twice = "shared x: u8 = 0;\nproc a[i in 0..2] { let r = cas x: 0 => 1; }\ninvariant n: x <= 1;\ninvariant e: !(a[0].done() && a[1].done()) || x == 1;\nexpect [] => pass;\n";
    let tickets = "shared next: u8 = 0;\nproc a[i in 0..2] { let t: u8 = fetch next += 1; }\ninvariant e: next <= 2;\nexpect [] => pass;\n";
    let slots = "shared head: u8 = 0;\nshared slot: [u8; 3] = [5, 6, 7];\nproc a[i in 0..2] {\n    let mut got: Option<u8> = None;\n    let h: u8 = load head;\n    let won = cas head: h => h + 1;\n    if won.is_ok() { got = Some(load slot[h as usize]); }\n}\nexpect [] => pass;\n";
    let leaders = "#[derive(Clone, Copy)]\nenum Role { Candidate, Leader, Follower }\nshared term: u8 = 0;\nproc a[i in 0..3] {\n    let mut role: Role = Role::Candidate;\n    if (cas term: 0 => i as u8 + 1).is_ok() { role = Role::Leader; } else { role = Role::Follower; }\n    label settled;\n}\nexpect [] => pass;\n";
    let cases = [
        (twice, "break_a_split_x", "a[0].r = Ok(0) and a[1].r = Ok(0), never seen together", "!(a[0].r.is_ok() && a[1].r.is_ok())"),
        (tickets, "break_a_split_next", "a[0].t = 0 and a[1].t = 0, never seen together", "a[0].t != a[1].t"),
        (slots, "break_a_split_head", "a[0].h = 0 and a[1].h = 0, never seen together", "a[0].got != a[1].got"),
        (leaders, "break_a_split_term", "role = Leader, never seen together", "i == j || !(matches!(a[i].role, Role::Leader) && matches!(a[j].role, Role::Leader))"),
    ];
    for (model, id, differs, claim) in cases {
        let (code, text) = suite.audit(model, &["--json"]);
        assert_eq!((code, status(&text, id).as_str()), (2, "unnoticed"), "{text}");
        assert!(text.contains(differs), "{differs} is not in {text}");
        let (_, line, text) = closed(&suite, model);
        assert!(line.contains(claim), "{line}");
        assert!(!text.contains(&format!("  {id} ")), "{line} leaves {text}");
    }
    let (code, _, text) = closed(&suite, twice);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn a_group_of_three_is_compared_as_a_whole() {
    let suite = Suite::new("three");
    let model = "shared turn: u8 = 0;\nproc a[i in 0..3] { let w: u8 = swap turn = 1; }\ninvariant ends: !a[0].done() || turn == 1;\ninvariant two: forall i in 0..3 { forall j in 0..3 { i == j || !a[i].done() || !a[j].done() || a[i].w + a[j].w >= 1 } };\ninvariant more: forall i in 0..3 { !a[i].done() || turn == 1 };\nexpect [] => pass;\n";
    let (_, text) = suite.audit(model, &["--json"]);
    assert_eq!(status(&text, "break_a_split_turn"), "noticed", "{text}");
    let lost = "shared turn: u8 = 0;\nproc a[i in 0..3] { let won: bool = (cas turn: 0 => 1).is_ok(); }\ninvariant one: forall i in 0..3 { forall j in 0..3 { i == j || !(a[i].won && a[j].won) } };\nproc b { cas turn: 5 => 1; }\nexpect [] => pass;\n";
    let (_, text) = suite.audit(lost, &["--json"]);
    assert_eq!(status(&text, "break_b_split_turn"), "same", "{text}");
    assert_eq!(status(&text, "break_b_unchecked_turn"), "unnoticed", "{text}");
    assert!(text.contains("!(a[1].won) && !(a[2].won)") && text.contains("a[0].won"), "{text}");
}

#[test]
fn processes_that_never_end_and_have_no_label_are_compared_too() {
    let suite = Suite::new("endless");
    let model = "shared m: u8 = 0;\nproc a[i in 0..2] daemon { loop { let t: u8 = swap m = 1; load m; if t == 0 { store m = 0; } } }\ninvariant n: m <= 1;\nexpect [] => pass;\n";
    let (code, text) = suite.audit(model, &["--json"]);
    assert_eq!((code, status(&text, "break_a_split_m").as_str()), (2, "unnoticed"), "{text}");
    assert!(text.contains("a[0].t = 0 and a[1].t = 0, never seen together"), "{text}");
}

#[test]
fn a_new_combination_of_positions_alone_shows_nothing() {
    let suite = Suite::new("positions");
    let model = "shared x: u8 = 0;\nshared y: u8 = 0;\nproc a { let one: u8 = 1; store x = 1; label half; store y = 1; label whole; }\nproc b { let two: u8 = 2; load y until |v| v == 1; label seen; }\ninvariant order: y <= x;\ninvariant waits: !b[0].at(seen) || y == 1;\ninvariant ends: !a[0].done() || (x == 1 && y == 1);\ninvariant late: !b[0].done() || y == 1;\ninvariant half: !a[0].at(half) || x == 1;\ninvariant whole: !a[0].at(whole) || y == 1;\nexpect [] => pass;\n";
    let (_, text) = suite.audit(model, &["--json"]);
    assert!(!text.contains("never seen together"), "{text}");
    let swapped = "shared x: u8 = 0;\nshared y: u8 = 0;\nproc a { let r: u8 = 3; load x; load y; label mid; }\nproc b { let q: u8 = 4; label mid; }\nexpect [] => pass;\n";
    let (code, text) = suite.audit(swapped, &["--json"]);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn half_a_step_inside_an_expression_keeps_its_answer() {
    let suite = Suite::new("half");
    let model = "shared x: u8 = 0;\naux wins: u8 = 0;\nproc a[i in 0..2] { if (cas x: 0 => 1).is_ok() { aux { wins += 1; } } }\ninvariant ends: !(a[0].done() && a[1].done()) || wins >= 1;\nexpect [] => pass;\n";
    let (_, text) = suite.audit(model, &["--json"]);
    assert_eq!(status(&text, "break_a_split_x"), "unnoticed", "{text}");
    assert!(text.contains("wins = 2"), "{text}");
}

const CLAMP: &str = "param A: u64 = 0;\nshared t: bool = false;\nproc p { store t = true; }\n\
fn clamp(a: u64) -> u64 { if a > 10 { 10 } else { a } }\nfn unused(a: u64) -> bool { a == 3 }\n\
invariant bounded: clamp(A) <= 10;\ninvariant exact: A > 10 || clamp(A) == A;\n\
// equivalent: clamp@1:32:>->>= at 10 both sides give 10\n";

/// Each mutant of a named function is proved where it stands, and only for the claims that call it.
#[test]
fn each_mutant_of_a_function_is_killed_survives_or_is_reached_by_no_claim() {
    if !start::live_z3() {
        return;
    }
    let suite = Suite::new("mutate");
    let (code, text) = suite.audit(CLAMP, &["--mutate", "clamp,unused", "--json"]);
    assert_eq!(code, 2, "{text}");
    let outcome = |site: &str| {
        let at = text.find(&format!("\"site\":\"{site}\"")).unwrap_or_else(|| panic!("no {site} in {text}"));
        text[at..].split("\"outcome\":\"").nth(1).and_then(|o| o.split('"').next()).unwrap().to_owned()
    };
    let want = [
        ("clamp@1:32:>->>=", "equivalent"),
        ("clamp@1:32:>->!=", "killed"),
        ("clamp@1:34:10->11", "killed"),
        ("clamp@1:34:10->9", "survived"),
        ("clamp@1:39:10->11", "killed"),
        ("clamp@1:39:10->9", "survived"),
        ("unused@1:31:==->!=", "unreached"),
        ("unused@1:34:3->2", "unreached"),
    ];
    for (site, expected) in want {
        assert_eq!(outcome(site), expected, "{site} in {text}");
    }
    assert!(text.contains("\"totals\":{\"killed\":3,\"survived\":2,\"equivalent\":1,\"undecided\":0,\"invalid\":0,\"unreached\":3}"), "{text}");
}

#[test]
fn a_program_that_never_ends_and_loses_a_value_is_not_strong() {
    let suite = Suite::new("takes");
    let toggle = "shared t: u8 = 0;\nproc a[i in 0..2] { loop { let mine: u8 = fetch t ^= 1; } }\nexpect [] => pass;\n";
    let (code, text) = suite.audit(toggle, &["--json"]);
    assert_eq!((code, status(&text, "break_a_drop_t").as_str()), (2, "unnoticed"), "{text}");
    let line = "property suggested_1: always eventually t == 1;";
    assert!(text.contains(line), "{text}");
    let (code, text) = suite.audit(&format!("{toggle}{line}\n"), &[]);
    assert_eq!(code, 0, "{text}");

    let maybe = "shared t: u8 = 0;\nproc a { loop { load t; if (choose(0..2)) == 1 { store t = 1; } else { store t = 0; } } }\nexpect [] => pass;\n";
    let (code, text) = suite.audit(maybe, &["--json"]);
    assert_eq!((code, status(&text, "break_a_drop_t").as_str()), (2, "fewer"), "{text}");
    assert!(text.contains("`t` is never 1, which it could be before"), "{text}");
    assert_eq!(status(&text, "break_a_drop_t_2"), "fewer", "{text}");
    assert!(text.contains("where `t == 0` is out of reach for good"), "{text}");
}

#[test]
fn a_break_that_leaves_a_loop_of_choices_is_undecided_soon() {
    let suite = Suite::new("choices");
    let model = "shared t: u8 = 0;\nproc a { loop { if (choose(0..2)) == 1 { store t = 1; } else { store t = 0; } } }\nexpect [] => pass;\n";
    let (code, text) = suite.audit(model, &["--json"]);
    assert_eq!((code, status(&text, "break_a_drop_t").as_str()), (2, "undecided"), "{text}");
    assert!(text.contains("one step has too many outcomes"), "{text}");
}

#[test]
fn three_of_many_processes_that_never_knew_this_together_show_the_break() {
    let suite = Suite::new("threes");
    let model = "shared used: u8 = 0;\nshared lost: bool = false;\nshared moved: bool = false;\nproc a[i in 0..3] {\n    let mut won: bool = false;\n    loop {\n        let u: u8 = load used;\n        if u >= 2 { break; }\n        if (cas used: u => u + 1).is_ok() { won = true; break; }\n    }\n    if !won { store lost = true; load moved until |m| m; }\n    label over;\n}\nproc b daemon { load lost until |l| l; store moved = true; }\nproc c daemon { loop { load lost; } }\nexpect [] => pass;\n";
    let (code, text) = suite.audit(model, &["--json"]);
    assert_eq!((code, status(&text, "break_a_split_used").as_str()), (2, "unnoticed"), "{text}");
    for k in 0..3 {
        assert!(text.contains(&format!("a[{k}].won = true")), "{text}");
    }
}

/// The model with the operation at the start of `line` made `relaxed`.
fn relaxed(model: &str, line: usize) -> String {
    let weaken = |text: &str| {
        let word = ["load", "store", "fetch", "cas", "swap"].into_iter().filter_map(|w| Some((text.find(&format!("{w} ")).or(text.find(&format!("{w}@")))?, w))).min().unwrap().1;
        let (before, after) = text.split_once(word).unwrap();
        let after = after.strip_prefix('@').map_or(after, |rest| rest.split_once(' ').map_or("", |(_, rest)| rest));
        format!("{before}{word}@relaxed {}", after.trim_start())
    };
    model.lines().enumerate().map(|(k, text)| if k + 1 == line { weaken(text) } else { text.to_string() } + "\n").collect()
}

#[test]
fn a_weaker_ordering_is_refused_exactly_where_the_checker_refuses_it() {
    let suite = Suite::new("relaxed");
    let handoff = "shared data: u8 = 0;\nshared ready: bool = false;\nshared tries: u8 = 0;\nshared m: Mutex<u8> = 0;\nshared inside: u8 = 0;\nproc p {\n    store data = 1;\n    store ready = true;\n    lock g = m {\n        store inside = 1;\n        *g += 1;\n    }\n}\nproc q {\n    load ready until |r| r;\n    let v = load data;\n    aux { assert!(v == 1); }\n    lock g = m {\n        let i = load inside;\n        *g += i;\n    }\n    cas tries: 0 => 1;\n    fetch tries += 1;\n}\nexpect [] => pass;\n";
    let array = "shared slot: [u8; 2] = [0; 2];\nshared turn: u8 = 0;\nproc w[i in 0..2] {\n    store slot[i] = 1;\n    cas turn: 0 => i as u8 + 1;\n    let mine = load slot[i];\n    aux { assert!(mine == 1); }\n}\nexpect [] => pass;\n";
    let mut answers = Vec::new();
    for model in [handoff, array] {
        let (_, text) = suite.audit(model, &["--json"]);
        for part in text.split("{\"id\":\"").filter(|part| part.contains("becomes `relaxed`")) {
            let id = part.split('"').next().unwrap();
            let line: usize = part.split("\"line\":").nth(1).unwrap().split(',').next().unwrap().parse().unwrap();
            let answer = status(&text, id);
            std::fs::write(suite.0.join("weak.dg"), relaxed(model, line)).unwrap();
            let (code, said) = suite.run(&["check", "weak.dg"]);
            let expected = if answer == "refused" { 3 } else { 0 };
            assert_eq!(code, expected, "{id} is {answer}, but a check says {said}");
            answers.push(answer);
        }
    }
    assert_eq!((answers.iter().filter(|a| *a == "refused").count(), answers.len()), (3, 11), "{answers:?}");
}

#[test]
fn every_gap_gets_a_line_that_closes_it() {
    let suite = Suite::new("lines");
    let coded = "shared slot: Mutex<Option<(u8, u8)>> = None;\nproc p {\n    lock s = slot { *s = Some((1, 2)); }\n    lock s = slot { *s = Some((1, 3)); }\n}\nproc q[i in 0..2] {\n    lock s = slot { if let Some((_, b)) = *s { *s = Some((2, b)); } }\n}\nexpect [] => pass;\n";
    let served = "enum Msg { Set(u8), Add(u8) }\nshared x: u8 = 0;\nproc server daemon mailbox<Msg> {\n    loop {\n        receive {\n            Msg::Set(v) => { store x = v; }\n            Msg::Add(v) => { let mut old = load x; old += v; store x = old; }\n        }\n    }\n}\nproc client {\n    send to server: Msg::Set(2);\n    send to server: Msg::Add(1);\n}\nexpect [] => pass;\n";
    let patient = "shared go: bool = false;\nshared seen: u8 = 0;\nproc p {\n    let mut tries: u8 = 0;\n    let mut quit = false;\n    while tries < 2 && !quit {\n        if load go { quit = true; } else { tries += 1; }\n    }\n    fetch seen += 1;\n}\nproc q { store go = true; }\nexpect [] => pass;\n";
    for model in [coded, served, patient] {
        let (code, text) = suite.audit(model, &["--json"]);
        assert_eq!(code, 2, "{text}");
        let gaps: Vec<&str> = text.split("{\"id\":\"").filter(|part| part.contains("\"status\":\"unnoticed\"") || part.contains("\"status\":\"unread\"")).collect();
        assert!(!gaps.is_empty(), "{text}");
        for gap in gaps {
            assert!(!gap.contains("\"claim\":null"), "no line closes {gap}");
        }
    }
}

/// A model whose states are large: the memory bound, not `--max-states`, decides how many an audit
/// keeps, and `--memory-mb` moves it.
#[test]
fn the_memory_of_an_audit_is_set_by_memory_mb_and_named_when_it_cuts() {
    let suite = Suite::new("memory");
    let model = "shared big: [u64; 512] = [0; 512];\nshared count: u64 = 0;\nproc worker[i in 0..2] {\n    for k in 0u64..20 { fetch count += 1; }\n    store big[i] = 1;\n}\ninvariant exact: !(forall p in worker { p.done() }) || count == 40;\nexpect [] => pass;\n";
    let (code, text) = suite.audit(model, &["--memory-mb", "1", "--max-states", "3000000"]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("more states than the audit's memory bound allows (") && text.contains("bytes fill its 768 KB; --memory-mb sets it)"), "{text}");
    assert!(text.contains("--memory-mb 4`"), "the next step names the flag: {text}");
    assert!(text.contains(" states, set by --memory-mb, below the 3000000 that --max-states asks for: states of "), "the header names what sets the budget: {text}");
    let (_, text) = suite.audit(model, &["--memory-mb", "64"]);
    assert!(!text.contains("Undecided") && text.contains(" 0 undecided,"), "{text}");
    let (code, text) = suite.run(&["audit", "m.dg", "--memory-mb", "none"]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("--memory-mb takes a positive integer"), "{text}");
}

/// `--max-states` sets how many states an audit keeps when it is the smaller bound, and the
/// header and the JSON say so, with the number.
#[test]
fn the_states_of_an_audit_are_set_by_max_states_when_it_is_the_smaller_bound() {
    let suite = Suite::new("max-states");
    let model = "shared count: u64 = 0;\nproc worker[i in 0..2] {\n    for k in 0u64..20 { fetch count += 1; }\n}\ninvariant exact: !(forall p in worker { p.done() }) || count == 40;\nexpect [] => pass;\n";
    let (code, text) = suite.audit(model, &["--max-states", "50", "--memory-mb", "64"]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("state budget: 50 states, set by --max-states"), "{text}");
    let (_, json) = suite.audit(model, &["--max-states", "50", "--json"]);
    assert!(json.contains(r#""budget":{"states":50,"set_by":"max-states""#), "{json}");
    let (_, text) = suite.audit(model, &[]);
    assert!(text.contains("state budget: 400000 states, the default bound; --max-states sets it"), "{text}");
}

/// A model that takes items from another `.dg` file with `use` has them written in, so the local
/// checker audits it, as it checks it.
#[test]
fn a_model_that_uses_another_dg_file_is_audited_by_the_local_checker() {
    let suite = Suite::new("uses");
    std::fs::write(suite.0.join("limits.dg"), "pub const TIMES: u64 = 2;\n").unwrap();
    let model = format!("use limits::{{TIMES}};\n{}", COUNTER.replace("fetch count += 1;", "for k in 0..TIMES { fetch count += 1; }"));
    let (code, text) = suite.audit(&format!("{model}invariant exact: !(forall p in worker {{ p.done() }}) || count == 4;\nexpect [] => pass;\n"), &[]);
    assert!(!text.contains("calls code outside its file"), "{text}");
    assert_eq!(code, 0, "{text}");
}

/// Danger's own `fresh!` is written in before the file is read, so a model that uses it stays in its
/// file and the local checker audits it, as it does the same model without the pool.
#[test]
fn a_model_that_takes_from_a_fresh_pool_is_audited_like_one_that_does_not() {
    let suite = Suite::new("fresh");
    let with = "spec S {\n    var a: u64 = 0;\n    var b: u64 = 0;\n    fresh K: u64 in b;\n    action t() when a == 0 { a = fresh!(K, 1); }\n    invariant i: a < 2;\n}\nexpect [] spec S => pass;\n";
    let (code, text) = suite.audit(with, &[]);
    assert!(!text.contains("calls code outside its file"), "{text}");
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("RESULT: NOTHING TO BREAK"), "{text}");
    let without = "spec S {\n    var a: u64 = 0;\n    var b: u64 = 0;\n    action t() when a == 0 { a = 1; }\n    invariant i: a < 2;\n}\nexpect [] spec S => pass;\n";
    let (code, again) = suite.audit(without, &[]);
    assert_eq!(code, 2, "{again}");
    assert!(again.contains("RESULT: NOTHING TO BREAK"), "{again}");
}

/// An audit breaks the statements of processes. A model that is a spec alone has none, and no break
/// is not a strong claim: it says so, never STRONG, and `danger test` says the claims are not audited.
#[test]
fn a_spec_alone_has_nothing_to_break_and_is_never_called_strong() {
    let suite = Suite::new("spec-only");
    let spec = "variant big;\nspec S {\n    var a: u64 = 0;\n    action t() when a < 3 { a = a + 1; }\n    action u() when big && a == 3 { a = 9; }\n    invariant i: a < 5;\n}\nexpect [] spec S => pass;\nexpect [big] spec S => violates i;\n";
    let (code, text) = suite.audit(spec, &["--json"]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains(r#""outcome":"nothing_to_break""#) && !text.contains("no `expect` line runs this variant"), "{text}");
    let (code, text) = suite.run(&["test", "m.dg"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("claims not audited: the model is a `spec` alone"), "{text}");
}
