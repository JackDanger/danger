use std::path::Path;
use std::process::Command;

use super::*;

fn source(dir: &Path, name: &str, text: &str) -> Source {
    let file = dir.join(format!("{name}.dg"));
    std::fs::write(&file, text).unwrap();
    Source::load(&file).unwrap()
}

/// A directory of its own for each run of each test: tests run in parallel, and two may use the
/// same name.
struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Self {
        static MADE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let number = MADE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("danger-audit-{name}-{}-{number}", std::process::id()));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn breaks_of(text: &str) -> Vec<String> {
    let dir = Dir::new("breaks");
    let source = source(&dir.0, "m", text);
    let mut audit = Audit::default();
    lowered(&source, &mut audit, &[]).unwrap();
    audit.findings.into_iter().map(|f| f.made.id).collect()
}

fn remarks_of(text: &str) -> Vec<(String, u32)> {
    let program = crate::parser::parse(lexer::lex(text).unwrap()).unwrap();
    remarks(&program).into_iter().map(|r| (r.id, r.line)).collect()
}

/// What the ordinary checker, exploring one broken program from its start, says about it.
fn verdict_of(binary: &Path, number: usize) -> &'static str {
    let output = Command::new(binary).args(["--no-symmetry", "--fine"]).env("DANGER_BREAK", number.to_string()).output().unwrap();
    match output.status.code() {
        Some(0) => "pass",
        Some(1) => "fail",
        Some(3) => "refused",
        Some(2) if String::from_utf8_lossy(&output.stdout).contains("RESULT: VACUOUS") => "refused",
        Some(2) if String::from_utf8_lossy(&output.stdout).contains("local step limit reached") => "refused",
        code => panic!("break {number} ended with {code:?}: {}", String::from_utf8_lossy(&output.stdout)),
    }
}

/// Holds every answer of an audit against an ordinary check of the same broken program.
fn agrees(name: &str, text: &str) -> Vec<Finding> {
    let dir = Dir::new(name);
    let source = source(&dir.0, name, text);
    let request = Request { file: source.file.clone(), ..Request::default() };
    let audit = audit(&source, &request).unwrap();
    assert!(audit.stopped.is_none(), "{name}: {:?}", audit.stopped);

    let mut again = Audit { variants: audit.variants.clone(), model: audit.model.clone(), ..Audit::default() };
    let text = lowered(&source, &mut again, &[]).unwrap();
    interpreted(name, &text, &compiled(&source, &audit.variants, &text, Build::Quick).unwrap(), &audit.variants, &[&["--quick", "--no-suggest"], &["--max-states", "20000", "--no-suggest"]]);
    let text = text
        .replace(
            "danger_rt::audit::broken(number)",
            "{ static ON: std::sync::OnceLock<u32> = std::sync::OnceLock::new(); number == *ON.get_or_init(|| std::env::var(\"DANGER_BREAK\").unwrap().parse().unwrap()) }",
        )
        .replace("danger_rt::audit::turned(number)", "__danger_broken(number)")
        .replace("__audit::<__TheModel>();", &format!("__check::<__TheModel>(\"{name}\", danger_rt::Options::from_args())"));
    let dir = source.crate_dir.join("ordinary");
    std::fs::create_dir_all(&dir).unwrap();
    let ordinary = Source::load(&source.file).map(|s| Source { crate_dir: dir, stem: format!("{name}_ordinary"), ..s }).unwrap();
    let binary = compiled(&ordinary, &audit.variants, &text, Build::Quick).unwrap();
    assert_eq!(verdict_of(&binary, 0), "pass");
    for finding in &audit.findings {
        let number = again.findings.iter().position(|f| f.made.id == finding.made.id).unwrap() + 1;
        let expected: &[&str] = match finding.status {
            Status::Noticed => &["fail", "refused"],
            Status::Refused => &["refused", "fail", "pass"],
            Status::Same | Status::Fewer | Status::Unreceived | Status::Unread | Status::Unnoticed | Status::Untested | Status::Unreached => &["pass"],
            Status::Undecided => continue,
        };
        let verdict = verdict_of(&binary, number);
        assert!(expected.contains(&verdict), "{name}: {} is {:?} ({}), but a check says {verdict}", finding.made.id, finding.status, finding.detail);
    }
    audit.findings
}

/// Holds what the interpreter says of a checker against what the compiled one says, line by line.
fn interpreted(name: &str, checker: &str, binary: &Path, variants: &[String], runs: &[&[&str]]) {
    for options in runs {
        let output = Command::new(binary).args(*options).output().unwrap();
        let compiled = String::from_utf8(output.stdout).unwrap();
        let said = crate::interpret::answers(checker, variants, options).unwrap_or_else(|why| panic!("{name}: the interpreter gave up: {why}"));
        // The size of a state is the interpreter's own, so the line that gives it differs.
        let facts = |text: &str| text.lines().filter(|l| !l.starts_with("bound\t")).map(str::to_string).collect::<Vec<_>>();
        let (said, compiled) = (facts(&said), facts(&compiled));
        for (k, (ours, theirs)) in said.iter().zip(&compiled).enumerate() {
            assert_eq!(ours, theirs, "{name} {options:?}, line {k}");
        }
        assert_eq!(said.len(), compiled.len(), "{name} {options:?}");
    }
}

fn example(name: &str) -> String {
    std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples").join(name)).unwrap()
}

/// Builds a checker for every example, so only for a change of the interpreter or of the generated code.
#[test]
#[ignore = "takes a minute"]
fn the_interpreter_agrees_with_every_example() {
    let dir = Dir::new("interpreted");
    let mut compared = 0;
    for entry in std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples")).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_stem().unwrap().to_string_lossy().into_owned();
        if path.extension().is_none_or(|e| e != "dg") {
            continue;
        }
        let source = source(&dir.0, &name, &std::fs::read_to_string(&path).unwrap());
        if source.program.unwinds || passes(&source.program).is_none() {
            continue;
        }
        let (variants, model) = case(&source).unwrap();
        let mut audit = Audit { variants, model, ..Audit::default() };
        let Ok(text) = lowered(&source, &mut audit, &[]) else { continue };
        if let Err(why) = crate::interpret::answers(&text, &audit.variants, &["--quick", "--no-suggest"]) {
            println!("{name}: {why}");
            continue;
        }
        let binary = compiled(&source, &audit.variants, &text, Build::Quick).unwrap();
        interpreted(&name, &text, &binary, &audit.variants, &[&["--quick", "--no-suggest"]]);
        compared += 1;
    }
    assert!(compared > 10, "only {compared} examples");
}

#[test]
fn an_audit_agrees_with_a_check_of_every_broken_program() {
    for name in ["peterson", "stale_generation", "s3_cleanup", "alternating_bit"] {
        agrees(name, &example(&format!("{name}.dg")));
    }
}

/// Writes every broken program out, and holds a check of that file against the audit's own answer.
fn written_agrees(name: &str, text: &str) -> usize {
    let dir = Dir::new("written");
    let whole = source(&dir.0, name, text);
    let quick = |source: &Source| audit(source, &Request { file: source.file.clone(), quick: true, ..Request::default() });
    let found = quick(&whole).unwrap();
    assert!(found.stopped.is_none(), "{name}: {:?}", found.stopped);
    let mut program = helpers::with_sources(&whole.program, &whole.file).unwrap().for_search();
    program.apply_model(found.model.as_deref()).unwrap();
    let (symbols, mut infos) = sema::analyze(&program).unwrap();
    let broken = breaks::all(&program, &symbols, &mut infos, &found.variants, true);
    let writer = written::Writer { text: &whole.text, broken: &broken, symbols: &symbols };
    let mut compared = 0;
    for (k, made) in broken.breaks.iter().enumerate() {
        let finding = found.findings.iter().find(|f| f.made.id == made.id).unwrap();
        let apart = ["_held_", "_unlocked_", "_stale_", "_short_"].iter().any(|kind| made.id.contains(kind));
        if apart || matches!(finding.status, Status::Undecided | Status::Refused) {
            continue;
        }
        let text = writer.file(k + 1).unwrap_or_else(|| panic!("{name}: {} cannot be written out", made.id));
        let one = quick(&source(&dir.0, &format!("{name}_{k}"), &text)).unwrap_or_else(|why| panic!("{name}: {}: {why}\n{text}", made.id));
        let failed = one.stopped.as_ref().is_some_and(|(how, _, _)| how == "broken");
        assert_eq!(failed, finding.status == Status::Noticed, "{name}: {} is {:?}, but its file is {:?}\n{text}", made.id, finding.status, one.stopped);
        compared += 1;
    }
    compared
}

#[test]
fn a_broken_program_that_is_written_out_does_what_the_audit_says() {
    let mut compared = 0;
    for name in ["peterson", "stale_generation", "alternating_bit"] {
        compared += written_agrees(name, &example(&format!("{name}.dg")));
    }
    compared += written_agrees("locked", LOCKED) + written_agrees("decisions", DECISIONS);
    assert!(compared > 40, "only {compared} breaks");
}

const LOCKED: &str = "
shared m: Mutex<u8> = 0;
shared ready: u8 = 0;
proc worker[i in 0..2] {
    lock g = m { let old: u8 = *g; *g = old + 1; }
    fetch ready += 1;
}
proc last {
    let r = load ready until |r| r == 2;
    lock g = m until *g == 2 { aux { assert!(r == 2); } }
    label finished;
}
expect [] => pass;
";

#[test]
fn an_audit_agrees_with_a_check_about_locks_waits_and_progress() {
    let found = agrees("locked", &format!("{LOCKED}\nproperty ends: always eventually last[0].done();\n"));
    let status = |id: &str| found.iter().find(|f| f.made.id == id).unwrap_or_else(|| panic!("{id}: {found:?}")).status.clone();
    assert_eq!(status("break_worker_split_ready"), Status::Noticed);
    assert_eq!(status("break_worker_held_m"), Status::Noticed);
    assert_eq!(status("break_last_nowait_ready"), Status::Noticed);
}

/// Every run still gets there when the `fetch` takes two steps, so only their count can tell.
#[test]
fn an_audit_agrees_with_a_check_about_bounds_on_steps() {
    let program = "shared a: u8 = 0;\nshared open: u8 = 0;\nproc p { store open = 1; fetch a += 2; }\nproc q { let o = load open; if o == 0 { load open; } }\nexpect [] => pass;\n";
    let slack = agrees("slack", &format!("{program}property soon: eventually a == 2;\n"));
    let tight = agrees("tight", &format!("{program}property soon: eventually a == 2 within 6;\n"));
    let noticed = |found: &[Finding]| found.iter().filter(|f| f.status == Status::Noticed).map(|f| f.made.id.clone()).collect::<Vec<_>>();
    let only: Vec<String> = noticed(&tight).into_iter().filter(|id| !noticed(&slack).contains(id)).collect();
    assert_eq!(only, ["break_p_split_a"], "{tight:?}");
}

#[test]
fn an_audit_agrees_with_a_check_about_programs_that_never_end() {
    let toggle = "shared t: u8 = 0;\nshared u: u8 = 0;\nproc a[i in 0..2] { loop { let mine: u8 = fetch t ^= 1; } }\nproc b { loop { store u = 1; } }\nproc c { loop { load t; if (choose(0..2)) == 1 { store u = 1; } else { store u = 0; } } }\nexpect [] => pass;\n";
    let found = agrees("toggle", toggle);
    let of = |id: &str| found.iter().find(|f| f.made.id == id).unwrap_or_else(|| panic!("{id}: {found:?}"));
    assert_eq!(of("break_a_drop_t").status, Status::Unnoticed);
    assert_eq!(of("break_b_drop_u").status, Status::Refused);
    let noticed = agrees("toggled", &format!("{toggle}property turns: always eventually t == 1;\n"));
    assert!(noticed.iter().any(|f| f.made.id == "break_a_drop_t" && f.status == Status::Noticed), "{noticed:?}");
}

#[test]
fn an_audit_agrees_with_a_check_about_nested_locks() {
    let nested = "shared a: Mutex<u8> = 0;\nshared b: Mutex<u8> = 0;\nproc p { lock x = a { lock y = b { *x += 1; *y += 1; } } }\nproc q { lock x = a { *x += 1; } }\nproc r { lock y = b { *y += 1; } }\nexpect [] => pass;\n";
    let status = |found: &[Finding], id: &str| found.iter().find(|f| f.made.id == id).unwrap_or_else(|| panic!("{id}: {found:?}")).status.clone();
    let found = agrees("nested", nested);
    assert_eq!(status(&found, "break_p_unlocked_a"), Status::Same);
    assert_eq!(status(&found, "break_p_stale_a"), Status::Unnoticed);
    assert_eq!(status(&found, "break_p_unlocked_b"), Status::Unnoticed);
    let ends = "p[0].done() && q[0].done() && r[0].done()";
    let found = agrees("nested_told", &format!("{nested}invariant both: !({ends}) || *a == 2 && *b == 2;\n"));
    assert_eq!(status(&found, "break_p_stale_a"), Status::Noticed);
    assert_eq!(status(&found, "break_p_unlocked_b"), Status::Noticed);
}

#[test]
fn what_a_block_kept_is_no_difference_once_it_has_ended() {
    let walk = |after: &str| format!("shared m: Mutex<u8> = 0;\nshared x: u8 = 0;\nproc p {{ lock g = m {{ if *g != 0 {{ for k in 0..2u8 {{ if *g == k + 1 {{ store x = k; }} }} }} }} {after} store x = 0; }}\nproc q {{ load x; }}\nexpect [] => pass;\n");
    let status = |text: &str| agrees("walk", text).into_iter().find(|f| f.made.id == "break_p_unguarded_m_2").unwrap().status;
    assert_eq!(status(&walk("")), Status::Same);
    assert_ne!(status(&format!("{}invariant early: p[0].k <= 2;\n", walk(""))), Status::Same);
}

const DECISIONS: &str = "
#[derive(Clone, Copy)]
enum Note { Hi(u8), Bye }
shared x: u8 = 0;
shared y: u8 = 0;
shared m: Mutex<u8> = 0;
proc a {
    store x = 1;
    let r: u8 = load y;
    if r == 1 && r <= 1 { store y = 2; }
    send to b: Note::Hi(r);
    lock g = m until *g >= 1 { *g += 1; }
    aux { assert!(r <= 1, \"small\"); }
}
proc b mailbox<Note> {
    lock g = m { *g = 1; }
    receive {
        Note::Hi(n) => {
            let k: u8 = n;
            match k { 0 => { store x = 5; } 1 => {} _ => { store x = 7; } }
        }
        Note::Bye => {}
    }
}
invariant top: x <= 7 && (y != 3 || *m >= 1);
transition grows: x >= old.x || y == 0;
expect [] => pass;
";

#[test]
fn an_audit_agrees_with_a_check_about_decisions_and_claims() {
    let found = agrees("decisions", DECISIONS);
    let status = |id: &str| found.iter().find(|f| f.made.id == id).unwrap_or_else(|| panic!("{id}: {found:?}")).status.clone();
    for (id, expected) in [
        ("break_a_equal_r", Status::Unnoticed),
        ("break_a_either_r", Status::Unnoticed),
        ("break_b_arm_Hi", Status::Unnoticed),
        ("break_top_turned_x", Status::Noticed),
        ("break_top_turned_y", Status::Noticed),
        ("break_top_turned_m", Status::Untested),
        ("break_a_turned_r", Status::Noticed),
    ] {
        assert_eq!(status(id), expected, "{id}");
    }
}

#[test]
fn every_kind_of_break_is_made_where_the_program_allows_it() {
    let made = breaks_of(LOCKED);
    for id in ["break_worker_unlocked_m", "break_worker_held_m", "break_worker_split_ready", "break_worker_drop_ready", "break_last_nowait_ready", "break_last_nowait_m"] {
        assert!(made.iter().any(|m| m == id), "{id} is not in {made:?}");
    }
    let made = breaks_of(
        "shared a: u8 = 0; shared b: u8 = 0;\nproc p { store a = 1; store b = 1; cas a: 1 => 2; for i in 0..3u8 { fetch a += i; } }\nproc q { if load b == 1 { store b = 2; } }\nexpect [] => pass;",
    );
    for kind in ["_reorder_", "_drop_", "_unchecked_", "_split_", "_short_"] {
        assert!(made.iter().any(|m| m.contains(kind)), "{kind} is not in {made:?}");
    }
}

#[test]
fn a_comparison_beside_bit_operations_is_turned_as_a_whole() {
    let found = agrees("bits", "shared a: u8 = 1;\nshared b: u8 = 2;\nproc p { store a = 3; let v = load a; if v | 4 == 7 { store b = 1; } }\ninvariant some: a | b == 3 && [a, b].iter().all(|x| x | 0 != 0);\nexpect [] => pass;\n");
    let status = |id: &str| found.iter().find(|f| f.made.id == id).unwrap_or_else(|| panic!("{id}: {found:?}")).status.clone();
    assert_eq!(status("break_p_equal_v"), Status::Unnoticed);
    assert_eq!(status("break_some_turned_a"), Status::Noticed);
}

#[test]
fn a_break_keeps_its_name_when_lines_move() {
    assert_eq!(breaks_of(LOCKED), breaks_of(&format!("\n\n\n{LOCKED}")));
}

#[test]
fn a_claim_that_no_process_can_change_is_reported_and_one_it_can_is_not() {
    let model = "param N: u8 = 3;\nshared x: u8 = 0;\nshared y: u8 = 0;\nproc p { store x = 1; let v = load y; aux { assert!(v == 0); } }\n";
    let text = format!("{model}invariant fixed: N == 3;\ninvariant unwritten: y == 0;\ninvariant unsigned: x >= 0;\ninvariant good: x <= 1;\ninvariant ends: p[0].done() || x <= 1;\nexpect [] => pass;");
    assert_eq!(remarks_of(&text), [("fixed".to_string(), 5), ("unwritten".to_string(), 6), ("unsigned".to_string(), 7)]);
}

#[test]
fn a_variant_that_no_expectation_runs_is_reported() {
    let text = "variant tried;\nvariant untried;\nshared x: u8 = 0;\nproc p { store x = if tried { 2 } else if untried { 3 } else { 1 }; }\ninvariant small: x < 2;\nexpect [] => pass;\nexpect [tried] => violates small;";
    assert_eq!(remarks_of(text), [("untried".to_string(), 2)]);
}

#[test]
fn lemma_ablation_separates_load_bearing_from_redundant_lemmas() {
    let dir = Dir::new("lemma_ablation");
    let model = r#"
shared y: u8 = 0;

lemma y_even: (y & 1) == 0;
lemma y_redundant: y <= 255;
invariant y_bounded: y <= 254;

proc bounded {
    loop {
        if load y >= 250 { break; }
        fetch y += 2;
    }
}

expect [] => pass;
"#;
    let src = source(&dir.0, "lemma_ablation", model);
    let results = lemmas::ablate(&src, &[], None);
    assert_eq!(results.len(), 2, "{results:?}");

    let even = results.iter().find(|r| r.name == "y_even").expect("y_even result");
    assert_eq!(even.status, lemmas::LemmaStatus::LoadBearing, "{even:?}");
    assert!(even.dependents.iter().any(|d| d == "y_bounded"), "{even:?}");

    let redundant = results.iter().find(|r| r.name == "y_redundant").expect("y_redundant result");
    assert_eq!(redundant.status, lemmas::LemmaStatus::Redundant, "{redundant:?}");
    assert!(redundant.dependents.is_empty(), "{redundant:?}");
}

#[test]
fn spec_lemma_ablation_separates_load_bearing_from_redundant_lemmas() {
    let dir = Dir::new("spec_lemma_ablation");
    let model = r#"
spec EvenCounter {
    var y: u8 = 0;

    action inc() when y < 254 {
        y += 2;
    }

    lemma y_even: (y & 1) == 0;
    lemma y_redundant: y <= 255;
    invariant y_bounded: y <= 254;
}
"#;
    let src = source(&dir.0, "spec_lemma_ablation", model);
    assert!(lemmas::has_lemmas(&src.program));
    let results = lemmas::ablate(&src, &[], None);
    assert_eq!(results.len(), 2, "{results:?}");

    let even = results.iter().find(|r| r.name == "EvenCounter.y_even").expect("EvenCounter.y_even result");
    assert_eq!(even.status, lemmas::LemmaStatus::LoadBearing, "{even:?}");
    assert!(even.dependents.iter().any(|d| d == "EvenCounter.y_bounded"), "{even:?}");

    let redundant = results.iter().find(|r| r.name == "EvenCounter.y_redundant").expect("EvenCounter.y_redundant result");
    assert_eq!(redundant.status, lemmas::LemmaStatus::Redundant, "{redundant:?}");
    assert!(redundant.dependents.is_empty(), "{redundant:?}");
}

#[test]
fn lemma_ablation_returns_empty_for_models_without_lemmas() {
    let dir = Dir::new("no_lemmas");
    let model = "shared x: u8 = 0;\nproc p { store x = 1; }\ninvariant small: x <= 1;\nexpect [] => pass;\n";
    let src = source(&dir.0, "no_lemmas", model);
    assert!(lemmas::ablate(&src, &[], None).is_empty());
}

/// Slow, so it runs only when asked: `DANGER_AUDIT_FILES="a.dg b.dg" cargo test -- --ignored`.
#[test]
#[ignore = "checks one program for each break of each file named in DANGER_AUDIT_FILES"]
fn an_audit_agrees_with_a_check_of_each_named_file() {
    for file in std::env::var("DANGER_AUDIT_FILES").unwrap_or_default().split_whitespace() {
        let name = Path::new(file).file_stem().unwrap().to_str().unwrap();
        let found = agrees(name, &std::fs::read_to_string(file).unwrap());
        println!("{name}: {} breaks agree", found.iter().filter(|f| f.status != Status::Undecided).count());
    }
}

#[test]
fn cargo_package_audit_handles_mixed_cargo_and_stages_package_models() {
    // 1. `examples/mixed_cargo` audits cleanly and reports `strong` (no open gaps).
    let mixed = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/mixed_cargo");
    let req = Request { file: mixed.clone(), package: Some(mixed.clone()), ..Request::default() };
    let results = of_package(&mixed, &req).unwrap();
    assert_eq!(results.len(), 1, "expected 1 model in examples/mixed_cargo");
    let (_, audited) = &results[0];
    let audited = audited.as_ref().expect("mixed_cargo audit should succeed");
    assert!(audited.stopped.is_none(), "mixed_cargo stopped: {:?}", audited.stopped);
    assert!(!audited.findings.is_empty(), "expected real audit findings in mixed_cargo");
    assert!(
        audited.findings.iter().all(|f| !f.status.is_gap() || f.accepted.is_some()),
        "expected strong verdict on mixed_cargo: {:?}",
        audited.findings
    );

    // 2. A Cargo package with a weak model reports real unnoticed breaks.
    let weak_dir = Dir::new("cargo_weak");
    std::fs::create_dir_all(weak_dir.0.join("src")).unwrap();
    std::fs::write(
        weak_dir.0.join("Cargo.toml"),
        "[package]\nname = \"weak_pkg\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n",
    )
    .unwrap();
    std::fs::write(weak_dir.0.join("src/lib.rs"), "pub mod model;\n").unwrap();
    std::fs::write(
        weak_dir.0.join("src/model.dg"),
        "shared x: u8 = 0;\nproc p { store x = 1; }\ninvariant trivial: x <= 2;\nexpect [] => pass;\n",
    )
    .unwrap();
    let weak_req = Request { file: weak_dir.0.clone(), package: Some(weak_dir.0.clone()), ..Request::default() };
    let weak_res = of_package(&weak_dir.0, &weak_req).unwrap();
    let weak_audit = weak_res[0].1.as_ref().expect("weak cargo package should audit");
    assert!(weak_audit.stopped.is_none(), "weak_pkg stopped: {:?}", weak_audit.stopped);
    assert!(
        weak_audit.findings.iter().any(|f| f.status.is_gap()),
        "expected at least one unnoticed gap in weak_pkg: {:?}",
        weak_audit.findings
    );

    // 3. A Cargo package whose model calls its own package stages the crate copy cleanly
    //    (skipping `target/` and replacing only the mutated `.dg` file) instead of refusing
    //    with "away from its package".
    let pkg_dir = Dir::new("cargo_staged");
    std::fs::create_dir_all(pkg_dir.0.join("src")).unwrap();
    std::fs::create_dir_all(pkg_dir.0.join("target")).unwrap();
    std::fs::write(pkg_dir.0.join("target/stale.txt"), "skip me").unwrap();
    std::fs::write(
        pkg_dir.0.join("Cargo.toml"),
        "[package]\nname = \"calls_pkg\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n",
    )
    .unwrap();
    std::fs::write(pkg_dir.0.join("src/lib.rs"), "pub mod m;\npub fn step_val() -> u8 { 1 }\n").unwrap();
    let model_path = pkg_dir.0.join("src/m.dg");
    std::fs::write(
        &model_path,
        "shared x: u8 = 0;\nproc p { let v: u8 = crate::step_val(); store x = v; }\ninvariant ok: x <= 1;\nexpect [] => pass;\n",
    )
    .unwrap();
    let (found_pkg, rel) = explored::enclosing_package(&model_path, Some(&pkg_dir.0)).expect("enclosing package");
    assert_eq!(rel, Path::new("src/m.dg"));
    let staged_dest = pkg_dir.0.join("staged_out");
    explored::stage_package(&found_pkg, &staged_dest, &rel, "// mutated model\n").unwrap();
    assert_eq!(std::fs::read_to_string(staged_dest.join("src/m.dg")).unwrap(), "// mutated model\n");
    assert!(staged_dest.join("src/lib.rs").is_file());
    assert!(staged_dest.join("Cargo.toml").is_file());
    assert!(!staged_dest.join("target").exists(), "target/ must not be copied into staged package");
    let _ = std::fs::remove_dir_all(&staged_dest);

    let staged_req = Request { file: pkg_dir.0.clone(), package: Some(pkg_dir.0.clone()), ..Request::default() };
    let staged_res = of_package(&pkg_dir.0, &staged_req).unwrap();
    let staged_audit = staged_res[0].1.as_ref().expect("calls_pkg should return an Audit");
    if let Some((_, _, why)) = &staged_audit.stopped {
        assert!(
            !why.contains("away from its package"),
            "package-calling model must not refuse as away from its package: {why}"
        );
    }
}

#[test]
fn an_audit_writes_and_detects_breaks_inside_a_machine() {
    let model = "\
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Msg { Set(u8) }
shared seen: u8 = 0;
proc sender {
    send to worker: Msg::Set(1);
}
machine worker daemon mailbox<Msg> {
    start state Idle {
        on Msg::Set(v) => {
            if v == 1 {
                store seen = v;
            }
            goto Done;
        }
    }
    state Done {}
}
invariant ok: seen <= 1;
property set_happens: always eventually seen == 1;
expect [] => pass;
";
    let dir = Dir::new("machine_break");
    let whole = source(&dir.0, "machine_break", model);
    let found = audit(&whole, &Request { file: whole.file.clone(), quick: true, ..Request::default() }).unwrap();
    assert!(found.stopped.is_none(), "machine audit stopped: {:?}", found.stopped);
    let worker_breaks: Vec<_> = found.findings.iter().filter(|f| f.made.id.starts_with("break_worker_")).collect();
    assert!(!worker_breaks.is_empty(), "expected breaks inside `machine worker`");
    assert!(
        worker_breaks.iter().any(|f| f.status == Status::Noticed),
        "expected at least one noticed break inside `machine worker`: {worker_breaks:?}"
    );

    // Every break inside the machine (and the baseline `0`) writes out cleanly and parses back.
    let mut program = helpers::with_sources(&whole.program, &whole.file).unwrap().for_search();
    program.apply_model(found.model.as_deref()).unwrap();
    let (symbols, mut infos) = sema::analyze(&program).unwrap();
    let broken = breaks::all(&program, &symbols, &mut infos, &found.variants, true);
    let writer = written::Writer { text: &whole.text, broken: &broken, symbols: &symbols };
    let base = writer.file(0).expect("baseline machine file should write out");
    assert!(base.contains("proc worker "), "machine should lower to proc when written out:\n{base}");
    assert!(written_agrees("machine_break", model) > 0);

    // A machine with `catch_unwind` also opens and writes out cleanly for MIR auditing.
    let unwinding = "\
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Msg { Go(u8) }
shared ok_flag: u8 = 0;
proc sender { send to worker: Msg::Go(1); }
machine worker daemon mailbox<Msg> {
    start state Idle {
        on Msg::Go(v) => {
            let res = std::panic::catch_unwind(|| {
                if v == 0 { panic!(\"zero\"); }
            });
            if res.is_ok() {
                store ok_flag = v;
            }
            goto Done;
        }
    }
    state Done {}
}
invariant ok: ok_flag <= 1;
expect [] => pass;
";
    let uw_whole = source(&dir.0, "machine_unwind", unwinding);
    let mut uw_prog = helpers::with_sources(&uw_whole.program, &uw_whole.file).unwrap().for_build(crate::ast::Only::Model);
    uw_prog.procs.iter_mut().for_each(|p| p.body = written::opened(std::mem::take(&mut p.body)));
    let (uw_sym, mut uw_infos) = sema::analyze(&uw_prog).unwrap();
    let uw_broken = breaks::all(&uw_prog, &uw_sym, &mut uw_infos, &[], true);
    let uw_writer = written::Writer { text: &uw_whole.text, broken: &uw_broken, symbols: &uw_sym };
    let uw_base = uw_writer.file(0).expect("unwinding machine baseline should write out");
    assert!(uw_base.contains("catch_unwind"), "expected catch_unwind preserved:\n{uw_base}");
    for (k, made) in uw_broken.breaks.iter().enumerate() {
        let written_src = uw_writer.file(k + 1).unwrap_or_else(|| panic!("unwinding machine break {} failed to write out", made.id));
        crate::parser::parse(crate::lexer::lex(&written_src).unwrap()).unwrap_or_else(|e| panic!("written unwinding machine failed to parse: {e}\n{written_src}"));
    }
}

/// A workspace around a lone file was taken for its package, which nothing can build. A package that does not have the
/// file as a module would be judged in the file's place.
#[test]
fn only_a_package_that_has_the_file_as_a_module_encloses_it() {
    let dir = Dir::new("encloses");
    let write = |name: &str, text: &str| {
        let path = dir.0.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, text).unwrap();
        path
    };
    write("Cargo.toml", "[workspace]\nmembers = [\"inner\"]\n");
    write("inner/Cargo.toml", "[package]\nname = \"inner\"\nversion = \"0.1.0\"\n");
    let module = write("inner/src/deep/m.dg", "shared x: u8 = 0;\n");
    for alone in ["examples/alone.dg", "src/alone.dg", "inner/examples/alone.dg"] {
        assert_eq!(explored::enclosing_package(&write(alone, "shared x: u8 = 0;\n"), None), None, "{alone}");
    }
    let (package, file) = explored::enclosing_package(&module, None).unwrap();
    assert_eq!((package, file.as_path()), (dir.0.join("inner").canonicalize().unwrap(), Path::new("src/deep/m.dg")));
}
