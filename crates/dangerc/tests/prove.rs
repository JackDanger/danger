//! Exercise routing through the real CLI. A scripted solver makes these
//! independent of a local Z3 installation. The live solver tests are in formal.
#![cfg(unix)]
#[path = "support/start.rs"]
mod start;

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const EVEN: &str = "shared seq: u8 = 0;
proc worker[i in 0..2] { fetch seq += 2; }
invariant even: (seq & 1) == 0;
expect [] => pass;";
const RING: &str = "shared at: u32 = 0;
proc worker[i in 0..2] {
    let slot = load at;
    let table: [u32; 8] = [1; 8];
    let picked: u32 = table[slot as usize];
    fetch at &= 3;
}
invariant within: at < 8;
expect [] => pass;";
const SOLVED: &str = "cat >/dev/null; printf 'unsat\\ndone\\n'";
/// The release `--prove` pins, which a scripted solver must claim to be.
const Z3_PIN: &str = "5.5.0";
const MIR_PASS: &str = "cat > host-input; echo 'RESULT: PASS, 10 states'";

struct Project(PathBuf);
impl Project {
    fn new(label: &str) -> Self {
        let path =
            std::env::temp_dir().join(format!("danger-prove-{label}-{}", std::process::id()));
        fs::create_dir(&path).unwrap();
        let p = Self(path);
        p.write(
            "Cargo.toml",
            "[package]\nname='demo'\nversion='0.1.0'\nedition='2021'\n",
        );
        p.write("src/main.rs", "fn main() {}");
        p.write("even.dg", EVEN);
        p.script("z3", SOLVED);
        p
    }

    fn write(&self, file: &str, text: &str) {
        let path = self.0.join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn script(&self, name: &str, body: &str) {
        let file = format!("bin/{name}");
        // A scripted z3 must answer `--version` with the pin the resolver
        // wants; the prover refuses anything else before solving.
        let prefix = if name == "z3" {
            format!("if [ \"$1\" = --version ]; then echo 'Z3 version {Z3_PIN} - 64 bit'; exit 0; fi\n")
        } else {
            String::new()
        };
        self.write(&file, &format!("#!/bin/sh\n{prefix}{body}\n"));
        fs::set_permissions(self.0.join(file), fs::Permissions::from_mode(0o755)).unwrap();
    }

    fn cmd(&self) -> Command {
        let mut c = start::danger();
        let path = std::env::var_os("PATH").unwrap_or_default();
        let paths = std::iter::once(self.0.join("bin")).chain(std::env::split_paths(&path));
        c.current_dir(&self.0)
            .env("PATH", std::env::join_paths(paths).unwrap())
            .env(
                "DANGER_HOME",
                Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
            )
            .env("DANGER_TARGET_DIR", self.0.join("cache"))
            .env("CARGO_TARGET_DIR", self.0.join("target"))
            .env("CARGO_NET_OFFLINE", "true")
            // Keep the resolver inside this project: the stub, never a
            // managed copy from an earlier run that downloaded one.
            .env("DANGER_Z3", "external")
            .env("XDG_CACHE_HOME", self.0.join("cache"))
            .env("DANGER_BUILD_HOST", MIR_PASS);
        c
    }

    fn json(&self, args: &[&str], success: bool) -> String {
        let output = self.cmd().args(args).arg("--json").output().unwrap();
        result(output, success)
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn result(output: Output, success: bool) -> String {
    let text = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(if success { 0 } else { 4 }),
        "{text}\n{stderr}"
    );
    assert_eq!(text.lines().count(), 1, "{text}\n{stderr}");
    if success {
        assert!(text.contains(r#""outcome":"pass""#), "{text}");
        assert!(text.contains(r#""proof":{"#), "{text}");
        assert!(
            text.contains(r#""analysis":"unbounded","severity":"pass""#),
            "{text}"
        );
    } else {
        assert!(
            text.contains(r#""outcome":"error","verdict":null"#),
            "{text}"
        );
        assert!(!text.contains("RESULT: PASS"), "{text}");
    }
    text
}

#[test]
fn prove_never_becomes_a_native_tool_flag_or_a_type_check() {
    let p = Project::new("route");
    p.script("cargo", "echo called > forwarded");
    p.script("go", "echo called > forwarded");
    p.write("app.go", "package main\nfunc main() {}");
    p.write("app.rt", "fn main() {}");
    for args in [
        vec!["check", "--prove"],
        vec!["check", ".", "--explorer", "mir", "--prove"],
        vec!["check", "--cargo", "--prove"],
        vec!["check", "--prove", "--cargo"],
        vec!["check", "--features", "--prove"],
        vec!["check", "--prove=true"],
        vec!["check", "app.rt", "--prove"],
        vec!["check", "src/main.rs", "--prove"],
        vec!["check", "app.go", "--prove"],
        vec!["check", "--prove", "missing.dg"],
        vec!["check", "--prove", "--module", "missing"],
    ] {
        p.json(&args, false);
    }
    for command in [
        "build", "run", "test", "emit", "cargo", "clippy", "doctor", "demo",
    ] {
        let output = p.cmd().args([command, "--prove"]).output().unwrap();
        assert_eq!(output.status.code(), Some(4), "{command}: {output:?}");
        assert!(String::from_utf8_lossy(&output.stderr).contains("--prove"));
    }
    assert!(!p.0.join("forwarded").exists());
    assert!(!p.0.join("host-input").exists());
    let run = p.cmd().args(["run", "--", "--prove"]).output().unwrap();
    assert!(run.status.success() && p.0.join("forwarded").exists());
}

#[test]
fn proof_rejects_unsupported_cases_and_wrongly_forwarded_options() {
    let p = Project::new("cases");
    p.write("broken.dg", "proc worker { invalid syntax }");
    p.write("variant.dg", &format!("variant changed;\n{EVEN}"));
    for args in [
        vec!["check", "broken.dg", "--prove"],
        vec!["check", "even.dg", "--prove", "--spec", "incorrect"],
        vec!["check", "even.dg", "--prove", "--model", "missing"],
    ] {
        p.json(&args, false);
    }
    // A variant selection is recorded in the report, never reused from one.
    let selected = p.json(&["check", "variant.dg", "--prove", "--variant", "changed"], true);
    assert!(selected.contains("proved with `--variant changed`"), "{selected}");
    assert!(selected.contains("nothing from an earlier model, variant, mode or solver is reused"), "{selected}");
    for tail in [
        vec!["--", "--prove"],
        vec!["--prove", "--", "--spec", "other"],
    ] {
        let output = p
            .cmd()
            .args(["check", "--json", "even.dg"])
            .args(tail)
            .output()
            .unwrap();
        result(output, false);
    }
    assert!(!p.0.join("host-input").exists());
}

/// A proof that failed takes nothing from the search, and is never shown as a proof.
fn only_checked(output: Output) -> String {
    let text = String::from_utf8(output.stdout).unwrap();
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert!(text.contains(r#""id":"even","kind":"invariant""#) && text.contains(r#""status":"checked","scope":"model""#), "{text}");
    assert!(!text.contains(r#""status":"proved""#) && text.contains("no proof reaches further"), "{text}");
    text
}

#[test]
fn a_failed_induction_leaves_the_claim_to_the_search() {
    let p = Project::new("solver");
    p.script(
        "z3",
        r#"if grep -Fq '(assert (inv x))'; then
            printf 'sat\ndone\n(\n (define-fun x () (_ BitVec 8) #x02)\n)\n'
        else
            printf 'unsat\ndone\n'
        fi"#,
    );
    let out = only_checked(p.cmd().args(["check", "--prove", "even.dg", "--json", "--explorer=local"]).output().unwrap());
    assert!(out.contains("induction step"), "{out}");
    let refused = p.cmd().args(["check", "--prove", "even.dg", "--json", "--explorer=mir"]).output().unwrap();
    let text = String::from_utf8(refused.stdout).unwrap();
    assert!(refused.status.code() == Some(3) && text.contains("induction step") && !text.contains(r#""outcome":"settled""#), "{text}");
    let bare = p.cmd().env("PATH", "").args(["check", "--prove", "even.dg", "--json", "--explorer=mir"]).output().unwrap();
    let bare_text = result(bare, false);
    assert!(bare_text.contains("--prove needs z3 on PATH"));
    assert!(bare_text.contains("build it from source") && bare_text.contains("cmake"), "{bare_text}");
}

#[test]
fn a_clean_base_case_cannot_cover_a_missing_or_invalid_step() {
    let p = Project::new("protocol");
    for step in [
        "printf 'unsat\n'",
        "printf 'unknown\ndone\n'",
        "printf 'unsat\nunsat\ndone\n'",
        "printf 'unsat\ndone\n'; exit 1",
        "printf 'unsat\ndone\n'; echo diagnostic >&2",
    ] {
        p.script(
            "z3",
            &format!("if grep -Fq '(assert (inv x))'; then {step}; else printf 'unsat\\ndone\\n'; fi"),
        );
        let out = p.cmd().args(["check", "even.dg", "--prove", "--explorer=local", "--json"]).output().unwrap();
        assert!(only_checked(out).contains("z3"));
        let undecided = p.cmd().env("DANGER_BUILD_HOST", "cat >/dev/null; echo 'RESULT: INCOMPLETE, 10 states'")
            .args(["check", "even.dg", "--prove", "--explorer=mir", "--json"]).output().unwrap();
        let text = String::from_utf8(undecided.stdout).unwrap();
        assert_eq!(undecided.status.code(), Some(2), "{text}");
        assert!(text.contains(r#""overall":"undecided""#) && !text.contains(r#""outcome":"settled""#), "{text}");
    }
}

#[test]
fn mir_proof_is_visible_and_cannot_outlive_the_input() {
    let p = Project::new("mir");
    let args = ["check", "--prove", "even.dg", "--explorer=mir"];
    let out = p.cmd().args(args).arg("--json").output().unwrap();
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(3), "a proof of one claim does not answer for the search: {text}");
    assert!(text.contains(r#""explorer":"mir""#) && text.contains(r#""status":"proved","scope":"every""#), "{text}");
    assert!(p.0.join("host-input").exists());
    let out = p
        .cmd()
        .env(
            "DANGER_BUILD_HOST",
            format!("echo '// edit' >> even.dg; {MIR_PASS}"),
        )
        .args(args)
        .arg("--json")
        .output()
        .unwrap();
    let error = result(out, false);
    assert!(error.contains("changed"), "{error}");
}

#[test]
fn a_solver_pass_cannot_replace_an_explorer_verdict() {
    let p = Project::new("incomplete");
    for json in [true, false] {
        let mut cmd = p.cmd();
        cmd.env("DANGER_BUILD_HOST", "cat >/dev/null; echo 'host banner'")
            .args(["check", "--prove", "even.dg", "--explorer=mir"]);
        if json {
            result(cmd.arg("--json").output().unwrap(), false);
        } else {
            let out = cmd.output().unwrap();
            assert_eq!(out.status.code(), Some(4));
            assert!(!String::from_utf8_lossy(&out.stdout).contains("proved"));
        }
    }
}

#[test]
fn conjunctions_prove_one_conjunct_at_a_time_and_name_the_failing_one() {
    let p = Project::new("conjunctions");
    p.write(
        "two.dg",
        "shared x: u8 = 0;\nshared y: u8 = 1;\nproc p { fetch x += 2; fetch y |= 1; }\ninvariant both: (x & 1) == 0 && (y & 1) == 1;\nexpect [] => pass;",
    );
    let ok = p.json(&["check", "two.dg", "--prove", "--explorer=local"], true);
    assert!(ok.contains(r#""analysis":"unbounded","severity":"pass""#), "{ok}");
    assert!(ok.contains("one solver session per conjunct"), "{ok}");

    p.write(
        "mixed.dg",
        "shared x: u8 = 0;\nshared y: u8 = 0;\nproc p { fetch x += 2; fetch y |= 1; }\ninvariant mixed: (x & 1) == 0 && y == 0;\nexpect [] => pass;",
    );
    // Reject only the bad conjunct (`y`) in the scripted solver so the test
    // works both with and without a prebuilt AnTT checker (e.g. on CI).
    p.script(
        "z3",
        "body=$(cat)\nprintf '%s' \"$body\" | grep -q 'y' && printf 'sat\\ndone\\n' || printf 'unsat\\ndone\\n'",
    );
    let bad = p.cmd().args(["check", "mixed.dg", "--prove", "--explorer=mir", "--json"]).output().unwrap();
    let bad = String::from_utf8(bad.stdout).unwrap();
    assert!(
        (bad.contains("mixed.dg:4") || bad.contains("conjunct 2"))
            && !bad.contains(r#""analysis":"unbounded","severity":"pass""#),
        "{bad}"
    );
}

#[test]
fn cargo_proves_exactly_the_modules_it_explores() {
    let p = Project::new("selection");
    p.write("src/nested/even.dg", EVEN);
    p.write("src/helper.dg", "pub fn helper() {}");
    p.write("src/other.dg", "proc broken { invalid syntax }");
    let selected = p.json(&["c", "--prove", "--module=even", "--explorer=local"], true);
    assert!(selected.contains(r#""module":"nested::even""#));
    assert!(!selected.contains("other"));
    let error = p.json(&["check", "--prove", "--explorer=local"], false);
    assert!(error.contains("other.dg"), "{error}");
    p.write("src/other.dg", EVEN);
    let all = p.json(&["check", "--explorer=local", "--prove"], true);
    assert!(
        all.contains(r#""modules":2"#) && all.contains(r#""passed":2"#),
        "{all}"
    );
    assert_eq!(
        all.matches(r#""analysis":"unbounded","severity":"pass""#)
            .count(),
        2
    );
    assert!(!all.contains("helper"));
}

#[test]
fn a_build_relies_on_a_range_only_after_its_own_proof() {
    let p = Project::new("licensed");
    p.write("ring.dg", RING);
    let native = || {
        let emitted = fs::read_dir(p.0.join("cache/danger")).unwrap();
        let dir = emitted.map(|e| e.unwrap().path()).find(|d| d.join("ring.rs").exists()).unwrap();
        fs::read_to_string(dir.join("ring.rs")).unwrap()
    };
    let run = |extra: &[&str]| p.cmd().args(["run", "ring.dg", "--release"]).args(extra).output().unwrap();
    let out = run(&["--prove"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(native().contains("assert_unchecked(__dg_value < 8)"));

    assert!(run(&[]).status.success());
    assert!(!native().contains("assert_unchecked"));

    p.script("z3", "cat >/dev/null; printf 'sat\\ndone\\n'");
    assert!(!run(&["--prove"]).status.success());

    p.script("z3", SOLVED);
    p.write("ring.dg", &format!("param N: u32 = 9; model {{ N = 2; }} {RING}"));
    let refused = run(&["--prove"]);
    assert!(!refused.status.success());
    assert!(String::from_utf8_lossy(&refused.stderr).contains("cannot prove"));
}

#[test]
fn a_licensing_proof_counts_the_wrapped_value_of_an_overflow() {
    if !start::live_z3() {
        eprintln!("skipped: z3 is not on PATH");
        return;
    }
    let p = Project::new("wrapping");
    fs::remove_file(p.0.join("bin/z3")).unwrap();
    let source = "shared x: u8 = 200; proc p { fetch x += 100; } invariant high: x >= 200;";
    p.write("high.dg", source);
    let build = || {
        let mut c = p.cmd();
        c.env("DANGER_Z3", start::real_z3());
        c.args(["build", "high.dg", "--release", "--prove"]).output().unwrap()
    };
    let out = build();
    assert!(!out.status.success());
    p.write("high.dg", &source.replace("fetch x += 100", "fetch x |= 100"));
    let out = build();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn danger_prove_trace_reports_solver_work_summary() {
    if !start::live_z3() {
        eprintln!("skipped: z3 is not on PATH");
        return;
    }
    let p = Project::new("trace-summary");
    fs::remove_file(p.0.join("bin/z3")).unwrap();
    p.write(
        "m.dg",
        "shared x: u8 = 0;\nproc p { store x = 1; }\ninvariant ok: x <= 1;\nexpect [] => pass;\n",
    );
    let out = p
        .cmd()
        .env("DANGER_Z3", start::real_z3())
        .env("DANGER_PROVE_TRACE", "1")
        .args(["prove", "m.dg", "--fresh"])
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{}\n{stderr}", String::from_utf8_lossy(&out.stdout));
    assert!(stderr.contains("solver work summary"), "{stderr}");
    for bucket in ["local_hit=", "local_miss=", "z3_query=", "z3_model=", "core_local=", "core_z3="] {
        assert!(stderr.contains(bucket), "missing {bucket} in:\n{stderr}");
    }
    assert!(stderr.contains("units"), "{stderr}");
    assert!(stderr.contains("ms"), "{stderr}");
}

#[test]
fn danger_prove_compare_reports_compatible_and_mismatched_limits() {
    let p = Project::new("compare-limits");
    p.write(
        "a.json",
        r#"{"version":1,"command":"prove","outcome":"settled","limits":[{"claim":"safe","fixed":{"N":"4"},"arithmetic":"wrapping","outlives_panics":true,"given":[],"assumptions":[],"bounds":[]}]}"#,
    );
    p.write(
        "b.json",
        r#"{"version":1,"command":"prove","outcome":"settled","limits":[{"claim":"safe","fixed":{"N":"4"},"arithmetic":"wrapping","outlives_panics":true,"given":[],"assumptions":[],"bounds":[]}]}"#,
    );
    p.write(
        "c.json",
        r#"{"version":1,"command":"prove","outcome":"settled","limits":[{"claim":"safe","fixed":{"N":"8"},"arithmetic":"until_overflow","outlives_panics":false,"given":["overflow"],"assumptions":[],"bounds":[]}]}"#,
    );
    let ok = p.cmd().args(["prove", "--compare", "a.json", "b.json", "--brief"]).output().unwrap();
    assert_eq!(ok.status.code(), Some(0), "{}{}", String::from_utf8_lossy(&ok.stdout), String::from_utf8_lossy(&ok.stderr));
    let ok_txt = String::from_utf8_lossy(&ok.stdout);
    assert!(ok_txt.contains("\"compatible\":true"), "{ok_txt}");

    let diff = p.cmd().args(["prove", "--compare", "a.json", "c.json", "--json"]).output().unwrap();
    assert_eq!(diff.status.code(), Some(1), "{}{}", String::from_utf8_lossy(&diff.stdout), String::from_utf8_lossy(&diff.stderr));
    let diff_txt = String::from_utf8_lossy(&diff.stdout);
    assert!(diff_txt.contains("\"compatible\":false"), "{diff_txt}");
    assert!(diff_txt.contains("\"kind\":\"size\""), "{diff_txt}");
    assert!(diff_txt.contains("\"kind\":\"arithmetic\""), "{diff_txt}");
    assert!(diff_txt.contains("\"kind\":\"panic\""), "{diff_txt}");

    let missing = p.cmd().args(["prove", "--compare", "a.json", "missing.json"]).output().unwrap();
    assert_eq!(missing.status.code(), Some(4), "{}", String::from_utf8_lossy(&missing.stderr));
}

#[test]
fn danger_prove_suggests_by_lists_when_lemmas_omit_them() {
    if !start::live_z3() {
        eprintln!("skipped: z3 is not on PATH");
        return;
    }
    let p = Project::new("suggest-by");
    fs::remove_file(p.0.join("bin/z3")).unwrap();
    p.write(
        "m.dg",
        r#"
shared x: u64 = 0;
shared y: u64 = 0;
proc p {
    if load x == 0 {
        store x = 1;
        store y = 1;
    }
}
lemma a: x <= 1;
lemma b: y <= x;
invariant safe: y <= 1;
"#,
    );
    let out = p
        .cmd()
        .env("DANGER_Z3", start::real_z3())
        .args(["prove", "m.dg", "--fresh"])
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stdout}\n{stderr}");
    assert!(stdout.contains("suggested `by` lists:"), "{stdout}");
    assert!(stdout.contains("lemma a by ()"), "{stdout}");
    assert!(stdout.contains("invariant safe by"), "{stdout}");

    let brief = p
        .cmd()
        .env("DANGER_Z3", start::real_z3())
        .args(["prove", "m.dg", "--fresh", "--brief"])
        .output()
        .unwrap();
    let brief_out = String::from_utf8_lossy(&brief.stdout);
    assert_eq!(brief.status.code(), Some(0), "{brief_out}");
    assert!(brief_out.contains("\"suggested_by\":["), "{brief_out}");

    for args in [&["prove", "m.dg", "--check"][..], &["prove", "m.dg"]] {
        let kept = p.cmd().env("DANGER_Z3", start::real_z3()).args(args).output().unwrap();
        let said = String::from_utf8_lossy(&kept.stdout);
        assert!(kept.status.code() == Some(0) && !said.contains("suggested `by` lists"), "{args:?}: {said}");
    }
}

#[test]
fn danger_prove_names_lemmas_contradicted_by_last_counterexample() {
    if !start::live_z3() {
        eprintln!("skipped: z3 is not on PATH");
        return;
    }
    let p = Project::new("contradicted-lemmas");
    fs::remove_file(p.0.join("bin/z3")).unwrap();
    p.write(
        "m.dg",
        r#"
shared a: u64 = 0;
shared b: u64 = 0;
proc p {
    if load a == 0 {
        store a = 1;
        store b = 1;
    }
}
lemma eq_ab: a == b;
invariant goal: a <= 1 && b <= 1;
"#,
    );
    let out = p
        .cmd()
        .env("DANGER_Z3", start::real_z3())
        .env("DANGER_PROVE_WORK", "1")
        .args(["prove", "m.dg", "--fresh"])
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "{stdout}\n{stderr}");
    assert!(stdout.contains("last counterexample contradicts lemmas: `eq_ab`"), "{stdout}");

    let brief = p
        .cmd()
        .env("DANGER_Z3", start::real_z3())
        .env("DANGER_PROVE_WORK", "1")
        .args(["prove", "m.dg", "--fresh", "--brief"])
        .output()
        .unwrap();
    let brief_out = String::from_utf8_lossy(&brief.stdout);
    assert_eq!(brief.status.code(), Some(2), "{brief_out}");
    assert!(brief_out.contains("\"contradicted_lemmas\":[\"eq_ab\"]"), "{brief_out}");
}
