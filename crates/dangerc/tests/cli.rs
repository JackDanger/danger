#[path = "support/start.rs"]
mod start;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// What a toolchain prints whose explorer passed the comparison.
const RULES: &str = "- this explorer runs models by version 5 of Danger's rules";

struct Project(PathBuf);
impl Project {
    fn new(label: &str) -> Self {
        let path = std::env::temp_dir().join(format!("danger-cli-{label}-{}", std::process::id()));
        fs::create_dir_all(&path).unwrap();
        // First-run fixtures must not discover a fast-loop compiler just
        // because the developer bootstrapped Rattle in this checkout.
        #[cfg(unix)]
        {
            let home = path.with_extension("runtime");
            let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
            fs::create_dir_all(&home).unwrap();
            for entry in ["Cargo.toml", "crates", "examples", "bench"] {
                std::os::unix::fs::symlink(root.join(entry), home.join(entry)).unwrap();
            }
        }
        Self(path)
    }
    fn file(&self, name: &str, contents: &str) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }
    fn cmd(&self) -> Command {
        let mut c = start::danger();
        #[cfg(unix)]
        {
            c.env("DANGER_HOME", self.0.with_extension("runtime"));
            // Isolate HOME so tests expecting no Rattle toolchain do not pick up
            // a user-installed ~/.danger/toolchain, while keeping Cargo/Rustup working.
            if let Some(real_home) = std::env::var_os("HOME") {
                let real = PathBuf::from(real_home);
                if std::env::var_os("CARGO_HOME").is_none() {
                    c.env("CARGO_HOME", real.join(".cargo"));
                }
                if std::env::var_os("RUSTUP_HOME").is_none() {
                    c.env("RUSTUP_HOME", real.join(".rustup"));
                }
            }
            c.env("HOME", &self.0);
        }
        c.current_dir(&self.0)
            .env("CARGO_TARGET_DIR", self.0.join("target"))
            .env("DANGER_TARGET_DIR", self.0.join("cache"))
            .env("CARGO_NET_OFFLINE", "true");
        c
    }
    fn run(&self, args: &[&str]) -> Output {
        self.cmd().args(args).output().unwrap()
    }
}
impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
        #[cfg(unix)]
        let _ = fs::remove_dir_all(self.0.with_extension("runtime"));
    }
}
fn stdout(out: Output) -> String {
    assert!(
        out.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}
fn error(out: Output) -> String {
    assert!(
        !out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );
    String::from_utf8(out.stderr).unwrap()
}
#[test]
fn the_symmetry_switch_works_on_either_side_of_the_separator() {
    let p = Project::new("no-symmetry");
    p.file("pair.dg", "shared x: u8 = 0;\nproc a[i in 0..2] { fetch x += 1; }\ninvariant two: x <= 2;\n");
    let reduced = stdout(p.run(&["check", "pair.dg"]));
    assert!(reduced.contains("a[0] and a[1] are interchangeable"), "{reduced}");
    for args in [["check", "pair.dg", "--no-symmetry"].as_slice(), &["check", "pair.dg", "--", "--no-symmetry"]] {
        let full = stdout(p.run(args));
        assert!(full.contains("RESULT: PASS") && !full.contains("interchangeable"), "{full}");
    }
}

#[test]
fn every_help_page_works_without_a_project_or_toolchain() {
    let p = Project::new("help");
    for command in [
        "run",
        "check",
        "prove",
        "test",
        "emit",
        "new",
        "init",
        "cargo",
        "build",
        "demo",
        "example",
        "doctor",
        "completions",
        "z3",
    ] {
        let help = stdout(
            p.cmd()
                .env("PATH", "")
                .env("DANGER_HOME", "missing")
                .args(["help", command])
                .output()
                .unwrap(),
        );
        assert!(help.contains(&format!("Usage: danger {command}")), "{help}");
        assert_eq!(help, stdout(p.run(&[command, "-h"])));
        assert_eq!(help, stdout(p.run(&[command, "--help"])));
    }
    let msg = error(p.run(&["buidl"]));
    assert!(msg.contains("danger build") && msg.lines().count() < 3);
    assert!(stdout(p.run(&["help", "backends"])).contains("RATTLE_SOURCES"));
    assert!(!p.0.join("target").exists());
}

#[test]
fn welcome_finds_the_project_without_executing_tools() {
    let p = Project::new("welcome");
    let welcome = || stdout(p.cmd().env("PATH", "").output().unwrap());
    assert!(welcome().contains("danger run FILE.rs"));
    p.file("src/main.rt", "fn main() {}");
    assert!(welcome().contains("Rattle project"));
    p.file("Cargo.toml", APP);
    assert!(welcome().contains("Cargo project"));
    assert!(!p.0.join("cache").exists() && !p.0.join("target").exists());
}

#[test]
fn doctor_explains_optional_tools_and_does_not_connect_or_echo_commands() {
    let p = Project::new("doctor");
    let out = stdout(
        p.cmd()
            .env("DANGER_BUILD_HOST", "echo private-token; exit 1")
            .args(["doctor", "--json"])
            .output()
            .unwrap(),
    );
    assert!(
        out.contains("\"ok\":true")
            && out.contains("DANGER_BUILD_HOST")
            && !out.contains("private-token"),
        "{out}"
    );
    let out = p
        .cmd()
        .env("DANGER_TOOLCHAIN", "missing")
        .args(["doctor", "--backend", "llvm", "--json"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8(out.stdout)
        .unwrap()
        .contains("\"ok\":false"));
    let out = p.cmd().env("PATH", "").arg("doctor").output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8(out.stdout).unwrap().contains("rustup.rs"));
    assert!(!p.0.join("cache").exists());
}

#[test]
fn the_language_page_is_a_model_that_passes_and_whose_claims_miss_nothing() {
    let p = Project::new("language-page");
    let page = p.cmd().args(["help", "language"]).output().unwrap();
    p.file("language.dg", &String::from_utf8(page.stdout).unwrap());
    for command in ["test", "audit"] {
        let run = p.cmd().args([command, "language.dg"]).output().unwrap();
        assert!(run.status.success(), "{command}: {}{}", String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
    }
    let agents = p.cmd().args(["help", "agents"]).output().unwrap();
    assert!(String::from_utf8_lossy(&agents.stdout).contains("danger help language"));
    let check = p.cmd().args(["check", "language.dg", "--json"]).output().unwrap();
    assert!(String::from_utf8_lossy(&check.stdout).contains(r#""next":["danger audit language.dg","danger prove language.dg"]"#));
}

#[test]
fn examples_are_the_actual_demo_source_and_never_clobber_files() {
    let p = Project::new("example");
    let listing = stdout(p.run(&["example"]));
    assert!(listing.contains("peterson") && listing.contains("counter"));
    let source = stdout(p.run(&["demo", "--source"]));
    assert_eq!(
        source,
        include_str!("../../../bench/agent/counter/counter.dg")
    );
    assert_eq!(source, stdout(p.run(&["example", "counter.dg"])));
    let path = stdout(p.run(&["example", "counter", "--path"]));
    assert_eq!(fs::read_to_string(Path::new(path.trim())).unwrap(), source);
    let save = ["example", "counter", "-o", "my model.dg"];
    stdout(p.run(&save));
    assert_eq!(fs::read_to_string(p.0.join("my model.dg")).unwrap(), source);
    p.file("my model.dg", "keep");
    assert!(error(p.run(&save)).contains("already exists"));
    assert_eq!(fs::read_to_string(p.0.join("my model.dg")).unwrap(), "keep");
    assert!(error(p.run(&["example", "../Cargo.toml"])).contains("unknown example"));
}

const APP: &str = "[package]\nname='tiny-app'\nversion='0.1.0'\nedition='2021'\n";
const RUST: &str = r#"
fn main() { println!("{}", std::env::args().skip(1).collect::<Vec<_>>().join("|")); }
#[test] fn small_test() { assert_eq!(1+1,2); }
#[test] fn other_case() {}
"#;

#[test]
fn rust_commands_preserve_cargo_flags_filters_arguments_and_paths() {
    let p = Project::new("cargo");
    p.file("Cargo.toml", "[workspace]\nmembers=['app']\nresolver='2'\n");
    p.file("app/Cargo.toml", APP);
    p.file("app/src/main.rs", RUST);
    stdout(p.run(&["check", "--workspace", "--offline", "--all-targets"]));
    let run = stdout(p.run(&[
        "run",
        "--backend=rustc",
        "-q",
        "-p",
        "tiny-app",
        "--",
        "--help",
        "--backend",
        "rattle",
    ]));
    assert_eq!(run.trim(), "--help|--backend|rattle");
    let test = stdout(p.run(&[
        "test",
        "--manifest-path",
        "app/Cargo.toml",
        "small_test",
        "--",
        "--nocapture",
    ]));
    assert!(
        test.contains("small_test") && !test.contains("other_case"),
        "{test}"
    );
    let test = stdout(p.run(&["test", "--quiet", "app", "--", "--list"]));
    assert!(
        test.contains("small_test") && test.contains("other_case"),
        "{test}"
    );
    let tool = format!("bin/renamed{}", std::env::consts::EXE_SUFFIX);
    let file = stdout(p.run(&["build", "--package=tiny-app", "--output", &tool]));
    assert!(p.0.join(file.trim()).is_file());
    assert!(p.0.join(&tool).is_file());
    let missing = error(p.run(&["build", "--backend=llvm", "-p", "tiny-a"]));
    assert!(missing.contains("tiny-app"), "{missing}");
    let direct = stdout(p.run(&["run", "app", "--target-cpu=native", "--", "--help"]));
    assert_eq!(direct.trim(), "--help");
    assert!(!p.0.join("app/target/danger-cargo").exists());
    assert!(!p.0.join("cache").exists());
}

#[test]
fn rust_files_work_standalone_and_diagnostics_keep_the_source_name() {
    let p = Project::new("standalone");
    p.file("1 small.rs", RUST);
    let checked = p.run(&["check", "--edition=2024", "1 small.rs"]);
    assert!(String::from_utf8_lossy(&checked.stderr).contains("Type check passed"));
    stdout(checked);
    let name = format!("my-app{}", std::env::consts::EXE_SUFFIX);
    let run = stdout(p.run(&[
        "run",
        "--edition",
        "2021",
        "-o",
        &name,
        "1 small.rs",
        "--",
        "--help",
        "two words",
    ]));
    assert_eq!(run.trim(), "--help|two words");
    let tests = stdout(p.run(&["test", "1 small.rs", "--", "small_test", "--exact"]));
    assert!(
        tests.contains("1 passed") && tests.contains("1 filtered out"),
        "{tests}"
    );
    p.file("lib.rs", "pub fn f() -> u32 { 12 }");
    stdout(p.run(&["check", "--lib", "lib.rs"]));
    stdout(p.run(&["check", "lib.rs"]));
    p.file("broken.rs", "fn main() { let n: usize = true; }");
    let err = error(p.run(&["check", "broken.rs"]));
    assert!(
        err.contains("broken.rs") && err.contains("mismatched types"),
        "{err}"
    );
    let usage = error(p.run(&["check", "1 small.rs", "--fine"]));
    assert!(usage.contains("--explorer mir"), "{usage}");
    let raw = error(p.run(&["check", "--explorer=mir", "1 small.rs"]));
    assert!(raw.contains("Rattle") && raw.contains("doctor"), "{raw}");
    assert!(!p.0.join("Cargo.toml").exists());
}

#[test]
fn discovers_the_nearest_rattle_project_even_inside_a_rust_workspace() {
    let p = Project::new("rattle");
    p.file("Cargo.toml", "[workspace]\nmembers=[]\n");
    p.file("rattle/src/main.rt", "fn main() {}");
    for cmd in ["build", "run", "check"] {
        let err = error(
            p.cmd()
                .current_dir(p.0.join("rattle/src"))
                .arg(cmd)
                .output()
                .unwrap(),
        );
        assert!(err.contains("Rattle") && err.contains("doctor"), "{err}");
    }
    assert!(error(p.run(&["test", "rattle"])).contains("danger check"));
    assert!(!p.0.join("Cargo.lock").exists());
}

#[test]
fn distinguishes_models_from_rust_compatible_dg_and_handles_missing_modules() {
    let p = Project::new("mixed");
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", RUST);
    p.file(
        "src/data.dg",
        r#"// expect [racy] => pass;
pub fn model() { let _ = "proc worker {"; }
struct Foo { spec: bool }
"#,
    );
    stdout(p.run(&["check"]));
    stdout(p.run(&["test", "small_test"]));
    p.file(
        "src/model.dg",
        include_str!("../../../bench/agent/counter/counter.dg"),
    );
    let err = error(p.run(&["check", "--variant", "typo"]));
    assert!(err.contains("typo") && err.contains("racy"), "{err}");
    let err = error(p.run(&["test", "--module=absent"]));
    assert!(err.contains("model") && !err.contains("data"), "{err}");
    let err = error(p.run(&["check", "--module", "model", "--explorer", "mir"]));
    assert!(err.contains("Rattle") && err.contains("doctor"), "{err}");
    stdout(p.run(&["check", "--cargo"]));
    stdout(p.run(&["check", "--locked", "--offline", "-j", "2"]));
    stdout(p.run(&["check", "--all-targets", "--manifest-path=Cargo.toml"]));
    let test = stdout(p.run(&["test", "small_test"]));
    assert!(test.contains("small_test") && !test.contains("other_case"));
    let list = stdout(p.run(&["test", "--", "--list"]));
    assert!(list.contains("small_test") && list.contains("other_case"));
    for args in [
        ["check", "--locked", "--module=model"],
        ["check", "--module=model", "--locked"],
    ] {
        assert!(error(p.run(&args)).contains("Rattle"));
    }
    assert!(error(p.run(&["check", "--backend=rustc"])).contains("--explorer"));
    assert!(stdout(p.run(&["check"])).contains("RESULT: PASS"));
    stdout(p.run(&["test", "--cargo", "--", "--list"]));
    assert!(!p.0.join("target/danger-cargo").exists());
}

#[test]
fn reject_contradictory_or_ignored_options_before_compiling() {
    let p = Project::new("errors");
    p.file(
        "input.dg",
        include_str!("../../../bench/agent/counter/counter.dg"),
    );
    for (args, hint) in [
        (
            vec!["build", "input.dg", "--output", "input.dg"],
            "overwrite",
        ),
        (
            vec!["build", "input.dg", "--unproved", "--verdict"],
            "either",
        ),
        (vec!["test", "input.dg", "--variant=racy"], "danger check"),
        (vec!["check", "input.dg", "--backend", "llvm"], "--explorer"),
        (vec!["check", "input.dg", "--max-states=0"], "positive"),
        (vec!["check", "input.dg", "--max-states", "-5"], "positive"),
        (vec!["check", "input.dg", "--module=x"], "Cargo.toml"),
        (
            vec!["check", "input.dg", "--spec=Missing"],
            "no `spec Missing`",
        ),
        (vec!["build", "input.dg", "--quick"], "danger test"),
        (
            vec![
                "build",
                "input.dg",
                "--backend",
                "llvm",
                "--backend",
                "rattle",
            ],
            "once",
        ),
        (vec!["build", "input.dg", "--bin", "oops"], "Cargo.toml"),
        (vec!["build", "input.dg", "--no-liveness"], "model checking"),
    ] {
        let err = error(p.run(&args));
        assert!(err.contains(hint), "{args:?}: {err}");
    }
    assert_eq!(
        fs::read_to_string(p.0.join("input.dg")).unwrap(),
        include_str!("../../../bench/agent/counter/counter.dg")
    );
    assert!(!p.0.join("cache").exists());
}

#[cfg(unix)]
#[test]
fn ordinary_cargo_preserves_non_utf8_and_the_double_dash_boundary() {
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::PermissionsExt;
    let p = Project::new("bytes");
    p.file("Cargo.toml", APP);
    p.file("cargo", "#!/bin/sh\nprintf '%s\\n' \"$@\"\nexit 19\n");
    fs::set_permissions(p.0.join("cargo"), fs::Permissions::from_mode(0o755)).unwrap();
    let bytes = std::ffi::OsStr::from_bytes(b"a\xffb");
    let result = p
        .cmd()
        .env("PATH", &p.0)
        .args(["run", "--backend=rustc", "--target-dir"])
        .arg(bytes)
        .args(["--", "--backend", "llvm", "--help"])
        .arg(bytes)
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(19));
    assert_eq!(
        result.stdout,
        b"run\n--target-dir\na\xffb\n--\n--backend\nllvm\n--help\na\xffb\n"
    );
}

#[test]
fn tests_reuse_binaries_and_keep_incomplete_separate_from_expected_failures() {
    let p = Project::new("verdicts");
    let counter = include_str!("../../../bench/agent/counter/counter.dg");
    p.file("my counter.dg", counter);
    let human = p.cmd().args(["test", "my counter.dg", "--verbose"]).env("DANGER_CHECKER", "compiled").output().unwrap();
    let log = String::from_utf8_lossy(&human.stderr);
    assert_eq!(log.matches("checker build").count(), 2, "{log}");
    let text = stdout(human);
    assert!(
        text.contains("4 matched, 0 failed") && text.contains("violates nothing_lost"),
        "{text}"
    );
    for line in text.lines().skip(1) {
        assert!(line.len() < 90, "{line}");
    }
    let json = stdout(p.run(&["test", "--json", "my counter.dg"]));
    assert_eq!(json.lines().count(), 1);
    assert_eq!(json.matches("\"matched\":true").count(), 4, "{json}");
    assert!(json.contains("\"complete\":true"), "{json}");
    assert_eq!(json.matches("\"outcome\":\"fail\"").count(), 2);
    assert!(!json.contains("\"states\":null"), "{json}");
    assert!(json.contains("\"passed\":4,\"failed\":0"));
    let failed = p.run(&["check", "my counter.dg", "--variant=racy", "--json"]);
    assert_eq!(failed.status.code(), Some(1));
    let data = String::from_utf8(failed.stdout).unwrap();
    assert_eq!(data.lines().count(), 1);
    assert!(
        data.contains("\"outcome\":\"fail\"")
            && data.contains("Counterexample")
            && data.contains("violates nothing_lost"),
        "{data}"
    );
    let incomplete = p.run(&["check", "my counter.dg", "--max-states=1", "--json"]);
    assert_eq!(incomplete.status.code(), Some(2));
    let data = String::from_utf8(incomplete.stdout).unwrap();
    assert!(
        data.contains("\"outcome\":\"incomplete\"")
            && data.contains("\"verdict\":null")
            && data.contains("\"states\":1,"),
        "{data}"
    );
    let exact = stdout(p.run(&["check", "my counter.dg", "--max-states=15", "--json"]));
    assert!(exact.contains("\"states\":15,") && exact.contains("\"outcome\":\"pass\""), "{exact}");
    let short = p.run(&["check", "my counter.dg", "--max-states=14", "--json"]);
    assert_eq!(short.status.code(), Some(2));
    assert!(String::from_utf8(short.stdout).unwrap().contains("\"states\":14,"));
    #[cfg(target_pointer_width = "64")]
    stdout(p.run(&["check", "my counter.dg", "--max-states=4294967297"]));
    let bad = p.run(&["test", "my counter.dg", "--max-states=1", "--json"]);
    assert!(!bad.status.success());
    assert!(String::from_utf8(bad.stdout)
        .unwrap()
        .contains("\"failed\":4"));
    p.file("slow.dg", &counter.replace("expect ", "#[slow]\nexpect "));
    let skipped = stdout(p.run(&["test", "slow.dg", "--quick", "--json"]));
    assert!(
        skipped.contains("\"passed\":0,\"failed\":0,\"skipped\":2"),
        "{skipped}"
    );
}

#[test]
fn local_oracle_finds_a_counterexample_in_a_wide_range() {
    let p = Project::new("wide-choice");
    p.file(
        "wide.dg",
        r#"shared chosen: bool = false;
proc worker {
    store chosen = choose(0u128..18_446_744_073_709_551_617u128) != 0;
}
invariant all_zero: !chosen;
expect [] => violates all_zero;
"#,
    );
    let data = stdout(p.run(&["test", "wide.dg", "--explorer=local", "--max-states=4", "--json"]));
    assert_eq!(data.matches("\"matched\":true").count(), 2, "{data}");
    assert_eq!(data.matches("\"verdict\":\"violates all_zero\"").count(), 2, "{data}");
}

#[test]
fn local_oracle_exhaustion_never_confirms_an_expected_assertion() {
    let p = Project::new("step-limit");
    p.file(
        "finite.dg",
        r#"shared ready: bool = false;
proc worker {
    let mut n: u64 = 0;
    while n < 1_000_001 { n += 1; }
    store ready = true;
}
expect [] => assertion;
"#,
    );
    let check = p.run(&["check", "finite.dg", "--explorer=local"]);
    assert_eq!(check.status.code(), Some(2));
    let text = String::from_utf8(check.stdout).unwrap();
    assert!(text.contains("RESULT: INCOMPLETE") && text.contains("local steps without reaching another operation"), "{text}");
    assert!(!text.contains("ASSERTION FAILED"), "{text}");
    assert!(!String::from_utf8_lossy(&check.stderr).contains("--max-states"));
    let test = p.run(&["test", "finite.dg", "--explorer=local", "--json"]);
    assert_eq!(test.status.code(), Some(2));
    let data = String::from_utf8(test.stdout).unwrap();
    assert!(data.contains("\"complete\":false"), "{data}");
    assert_eq!(data.matches("\"matched\":false").count(), 2, "{data}");
    assert_eq!(data.matches("\"outcome\":\"incomplete\",\"verdict\":null").count(), 2, "{data}");
    assert_eq!(data.matches("local step limit reached").count(), 2, "{data}");
}

#[test]
fn weak_atomic_checks_describe_the_schedules_they_explore() {
    let p = Project::new("weak");
    p.file(
        "weak.dg",
        "shared x: u64 = 0;\nproc p { store@relaxed x = 1; }\nexpect [] => pass;\n",
    );
    let output = stdout(p.run(&["test", "weak.dg"]));
    assert!(
        output.contains("sequentially consistent schedules"),
        "{output}"
    );
    assert!(output.contains("races involving weaker atomic orderings"));
    let help = stdout(p.run(&["build", "--help"]));
    assert!(help.contains("no whole-program verdict"));
}

#[test]
fn deferred_checks_are_labeled_and_explain_how_to_run_them() {
    let p = Project::new("deferred");
    p.file(
        "unwinds.dg",
        include_str!("../../../examples/unwind_linear.dg"),
    );
    let notice = error(p.run(&["check", "unwinds.dg", "--variant", "no_ticket"]));
    assert!(notice.contains("No verdict was produced"), "{notice}");
    assert!(notice.contains("danger check unwinds.dg --explorer mir --variant no_ticket"), "{notice}");
    assert!(stdout(p.run(&["example"])).contains("experimental"));
    let out = stdout(p.run(&["test", "unwinds.dg"]));
    assert!(
        out.contains("deferred") && out.contains("danger test unwinds.dg --explorer mir"),
        "{out}"
    );
    let json = stdout(p.run(&["test", "--json", "unwinds.dg"]));
    assert!(
        json.contains("\"passed\":0") && !json.contains("\"deferred\":0"),
        "{json}"
    );
}

#[test]
fn a_model_that_asks_for_unwinding_is_accepted_on_rattle_and_refused_for_llvm_verdicts() {
    let p = Project::new("asks_to_unwind");
    p.file(
        "caught.dg",
        "#![panic(unwind)]\nshared x: u8 = 0;\nproc p { let caught: bool = std::panic::catch_unwind(|| panic!(\"on purpose\")).is_err(); if caught { store x = 1; } }\n",
    );
    for backend in ["rattle", "rattle-o3"] {
        let out = p.run(&["build", "caught.dg", "--backend", backend, "--unproved"]);
        let said = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(!said.contains("asks for unwinding"), "{backend}: {said}");
    }
    let said = error(p.run(&["build", "caught.dg", "--backend", "llvm", "--verdict"]));
    assert!(said.contains("asks for unwinding") && said.contains("--unproved"), "{said}");
}

#[test]
fn like_named_sources_have_independent_generated_crates_and_executables() {
    let p = Project::new("parallel");
    for (name, n) in [("one", 21), ("two", 42)] {
        p.file(
            &format!("{name}/main.rs"),
            &format!("fn main() {{ println!(\"{n}\"); }}"),
        );
        p.file(
            &format!("{name}/model.dg"),
            include_str!("../../../bench/agent/counter/counter.dg"),
        );
    }
    let one = stdout(p.run(&["build", "one/main.rs"]));
    let two = stdout(p.run(&["build", "two/main.rs"]));
    assert_ne!(one, two);
    assert_eq!(
        stdout(Command::new(one.trim()).output().unwrap()).trim(),
        "21"
    );
    assert_eq!(
        stdout(Command::new(two.trim()).output().unwrap()).trim(),
        "42"
    );
    let first = stdout(p.run(&["emit", "one/model.dg"]));
    let second = stdout(p.run(&["emit", "two/model.dg"]));
    assert_ne!(first, second);
    assert!(Path::new(first.trim()).join("model.rs").exists());
    assert!(Path::new(second.trim()).join("model.rs").exists());
    let mut cmd = p.cmd();
    let output = cmd
        .env("DANGER_TARGET_DIR", "my cache")
        .args(["emit", "one/model.dg"])
        .output()
        .unwrap();
    assert!(Path::new(stdout(output).trim())
        .join("src/check.rs")
        .is_file());
}

#[cfg(unix)]
#[test]
fn probes_require_opt_in_and_never_echo_startup_output() {
    let p = Project::new("probe");
    let remote = r#"cat > probe-input; echo secret-from-shell; echo private-data >&2; printf 'danger-probe ready\ndanger-probe explorer\n'"#;
    let mut cmd = p.cmd();
    cmd.env("DANGER_BUILD_HOST", remote).arg("doctor");
    let plain = stdout(cmd.output().unwrap());
    assert!(plain.contains("not probed") && !p.0.join("probe-input").exists());
    let result = cmd.args(["--json", "--probe"]).output().unwrap();
    assert!(result.stderr.is_empty());
    let json = stdout(result);
    assert!(!json.contains("secret-from-shell") && !json.contains("private-data"));
    assert!(json.contains("MIR explorer"));
    assert!(!fs::read_to_string(p.0.join("probe-input"))
        .unwrap()
        .contains("tar -C"));
    let result = cmd.args(["--backend", "llvm"]).output().unwrap();
    assert!(!result.status.success());
    assert!(String::from_utf8(result.stdout)
        .unwrap()
        .contains("MIR_LLVM"));
}

#[cfg(unix)]
#[test]
fn selected_rust_edition_reaches_every_build_and_exploration_path() {
    let p = Project::new("editions");
    p.file("hello.rs", "fn main() {}");
    for (args, expected) in [
        (&["build", "--backend=rattle"][..], "--edition 2024"),
        (&["build", "--backend=rattle-o3"], "--edition 2024"),
        (&["build", "--backend=llvm", "--verdict"], "--edition 2024"),
        (&["run", "--backend=rattle", "--on-host"], "--edition 2024"),
        (&["check", "--explorer=mir"], "hello/2024"),
    ] {
        let result = p
            .cmd()
            .env("DANGER_BUILD_HOST", "cat > script; exit 19")
            .args(args)
            .args(["hello.rs", "--edition=2024"])
            .output()
            .unwrap();
        assert!(!result.status.success());
        let script = fs::read_to_string(p.0.join("script"))
            .unwrap_or_else(|_| panic!("{args:?}: {}", String::from_utf8_lossy(&result.stderr)));
        assert!(script.contains(expected), "{args:?}: {expected} missing");
        fs::remove_file(p.0.join("script")).unwrap();
    }
}

#[cfg(unix)]
#[test]
fn host_execution_quotes_argv_and_never_implicitly_runs_or_downloads_junk() {
    let p = Project::new("on-host");
    p.file("app.rt", "fn main() {}");
    let mut cmd = p.cmd();
    cmd.env("DANGER_BUILD_HOST", r#"cat > script; exit 19"#)
        .args([
            "run",
            "app.rt",
            "--on-host",
            "--",
            "--help",
            "two words",
            "a'b",
            "$(touch unwanted)",
        ]);
    let output = cmd.output().unwrap();
    assert_eq!(output.status.code(), Some(19));
    let shell = fs::read_to_string(p.0.join("script")).unwrap();
    assert!(shell.contains("'--help' 'two words' 'a'\"'\"'b' '$(touch unwanted)' </dev/null"));
    assert!(!shell.contains("cat \"$dir/app\""));
    let bad = p
        .cmd()
        .env("DANGER_BUILD_HOST", "cat >/dev/null; printf banner")
        .args(["build", "app.rt", "--output", "artifact"])
        .output()
        .unwrap();
    assert!(error(bad).contains("Linux executable"));
    assert!(!p.0.join("artifact").exists());
    assert!(error(p.run(&["run", "app.rt", "-o", "download", "--on-host"])).contains("--output"));
    p.file("app.rs", RUST);
    assert!(error(p.run(&["run", "app.rs", "--on-host"])).contains("--backend rattle"));
}

#[test]
fn list_models_without_a_compiler_host_or_cache() {
    let p = Project::new("plan");
    let counter = include_str!("../../../bench/agent/counter/counter.dg");
    p.file("my counter.dg", counter);
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", RUST);
    p.file("src/model.dg", counter);
    let plan = |args: &[&str]| {
        stdout(
            p.cmd()
                .env("PATH", "")
                .env("DANGER_BUILD_HOST", "exit 97")
                .args(["test", "--list"])
                .args(args)
                .output()
                .unwrap(),
        )
    };
    let human = plan(&["my counter.dg"]);
    assert!(human.contains("danger check 'my counter.dg' --fine --variant racy"));
    assert!(human.contains("4 planned") && human.contains("No checks were run"));
    let json = plan(&["--json", "--explorer", "mir", "--module", "model", "--fine", "--max-states=3"]);
    assert_eq!(json.lines().count(), 1);
    assert!(
        json.contains("\"planned\":2") && !json.contains("\"passed\""),
        "{json}"
    );
    assert!(json.contains(r#""--explorer","mir","--fine","--module","model","--variant","racy","--","--max-states","3""#), "{json}");
    assert!(!p.0.join("cache").exists() && !p.0.join("target").exists());
    for args in [["--fine"].as_slice(), &["--", "--fine"]] {
        let attempted = p
            .cmd()
            .args(["test", "my counter.dg"])
            .args(args)
            .output()
            .unwrap();
        assert!(error(attempted).contains("both atomicity modes"));
    }
}

#[test]
fn json_errors_remain_machine_readable_before_the_checker_starts() {
    let p = Project::new("json-error");
    p.file("broken.dg", "unknown item;");
    for args in [
        vec!["check", "missing.dg", "--json"],
        vec!["test", "--json", "broken.dg"],
        vec!["check", "broken.dg", "--json", "--max-states=0"],
        vec!["doctor", "--json", "--backend=missing"],
    ] {
        let result = p.run(&args);
        assert_eq!(result.status.code(), Some(4));
        let json = String::from_utf8(result.stdout).unwrap();
        assert_eq!(json.lines().count(), 1);
        assert!(
            json.contains("\"outcome\":\"error\"")
                && json.contains("\"verdict\":null")
                && json.contains("\"error\":"),
            "{json}"
        );
    }
    let program_args = p.run(&["run", "missing.rs", "--", "--json"]);
    assert!(program_args.stdout.is_empty());
}

#[cfg(unix)]
#[test]
fn local_expectation_uses_one_exact_verdict_for_each_explorer() {
    let p = Project::new("expect-local");
    let model = include_str!("fixtures/wait_until.dg");
    p.file("wait.dg", model);
    let local = stdout(p.run(&["test", "wait.dg", "--explorer", "local", "--json"]));
    assert!(local.contains(r#""passed":4,"failed":0"#), "{local}");
    assert_eq!(local.matches(r#""expected":"deadlock""#).count(), 2);
    let failed = p.run(&["check", "wait.dg", "--variant", "miss"]);
    assert_eq!(failed.status.code(), Some(1));
    assert!(String::from_utf8(failed.stderr).unwrap().contains("expects `deadlock`"));

    let mir = stdout(p.run(&["test", "wait.dg", "--explorer", "mir", "--list", "--json"]));
    assert!(mir.contains(r#""planned":2"#) && mir.contains(r#""expected":"violates delivered""#), "{mir}");
    assert!(!mir.contains("deadlock"), "{mir}");
    // Give MIR the exact same deadlock as the local checker. It must fail
    // the expectation, even though the local result matched.
    let stub = r#"cat >/dev/null
a='RESULT: PASS, 8 states'
b='DEADLOCK
RESULT: FAIL, 3 states'
printf 'danger-mir-v1 0 0 1 %s 0\n%s' "${#a}" "$a"
printf 'danger-mir-v1 1 1 1 %s 0\n%s' "${#b}" "$b""#;
    let out = p.cmd().env("DANGER_BUILD_HOST", stub)
        .args(["test", "wait.dg", "--explorer", "mir", "--json"]).output().unwrap();
    let json = String::from_utf8(out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(1), "{json}\n{}", String::from_utf8_lossy(&out.stderr));
    assert!(json.contains(r#""matched":false"#) && json.contains(r#""verdict":"deadlock""#)
        && json.contains(r#""expected":"violates delivered""#), "{json}");
}

#[test]
fn local_expectation_validates_attributes_even_on_an_unexecuted_mir_plan() {
    let p = Project::new("expect-local-errors");
    for (declaration, error) in [
        ("#[expect_lcoal(deadlock)] expect [] => pass;", "expect_lcoal"),
        ("#[expect_local(dealock)] expect [] => pass;", "unknown verdict"),
        ("#[expect_local(violates)] expect [] => pass;", "violates(NAME)"),
        ("#[expect_local(violates a)] expect [] => pass;", "violates(NAME)"),
        ("#[expect_local(violates())] expect [] => pass;", "expected a name"),
        ("#[expect_local(violates(misspelled))] expect [] => pass;", "unknown rule"),
        ("#[expect_local(deadlock, pass)] expect [] => pass;", "expected `)`"),
        ("#[expect_local(deadlock)] #[expect_local(pass)] expect [] => pass;", "duplicate"),
        ("#[slow] #[slow] expect [] => pass;", "duplicate"),
        ("#[expect_local(deadlock)] expect [a,b] => pass; expect [b,a] => deadlock;", "duplicate"),
        ("#[expect_local(deadlock)] expect [a,a] => pass;", "duplicate"),
    ] {
        p.file("wait.dg", &format!("variant a; variant b; proc p {{}} {declaration}"));
        let out = p.run(&["test", "wait.dg", "--explorer", "mir", "--list", "--json"]);
        let json = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(4), "{declaration}\n{json}");
        assert!(json.contains(error) && json.contains(r#""outcome":"error""#), "{json}");
    }
    p.file("wait.dg", "variant miss; proc worker {} property sent: eventually true;
        #[slow] #[expect_local(violates(sent))] expect [miss] => pass;");
    let plan = stdout(p.run(&["test", "wait.dg", "--explorer", "local", "--list", "--json"]));
    assert_eq!(plan.matches(r#""expected":"violates sent""#).count(), 2, "{plan}");
    let quick = stdout(p.run(&["test", "wait.dg", "--list", "--quick", "--json"]));
    assert!(quick.contains(r#""planned":0,"skipped":1"#), "{quick}");
}

#[cfg(unix)]
#[test]
fn mir_script_success_is_a_replay_even_with_an_older_toolchain() {
    let p = Project::new("script-replay");
    p.file("model.dg", "proc worker {} expect [] => pass;");
    let run = |text: &str, code: i32, args: &[&str]| {
        p.file("response", &format!("{RULES}\n{text}"));
        let output = p.cmd()
            .env("DANGER_BUILD_HOST", "cat > request; cat response; exit \"$code\"")
            .env("code", code.to_string())
            .args(["check", "model.dg", "--explorer", "mir"])
            .args(args)
            .output().unwrap();
        let text = String::from_utf8(output.stdout).unwrap();
        let expected = if text.contains("INCOMPLETE") { 2 } else { code };
        assert_eq!(output.status.code(), Some(expected), "{text}\n{}", String::from_utf8_lossy(&output.stderr));
        text
    };
    for word in ["REPLAYED", "PASS"] {
        let response = format!("Replay:\n  stopped after the script's 1 picks\nRESULT: {word}, 0 states, 0 transitions\n");
        let json = run(&response, 0, &["--json", "--", "--replay", "0"]);
        assert!(json.contains(r#""outcome":"replayed","verdict":null,"states":0,"exit_code":0"#), "{json}");
        assert!(!json.contains("RESULT: PASS"), "{json}");
        let human = run(&response, 0, &["--", "--replay", "0"]);
        assert!(human.contains("RESULT: REPLAYED, 0 states") && !human.contains("RESULT: PASS"), "{human}");
    }
    let full = run("Replay:\nRESULT: PASS, 7 states", 0, &["--json"]);
    assert!(full.contains(r#""outcome":"pass","verdict":"pass","states":7"#), "{full}");
    let fail = run("Replay:\n  INVARIANT VIOLATED: `safe`\nRESULT: FAIL, 0 states", 1,
        &["--json", "--", "--replay", "0"]);
    assert!(fail.contains(r#""outcome":"fail","verdict":"violates safe""#), "{fail}");
    let bad = run("Replay:\n  REPLAY DIVERGED\nRESULT: INCOMPLETE, 0 states", 1,
        &["--json", "--", "--replay", "99"]);
    assert!(bad.contains(r#""outcome":"incomplete","verdict":null"#), "{bad}");
}

#[cfg(unix)]
#[test]
fn mir_script_cannot_satisfy_an_expected_pass_or_prove_a_model() {
    let p = Project::new("script-expect");
    p.file("model.dg", "proc worker {} expect [] => pass;");
    p.file("response", "Replay:\nRESULT: PASS, 0 states, 0 transitions\n");
    let output = p.cmd().env("DANGER_BUILD_HOST", r#"cat >/dev/null
printf 'danger-mir-v1 0 0 1 %s 0\n' "$(wc -c <response)"
cat response"#)
        .args(["test", "model.dg", "--explorer", "mir", "--json", "--", "--replay", "0"])
        .output().unwrap();
    let json = String::from_utf8(output.stdout).unwrap();
    assert_eq!(output.status.code(), Some(1), "{json}\n{}", String::from_utf8_lossy(&output.stderr));
    assert!(json.contains(r#""passed":0,"failed":1"#) && json.contains(r#""complete":false"#)
        && json.contains(r#""matched":false"#) && json.contains(r#""outcome":"replayed","verdict":null"#)
        && !json.contains("RESULT: PASS"), "{json}");

    let proof = p.cmd().env("DANGER_BUILD_HOST", "cat > unexpected")
        .args(["check", "model.dg", "--explorer", "mir", "--prove", "--json", "--", "--replay", "0"])
        .output().unwrap();
    assert_eq!(proof.status.code(), Some(4));
    assert!(String::from_utf8(proof.stdout).unwrap().contains(r#""outcome":"error","verdict":null"#));
    assert!(!p.0.join("unexpected").exists());
}

#[cfg(unix)]
#[test]
fn mir_script_selects_one_module_and_never_certifies_a_package() {
    let p = Project::new("script-package");
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", "mod one; mod two; fn main() {}");
    for module in ["one", "two"] {
        p.file(&format!("src/{module}.dg"), "proc worker {} expect [] => pass;");
    }
    let run = |extra: &[&str]| p.cmd()
        .env("DANGER_BUILD_HOST", "cat > request; echo 'Replay:'; echo \"$rules\"; echo 'RESULT: PASS, 0 states, 0 transitions'")
        .env("rules", RULES)
        .args(["check", "--explorer", "mir", "--json"]).args(extra).output().unwrap();
    let ambiguous = run(&["--", "--replay", "0"]);
    assert_eq!(ambiguous.status.code(), Some(4));
    assert!(String::from_utf8(ambiguous.stdout).unwrap().contains("--module"));
    assert!(!p.0.join("request").exists());

    p.file("schedule picks.txt", "do-not-upload-this-text");
    let chosen = stdout(run(&["--module", "two", "--", "--replay", "@schedule picks.txt"]));
    assert!(chosen.contains(r#""module":"two""#)
        && chosen.contains(r#""outcome":"replayed","verdict":null"#), "{chosen}");
    let request = fs::read_to_string(p.0.join("request")).unwrap();
    assert!(request.contains("'@schedule picks.txt'") && !request.contains("do-not-upload-this-text"));

    // Even if the host unexpectedly replays a script, a batch needs search verdicts.
    let batch = run(&[]);
    let json = String::from_utf8(batch.stdout).unwrap();
    assert_eq!(batch.status.code(), Some(2), "{json}");
    assert!(json.contains(r#""outcome":"incomplete","verdict":null"#)
        && json.contains(r#""passed":0,"failed":2,"complete":false"#)
        && !json.contains("RESULT: PASS"), "{json}");
}

#[cfg(unix)]
#[test]
fn a_mixed_suite_prepares_each_module_once_and_isolates_variants() {
    use std::os::unix::fs::PermissionsExt;
    let p = Project::new("batch");
    p.file("Cargo.toml", APP);
    p.file("build.rs", "fn main() {}");
    p.file("src/main.rs", RUST);
    p.file(
        "src/model.dg",
        include_str!("../../../bench/agent/counter/counter.dg"),
    );
    p.file(
        "tools/cargo",
        r#"#!/bin/sh
printf '%s\n' "$1" >> "$calls"
exec "$real_cargo" "$@"
"#,
    );
    fs::set_permissions(p.0.join("tools/cargo"), fs::Permissions::from_mode(0o755)).unwrap();
    // Exercise the real session on a local Bash shell, replacing only
    // the final invocation of cargo-check.sh with deterministic output.
    p.file(
        "host",
        r#"#!/bin/bash
echo connected >> connections
export DANGER_BUILD_DIR="$PWD/build"
cat > "$capture"
bash() {
  [[ $1 == "$dir/cargo-check.sh" && ! -e $dir/out ]] || return 2
  mkdir -p "$dir/out"
  echo "danger-mir-v1 0 0 0 0 0" >&2
  if grep -q '/racy' "$dir/options.txt"; then
    echo 'INVARIANT VIOLATED: `nothing_lost`'
    echo 'RESULT: FAIL, 20 states'
    return 1
  fi
  echo 'RESULT: PASS, 10 states'
}
source "$capture"
"#,
    );
    let mut paths = vec![p.0.join("tools")];
    paths.extend(std::env::split_paths(&std::env::var_os("PATH").unwrap()));
    let result = p
        .cmd()
        .env("PATH", std::env::join_paths(paths).unwrap())
        .env("real_cargo", env!("CARGO"))
        .env("calls", p.0.join("calls"))
        .env("capture", p.0.join("capture"))
        .env("DANGER_BUILD_HOST", "bash host")
        .args(["test", "--explorer", "mir", "--json"])
        .output()
        .unwrap();
    let json = String::from_utf8(result.stdout).unwrap();
    assert!(json.contains("\"passed\":1,\"failed\":1") && json.contains(r#""verdict":"violates nothing_lost""#) && json.contains(r#""outcome":"refused""#), "{json}");
    assert_eq!(
        fs::read_to_string(p.0.join("connections")).unwrap(),
        "connected\n"
    );
    let script = fs::read_to_string(p.0.join("capture")).unwrap();
    assert_eq!(script.matches("tar -C \"$dir\" -xzf").count(), 1);
    assert_eq!(fs::read_dir(p.0.join("build")).unwrap().count(), 0);
    let calls = fs::read_to_string(p.0.join("calls")).unwrap();
    assert!(!calls.lines().any(|s| s == "vendor"), "{calls}");
    for task in ["metadata", "check"] {
        assert_eq!(calls.lines().filter(|s| *s == task).count(), 1, "{calls}");
    }
}

#[test]
fn self_contained_cargo_models_can_be_checked_without_rattle_or_a_crate_build() {
    let p = Project::new("standalone-models");
    p.file("Cargo.toml", APP);
    p.file(
        "src/main.rs",
        "compile_error!(\"must not build the crate\");",
    );
    p.file(
        "src/infra/count.dg",
        include_str!("../../../bench/agent/counter/counter.dg"),
    );
    let local = |args: &[&str]| {
        p.cmd()
            .env("DANGER_BUILD_HOST", "exit 98")
            .args(args)
            .output()
            .unwrap()
    };
    let plan = stdout(local(&["test", "--explorer=local", "--json", "--list"]));
    assert!(plan.contains(r#""--explorer","local","--module","infra::count""#));
    let json = stdout(local(&["test", "--explorer=local", "--json"]));
    assert!(
        json.contains("\"passed\":4,\"failed\":0") && json.contains("infra::count"),
        "{json}"
    );
    let result = local(&[
        "check",
        "--explorer",
        "local",
        "--module",
        "infra::count",
        "--variant",
        "racy",
        "--json",
    ]);
    assert_eq!(result.status.code(), Some(1));
    assert!(String::from_utf8(result.stdout)
        .unwrap()
        .contains("violates nothing_lost"));
    assert!(
        error(local(&["test", "--explorer=local", "--features=abc"])).contains("Cargo targets")
    );
    assert!(!p.0.join("Cargo.lock").exists() && !p.0.join("cache/danger-cargo").exists());
}

#[test]
fn completions_are_static_and_cover_each_backend_and_explorer() {
    let p = Project::new("shell");
    for shell in ["bash", "zsh", "fish", "powershell"] {
        let script = stdout(
            p.cmd()
                .env("PATH", "")
                .args(["completions", shell])
                .output()
                .unwrap(),
        );
        for word in [
            "doctor",
            "example",
            "counter",
            "rattle-o3",
            "llvm",
            "local",
            "mir",
            "backend",
            "max-states",
        ] {
            assert!(script.contains(word), "{shell} missing {word}");
        }
        for marker in ["@COMMANDS@", "@FLAGS@", "@VALUES@", "@ARGS@"] {
            assert!(!script.contains(marker));
        }
    }
    assert!(error(p.run(&["completions", "nope"])).contains("bash"));
}

#[test]
fn native_slot_transfers_zero_and_the_largest_encodable_byte() {
    let p = Project::new("single-slot");
    p.file(
        "bytes.dg",
        r#"
        param LIMIT: u8 = 255;
        model { LIMIT = 3; }
        shared valid: bool = false;
        shared byte: u8 = 0;
        proc reader {
            let mut sum: u64 = 0;
            for expected in 0..LIMIT {
                loop { let set = load valid; if set { break; } }
                let got = load byte;
                aux { assert!(got == expected); }
                sum += got as u64;
                store valid = false;
            }
            log!("sum {sum}");
        }
        proc writer {
            for x in 0..LIMIT {
                loop { let set = load valid; if !set { break; } }
                store byte = x;
                store valid = true;
            }
        }
        expect [] => pass;
        "#,
    );
    let dir = stdout(p.run(&["emit", "bytes.dg"]));
    let source = fs::read_to_string(p.0.join(dir.trim()).join("bytes.rs")).unwrap();
    assert!(source.contains("__dg_word"));
    let normal = stdout(p.run(&["run", "bytes.dg"]));
    let packed = stdout(p.run(&["run", "bytes.dg", "--release"]));
    assert_eq!(normal.trim(), "sum 32385");
    assert_eq!(packed, normal);
}

#[test]
fn rattle_projects_start_without_a_toolchain_and_doctor_knows_what_is_missing() {
    let p = Project::new("new-rt");
    stdout(
        p.cmd()
            .env("PATH", "")
            .args(["new", "my app", "--rattle"])
            .output()
            .unwrap(),
    );
    let entry = p.0.join("my app/src/main.rt");
    assert!(fs::read_to_string(&entry).unwrap().contains("fn main()"));
    let check = p
        .cmd()
        .current_dir(p.0.join("my app"))
        .env("PATH", "")
        .args(["doctor", "--json"])
        .output()
        .unwrap();
    assert_eq!(check.status.code(), Some(1));
    let result = String::from_utf8(check.stdout).unwrap();
    assert!(
        result.contains(r#""name":"Rattle","status":"error""#),
        "{result}"
    );
    assert!(result.contains(r#""name":"cargo","status":"optional""#));
    fs::write(&entry, "my changes").unwrap();
    assert!(error(p.run(&["new", "--rattle", "my app"])).contains("already exists"));
    assert!(error(p.run(&["init", "--rattle", "my app"])).contains("cannot create"));
    assert_eq!(fs::read_to_string(entry).unwrap(), "my changes");
    p.file("Cargo.toml", APP);
    assert!(error(p.run(&["init", "--rattle"])).contains("Rust project"));
    assert!(!p.0.join("src/main.rt").exists());
}

#[cfg(unix)]
#[test]
fn shortcuts_keep_cargo_arguments_and_custom_subcommands_are_explicit() {
    use std::os::unix::fs::PermissionsExt;
    let p = Project::new("forward");
    p.file("Cargo.toml", APP);
    for name in ["cargo", "rustup"] {
        p.file(name, "#!/bin/sh\nprintf '%s\\n' \"$@\"\n");
        fs::set_permissions(p.0.join(name), fs::Permissions::from_mode(0o755)).unwrap();
    }
    let run = |args: &[&str]| stdout(p.cmd().env("PATH", &p.0).args(args).output().unwrap());
    for (short, command) in [("b", "build"), ("c", "check"), ("t", "test"), ("r", "run")] {
        assert_eq!(
            run(&[short, "--offline"]),
            format!("{command}\n--offline\n")
        );
        assert_eq!(run(&[short, "--help"]), run(&[command, "--help"]));
    }
    assert_eq!(run(&["cargo", "build", "--help"]), "build\n--help\n");
    assert_eq!(
        run(&["cargo", "custom", "--backend", "--", "--help"]),
        "custom\n--backend\n--\n--help\n"
    );
    assert!(error(p.run(&["custom"])).contains("unknown command"));
    assert_eq!(
        run(&["clippy", "--", "-D", "warnings"]),
        "clippy\n--\n-D\nwarnings\n"
    );
    assert_eq!(run(&["new", "--lib", "a b"]), "new\n--lib\na b\n");
    assert_eq!(run(&["+stable", "b", "--help"]), run(&["build", "--help"]));
    let forwarded = run(&["+stable", "run", "--", "--help"]);
    assert!(forwarded.starts_with("run\nstable\n") && forwarded.ends_with("\nrun\n--\n--help\n"));
}

#[cfg(all(unix, target_os = "linux"))]
#[test]
fn doctor_finds_a_compiler_linked_from_a_checkout_on_path_without_running_it() {
    use std::os::unix::fs::{symlink, PermissionsExt};
    let p = Project::new("path-rattle");
    p.file("src/main.rt", "fn main() {}");
    p.file("rt/library/core/src/lib.rt", "");
    p.file("rt/build/rattle", "#!/bin/sh\necho called > unexpected\n");
    fs::set_permissions(
        p.0.join("rt/build/rattle"),
        fs::Permissions::from_mode(0o755),
    )
    .unwrap();
    symlink(p.0.join("rt/build/rattle"), p.0.join("rattle")).unwrap();
    let report = stdout(p.cmd().env("PATH", &p.0).arg("doctor").output().unwrap());
    assert!(
        report.contains("configured") && report.contains("build/rattle"),
        "{report}"
    );
    assert!(!p.0.join("unexpected").exists());
}

#[test]
fn mixed_cargo_hints_only_after_a_failed_human_build() {
    let p = Project::new("mixed-build-hints");
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", RUST);
    p.file(
        "src/queue.dg",
        include_str!("../../../bench/agent/counter/counter.dg"),
    );
    let built = p.run(&["build", "--offline"]);
    assert!(built.status.success());
    assert!(!String::from_utf8_lossy(&built.stderr).contains("Danger fork"));
    p.file("src/main.rs", "mod queue;\nfn main() {}\n");
    let result = p.run(&["build"]);
    let e = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success(), "{e}");
    assert!(
        e.contains("To fall back to rustc, run:") || (e.contains("E0583") && e.contains("queue.dg")),
        "{e}"
    );
    for args in [
        &["run", "--offline"][..],
        &["build", "--manifest-path", "Cargo.toml"],
    ] {
        let result = p.run(args);
        let e = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success(), "{e}");
        assert!(
            e.contains("To fall back to rustc, run:")
                || (e.contains("E0583") && e.contains("queue.dg") && e.contains("--backend rattle")),
            "{e}"
        );
    }
    for opt in ["--cargo", "--message-format=json", "--quiet"] {
        let result = p.run(&["build", opt]);
        assert_eq!(result.status.code(), Some(101));
        assert!(!String::from_utf8_lossy(&result.stderr).contains("Danger fork"));
    }
}

#[test]
fn failed_standalone_compiles_explain_cargo_dependencies_only_in_a_package() {
    let p = Project::new("standalone-cargo");
    p.file("a package/Cargo.toml", APP);
    p.file("a package/src/main.rs", "fn main() { missing::f() }");
    let msg = error(p.run(&["run", "a package/src/main.rs"]));
    assert!(
        msg.contains("missing") && msg.contains("`danger run`") && msg.contains("Cargo.toml"),
        "{msg}"
    );
    assert!(!p.0.join("a package/Cargo.lock").exists());
    p.file("src/main.rs", "fn main() { missing::f() }");
    assert!(!error(p.run(&["check", "src/main.rs"])).contains("Cargo dependencies"));
}

#[test]
fn rattle_next_steps_match_the_machine_and_do_not_contact_the_host() {
    let p = Project::new("rt-next");
    let cmd = |args: &[&str], runner: &str| {
        p.cmd()
            .env("DANGER_BUILD_HOST", "exit 29")
            .env("DANGER_RUNNER", runner)
            .args(args)
            .output()
            .unwrap()
    };
    let creation = cmd(&["init", "--rattle"], "");
    let msg = String::from_utf8(creation.stderr).unwrap();
    assert!(creation.status.success(), "{msg}");
    let remote = !cfg!(all(target_os = "linux", target_arch = "x86_64"));
    for output in [msg, stdout(cmd(&[], "")), stdout(cmd(&["doctor"], ""))] {
        assert_eq!(output.contains("danger run --on-host"), remote, "{output}");
        assert!(output.contains("danger run"));
    }
    assert!(!stdout(cmd(&["doctor"], "wrapper")).contains("--on-host"));
}

#[cfg(unix)]
#[test]
fn rattle_projects_can_share_a_tracked_main_without_following_other_links() {
    use std::os::unix::fs::symlink;

    let p = Project::new("linked-entry");
    p.file("app/src/worker.rt", "pub fn work() {}");
    p.file("shared/main.rt", "mod worker; fn main() { worker::work() }");
    p.file("shared/worker.rt", "private");
    let link = p.0.join("app/src/main.rt");
    symlink("../../shared/main.rt", &link).unwrap();
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(&p.0)
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    };
    let run = || {
        p.cmd()
            .env("DANGER_BUILD_HOST", "cat > script; exit 19")
            .args(["run", "app", "--on-host"])
            .output()
            .unwrap()
    };

    git(&["init", "-q"]);
    git(&["add", "--", "app/src/main.rt"]);
    assert!(error(run()).contains("symlink"));
    assert!(!p.0.join("script").exists());

    git(&["add", "--", "shared/main.rt"]);
    let result = run();
    assert_eq!(
        result.status.code(),
        Some(19),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let script = fs::read_to_string(p.0.join("script")).unwrap();
    assert!(script.contains("base64 -d > \"$dir/crate/src/main.rt\""));
    assert!(script.contains("tar -C \"$dir/crate\""));
    assert!(!script.contains("/shared/"));
    fs::remove_file(p.0.join("script")).unwrap();
    fs::remove_file(&link).unwrap();
    let another = Project::new("outside");
    another.file("private.rt", "fn main() {}");
    symlink(another.0.join("private.rt"), &link).unwrap();
    assert!(error(run()).contains("symlink"));
    assert!(!p.0.join("script").exists());
}

#[cfg(unix)]
#[test]
fn missing_rust_target_never_runs_build_scripts_with_host_cfgs() {
    use std::os::unix::fs::PermissionsExt;
    let p = Project::new("cross-build-script");
    p.file("Cargo.toml", APP);
    p.file("build.rs", "fn main() {}");
    p.file("src/main.rs", RUST);
    p.file(
        "tools/rustc",
        r#"#!/bin/sh
case "$*" in
  -vV) echo 'host: x86_64-unknown-linux-gnu' ;;
  '--print target-libdir --target '*) echo "$PWD/missing-libdir" ;;
  *) PATH=${PATH#*:} exec rustc "$@" ;;
esac
"#,
    );
    p.file(
        "tools/cargo",
        r#"#!/bin/sh
if [ "$1" = check ]; then
  echo "$*" > checked
  echo "missing core for target" >&2
  exit 101
fi
PATH=${PATH#*:} exec "$real_cargo" "$@"
"#,
    );
    for tool in ["tools/rustc", "tools/cargo"] {
        fs::set_permissions(p.0.join(tool), fs::Permissions::from_mode(0o755)).unwrap();
    }
    let mut paths = vec![p.0.join("tools")];
    paths.extend(std::env::split_paths(&std::env::var_os("PATH").unwrap()));
    let result = p
        .cmd()
        .env("PATH", std::env::join_paths(paths).unwrap())
        .env("real_cargo", env!("CARGO"))
        .env("DANGER_BUILD_HOST", "cat > sent")
        .args([
            "build",
            "--backend=llvm",
            "--target=aarch64",
            "--offline",
            "--unproved",
        ])
        .output()
        .unwrap();
    let report = error(result);
    assert!(
        report.contains("rustup target add aarch64-unknown-linux-gnu")
            && report.contains("missing core for target"),
        "{report}"
    );
    let args = fs::read_to_string(p.0.join("checked")).unwrap();
    assert!(
        args.contains("--target aarch64-unknown-linux-gnu"),
        "{args}"
    );
    assert!(args.contains("--offline") && !p.0.join("sent").exists());
}

#[cfg(unix)]
#[test]
fn alternative_cargo_builds_obey_lock_and_feature_options_without_vendoring() {
    use std::os::unix::fs::PermissionsExt;
    let p = Project::new("cargo-policy");
    p.file("Cargo.toml", &format!("{APP}\n[features]\nextra=[]\n"));
    p.file("build.rs", "fn main() {}");
    p.file(
        "src/main.rs",
        "#[cfg(not(feature=\"extra\"))]\ncompile_error!(\"missing extra\");\nfn main() {}",
    );
    p.file(
        "tools/cargo",
        r#"#!/bin/sh
printf '%s\n' "$*" >> "$trace"
exec "$real_cargo" "$@"
"#,
    );
    fs::set_permissions(p.0.join("tools/cargo"), fs::Permissions::from_mode(0o755)).unwrap();
    let mut paths = vec![p.0.join("tools")];
    paths.extend(std::env::split_paths(&std::env::var_os("PATH").unwrap()));
    let run = |options: &[&str]| {
        p.cmd()
            .env("PATH", std::env::join_paths(&paths).unwrap())
            .env("real_cargo", env!("CARGO"))
            .env("trace", p.0.join("trace"))
            .env("DANGER_BUILD_HOST", "cat >/dev/null; echo ready > sent")
            .args(["run", "--backend=rattle", "--on-host", "--all-features"])
            .args(options)
            .output()
            .unwrap()
    };
    let fail = error(run(&["--frozen"]));
    assert!(
        fail.contains("--locked") && fail.contains("Cargo.lock"),
        "{fail}"
    );
    assert!(!p.0.join("sent").exists() && !p.0.join("Cargo.lock").exists());
    stdout(run(&["--offline"]));
    let lock = fs::read(p.0.join("Cargo.lock")).unwrap();
    fs::remove_file(p.0.join("trace")).unwrap();
    stdout(run(&["--frozen"]));
    assert_eq!(fs::read(p.0.join("Cargo.lock")).unwrap(), lock);
    let calls = fs::read_to_string(p.0.join("trace")).unwrap();
    assert_eq!(calls.lines().count(), 2, "{calls}");
    for line in calls.lines() {
        assert!(
            line.starts_with("metadata ") || line.starts_with("check "),
            "{line}"
        );
        for flag in ["--locked", "--offline", "--all-features"] {
            assert_eq!(
                line.split_whitespace().filter(|v| *v == flag).count(),
                1,
                "{line}"
            );
        }
    }
    assert!(p.0.join("sent").exists());
    fs::remove_file(p.0.join("build.rs")).unwrap();
    fs::remove_file(p.0.join("trace")).unwrap();
    stdout(run(&["--frozen"]));
    let calls = fs::read_to_string(p.0.join("trace")).unwrap();
    assert!(calls.starts_with("metadata ") && calls.lines().count() == 1, "{calls}");
}

#[test]
fn model_plans_retain_dependency_options_and_pure_rust_errors_offer_cargo_actions() {
    let p = Project::new("replay-policy");
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", RUST);
    let asked = p.run(&["check", "--json", "--message-format=json"]);
    assert!(!asked.status.success() && asked.stderr.is_empty(), "{}", String::from_utf8_lossy(&asked.stderr));
    assert!(String::from_utf8_lossy(&asked.stdout).contains("--message-format=json"));
    assert!(error(p.run(&["test", "--list"])).contains("danger test -- --list"));
    p.file(
        "src/model.dg",
        include_str!("../../../bench/agent/counter/counter.dg"),
    );
    let result = stdout(p.run(&["test", "--list", "--json", "--frozen", "--all-features"]));
    for flag in ["--locked", "--offline", "--all-features"] {
        assert!(result.contains(flag), "{result}");
    }
    assert!(!p.0.join("Cargo.lock").exists());
}

#[cfg(unix)]
#[test]
fn mixed_crates_do_not_hide_real_dependency_and_build_script_errors() {
    let p = Project::new("mixed-failures");
    p.file(
        "Cargo.toml",
        &format!("{APP}\n[dependencies]\nother={{path='other'}}\n"),
    );
    p.file("other/Cargo.toml", &APP.replace("tiny-app", "other"));
    p.file(
        "other/src/lib.rs",
        "pub fn answer() { missing_dependency_function(); }",
    );
    // rustc cannot load this .dg module. Rattle can, once its inputs are ready.
    p.file("src/main.rs", "mod model; fn main() {}");
    p.file(
        "src/model.dg",
        include_str!("../../../bench/agent/counter/counter.dg"),
    );
    let run = || {
        p.cmd()
            .env("DANGER_BUILD_HOST", "cat >/dev/null; echo ready > sent")
            .args(["run", "--backend=rattle", "--on-host", "--offline"])
            .output()
            .unwrap()
    };
    let msg = error(run());
    assert!(
        msg.contains("E0425") && msg.contains("missing_dependency_function"),
        "{msg}"
    );
    assert!(!p.0.join("sent").exists());
    p.file("other/src/lib.rs", "pub fn answer() {}");
    p.file("build.rs", "fn main() { missing_build_function(); }");
    let msg = error(run());
    assert!(
        msg.contains("E0425") && msg.contains("missing_build_function"),
        "{msg}"
    );
    assert!(!p.0.join("sent").exists());
    p.file("build.rs", "fn main() { panic!(\"bad generator\"); }");
    let msg = error(run());
    assert!(msg.contains("bad generator"), "{msg}");
    assert!(!p.0.join("sent").exists());
    p.file("build.rs", "fn main() {}");
    stdout(run());
    assert!(p.0.join("sent").exists());
}

#[test]
fn cargo_positional_run_preserves_help_flags_and_literal_separators() {
    let p = Project::new("positional");
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", RUST);
    let expected = "first|two words|--|--help|--backend|invalid";
    for prefix in [
        &["run", "--quiet"][..],
        &["r", "--bin", "tiny-app", "--offline"],
        &["run", "--manifest-path=Cargo.toml", "--offline"],
        &["run", "Cargo.toml", "--quiet"],
        &["run", "--edition", "2021", "src/main.rs"],
    ] {
        let args = [
            prefix,
            &["first", "two words", "--", "--help", "--backend", "invalid"],
        ]
        .concat();
        assert_eq!(stdout(p.run(&args)).trim(), expected, "{prefix:?}");
    }
    assert_eq!(
        stdout(p.run(&["run", "--quiet", "--", "input.rs", "--help"])).trim(),
        "input.rs|--help"
    );
    assert_eq!(
        stdout(p.run(&["run", "--cargo", "--quiet", "input.rs", "--help"])).trim(),
        "input.rs|--help"
    );
    assert!(error(p.run(&["run", "missing.rs"])).contains("cannot find"));
    assert!(stdout(p.run(&["run", "src/main.rs", "--help"])).contains("Usage: danger run"));
}

#[test]
fn standalone_libraries_produce_linkable_rlibs() {
    let p = Project::new("lib");
    let code = "pub fn answer() -> u32 { 42 }";
    p.file("lib.rs", code);
    let default = stdout(p.run(&["build", "lib.rs", "--release"]));
    let lib = Path::new(default.trim());
    assert!(lib.is_file() && lib.extension().unwrap() == "rlib");
    p.file("helpers.rs", code);
    let path = stdout(p.run(&[
        "build",
        "--lib",
        "helpers.rs",
        "--output",
        "libhelpers.rlib",
    ]));
    assert_eq!(path.trim(), "libhelpers.rlib");
    p.file("client.rs", "fn main(){println!(\"{}\",helpers::answer())}");
    let exe = format!("client{}", std::env::consts::EXE_SUFFIX);
    let out = Command::new("rustc")
        .current_dir(&p.0)
        .args([
            "--edition=2021",
            "client.rs",
            "--extern",
            "helpers=libhelpers.rlib",
            "-o",
            &exe,
        ])
        .output()
        .unwrap();
    stdout(out);
    assert_eq!(
        stdout(Command::new(p.0.join(exe)).output().unwrap()).trim(),
        "42"
    );
}

#[cfg(unix)]
#[test]
fn program_help_does_not_skip_the_chosen_rustup_toolchain() {
    use std::os::unix::fs::PermissionsExt;
    let p = Project::new("toolchain-main");
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", RUST);
    p.file("tools/rustup", "#!/bin/sh\nprintf '%s\\n' \"$@\"\n");
    fs::set_permissions(p.0.join("tools/rustup"), fs::Permissions::from_mode(0o755)).unwrap();
    let argv = stdout(
        p.cmd()
            .env("PATH", p.0.join("tools"))
            .args(["+my-toolchain", "run", "serve", "--help"])
            .output()
            .unwrap(),
    );
    assert!(
        argv.starts_with("run\nmy-toolchain\n") && argv.ends_with("\nrun\n--\nserve\n--help\n"),
        "{argv}"
    );
}

#[test]
fn rattle_libraries_are_discovered_and_never_run_as_programs() {
    let p = Project::new("rattle-lib");
    let start = p
        .cmd()
        .env("PATH", "")
        .args(["new", "--rattle", "--lib", "math"])
        .output()
        .unwrap();
    assert!(start.status.success(), "{start:?}");
    let guide = String::from_utf8(start.stderr).unwrap();
    assert!(
        guide.contains("danger check --lib") && !guide.contains("danger run"),
        "{guide}"
    );
    assert!(p.0.join("math/src/lib.rt").is_file());
    p.file("math/src/lib.rt", "pub fn twice(x: u32) -> u32 { x + x }");
    assert!(error(p.run(&["init", "math", "--rattle", "--lib"])).contains("cannot create"));
    assert!(fs::read_to_string(p.0.join("math/src/lib.rt"))
        .unwrap()
        .contains("twice"));
    let welcome = stdout(p.cmd().current_dir(p.0.join("math/src")).output().unwrap());
    assert!(
        welcome.contains("Rattle library") && !welcome.contains("danger run"),
        "{welcome}"
    );
    assert!(error(p.run(&["run", "math"])).contains("no executable"));
    for args in [
        &["check", "math", "--explorer", "mir"][..],
        &["check", "math", "--fine"],
        &["check", "math/src/lib.rt", "--max-states", "1"],
    ] {
        assert!(error(p.run(args)).contains("main function"));
    }
    assert!(error(p.run(&["build", "math", "-o", "bin"])).contains("do not link"));
    assert!(error(p.run(&["new", "--rattle", "--bin", "--lib", "other"])).contains("choose one"));
    assert!(!p.0.join("other").exists());
    p.file("app/src/main.rt", "fn main() {}");
    assert!(error(p.run(&["check", "--lib", "app"])).contains("no library"));
    p.file("rust/src/lib.rs", "pub fn rust() {}");
    assert!(error(p.run(&["init", "--rattle", "--lib", "rust"])).contains("Rust project"));
}

#[cfg(unix)]
#[test]
fn rattle_library_checks_select_the_right_source_and_require_confirmation() {
    let p = Project::new("rattle-lib-select");
    p.file("Cargo.toml", APP);
    p.file("app/src/main.rt", "fn main() {}");
    p.file("app/src/lib.rt", "pub fn a() -> u8 { 1 }");
    p.file("helper.rs", "pub fn a() -> u8 { 1 }");
    let script = p.0.join("script");
    let check = |args: &[&str]| {
        let message = stdout(
            p.cmd()
                .env("SCRIPT", &script)
                .env(
                    "DANGER_BUILD_HOST",
                    r#"cat > "$SCRIPT"; printf 'compiled\n'"#,
                )
                .args(args)
                .output()
                .unwrap(),
        );
        assert!(message.contains("No executable linked"), "{message}");
        let staged = fs::read_to_string(&script).unwrap();
        let line = staged
            .lines()
            .find(|s| s.starts_with("bash \"$dir/rattle-"))
            .unwrap();
        assert!(line.contains(" --lib "), "{line}");
        (message, line.to_string())
    };
    for args in [
        &["check", "app", "--lib"][..],
        &["build", "--lib", "app"],
        &["build", "app/src/lib.rt"],
    ] {
        let (msg, line) = check(args);
        assert!(
            msg.contains(if args[0] == "check" {
                "Type check passed"
            } else {
                "compiled without proofs"
            }),
            "{msg}"
        );
        assert!(
            line.contains("src/lib.rt") && line.contains("rattle-build.sh"),
            "{line}"
        );
    }
    let (msg, line) = check(&["build", "app", "--verdict", "--lib"]);
    assert!(line.contains("rattle-verdict.sh") && msg.contains("crate proofs checked"));
    let (_, line) = check(&[
        "build",
        "--backend",
        "rattle",
        "--lib",
        "helper.rs",
        "--edition",
        "2024",
    ]);
    assert!(
        line.contains("--edition 2024") && line.contains("helper.rs"),
        "{line}"
    );
    let denied = p
        .cmd()
        .env("DANGER_BUILD_HOST", "cat >/dev/null; echo unexpected")
        .args(["build", "app", "--lib"])
        .output()
        .unwrap();
    assert!(error(denied).contains("did not confirm"));
}

#[cfg(unix)]
#[test]
fn mir_state_limit_preserves_the_trace_and_suggests_a_retry() {
    let p = Project::new("mir-state-limit");
    p.file("main.rt", "fn main() {}");
    let run = |json: bool| {
        let mut cmd = p.cmd();
        cmd.env(
            "DANGER_BUILD_HOST",
            r#"cat >/dev/null
echo 'exploring schedules' >&2
echo 'stopped after 200001 states; the newest is reached by'
echo 'RESULT: INCOMPLETE, 200001 states, 556822 transitions'
exit 1"#,
        )
        .args(["check", "main.rt"]);
        if json {
            cmd.arg("--json");
        }
        cmd.output().unwrap()
    };
    let human = run(false);
    assert_eq!(human.status.code(), Some(2));
    let trace = String::from_utf8(human.stdout).unwrap();
    assert_eq!(trace.matches("RESULT: INCOMPLETE").count(), 1, "{trace}");
    let message = String::from_utf8(human.stderr).unwrap();
    assert!(message.contains("exploring schedules") && trace.contains("next: check again with --max-states 262144"), "{message}\n{trace}");
    let json = run(true);
    assert_eq!(json.status.code(), Some(2));
    let report = String::from_utf8(json.stdout).unwrap();
    assert_eq!(report.lines().count(), 1);
    assert!(
        report.contains(r#""outcome":"incomplete","verdict":null"#) && report.contains(r#""next":"check again with --max-states 262144""#),
        "{report}"
    );
}

#[cfg(unix)]
#[test]
fn remote_diagnostics_use_the_local_path_without_disclosing_it_to_the_host() {
    let p = Project::new("diagnostic-private");
    p.file("my work/odd name.rt", "fn main() {}");
    let shell = r#"cat > request; printf 'error: bad type\n --> /tmp/odd_name-rattle-x86_64.aA19bb/odd_name.rt:1:5\n' >&2; exit 1"#;
    let failure = p
        .cmd()
        .env("DANGER_BUILD_HOST", shell)
        .args(["build", "my work/odd name.rt"])
        .output()
        .unwrap();
    let msg = error(failure);
    assert!(msg.contains(" --> my work/odd name.rt:1:5"), "{msg}");
    assert!(!msg.contains("/tmp/odd_name-rattle-"), "{msg}");
    let sent = fs::read_to_string(p.0.join("request")).unwrap();
    assert!(!sent.contains("diagnostic-private"));
    assert!(!sent.contains("my work/"));
    let shell = r#"cat >/dev/null; printf 'error: bad type\n --> /tmp/explore-odd_name.aAbb65/odd_name.rt:2:5\n' >&2; exit 2"#;
    let result = p
        .cmd()
        .env("DANGER_BUILD_HOST", shell)
        .args(["check", "my work/odd name.rt", "--json"])
        .output()
        .unwrap();
    assert!(!result.status.success());
    let json = String::from_utf8(result.stdout).unwrap();
    assert!(json.contains("my work/odd name.rt:2:5"), "{json}");
    assert!(!json.contains("/tmp/explore-"));
}

#[cfg(unix)]
#[test]
fn linked_rattle_entries_keep_their_role_and_root_from_inside_src() {
    use std::os::unix::fs::symlink;
    let p = Project::new("linked-src");
    p.file("math/src/worker.rt", "pub fn work() {}");
    p.file(
        "shared/impl.rt",
        "mod worker; pub fn f() { worker::work() }",
    );
    p.file("shared/start.rt", "fn main() {}");
    let src = p.0.join("math/src");
    symlink("../../shared/impl.rt", src.join("lib.rt")).unwrap();
    symlink("../../shared/start.rt", src.join("main.rt")).unwrap();
    let git = |args: &[&str]| {
        assert!(Command::new("git")
            .current_dir(&p.0)
            .args(args)
            .status()
            .unwrap()
            .success());
    };
    let call = |args: &[&str]| {
        p.cmd()
            .current_dir(&src)
            .env("DANGER_BUILD_HOST", "cat > script; printf 'compiled\\n'")
            .args(args)
            .output()
            .unwrap()
    };
    git(&["init", "-q"]);
    git(&["add", "--", "math/src"]);
    assert!(error(call(&["c", "lib.rt"])).contains("symlink"));
    assert!(error(call(&["b", "main.rt"])).contains("symlink"));
    assert!(!src.join("script").exists());
    git(&["add", "--", "shared/impl.rt", "shared/start.rt"]);
    for input in ["lib.rt", "./lib.rt"] {
        let result = stdout(call(&["c", input]));
        assert!(result.contains("Type check passed"), "{result}");
        let script = fs::read_to_string(src.join("script")).unwrap();
        assert!(script.contains("base64 -d > \"$dir/crate/src/lib.rt\""));
        assert!(script.contains("tar -C \"$dir/crate\""));
        assert!(script.contains("math-rattle-x86_64."));
        assert!(!script.contains("impl.rt"));
    }
    assert!(error(call(&["b", "./main.rt"])).contains("Linux executable"));
    let script = fs::read_to_string(src.join("script")).unwrap();
    assert!(script.contains("base64 -d > \"$dir/crate/src/main.rt\""));
}

#[test]
fn standalone_rust_json_separates_type_checks_from_model_verdicts() {
    let p = Project::new("rust-check-json");
    p.file("lib.rs", "pub fn calc() -> u8 { 21 * 2 }");
    p.file("invalid.rs", "fn main() { let x: usize = false; }");
    let ok = stdout(p.run(&["check", "--json", "lib.rs"]));
    assert_eq!(ok.lines().count(), 1);
    for field in [
        r#""kind":"type_check""#,
        r#""library":true"#,
        r#""outcome":"type_checked""#,
        r#""verdict":null"#,
        r#""states":null"#,
        r#""exit_code":0"#,
    ] {
        assert!(ok.contains(field), "{ok}");
    }
    let bad = p.run(&["c", "invalid.rs", "--json"]);
    assert_eq!(bad.status.code(), Some(4));
    let json = String::from_utf8(bad.stdout).unwrap();
    assert_eq!(json.lines().count(), 1);
    assert!(
        json.contains("invalid.rs:1:") && json.contains("E0308"),
        "{json}"
    );
    assert!(
        json.contains(r#""outcome":"error""#) && json.contains(r#""verdict":null"#),
        "{json}"
    );
}

#[cfg(unix)]
#[test]
fn library_type_check_json_needs_a_real_receipt_and_retains_diagnostics() {
    let p = Project::new("rt-check-json");
    p.file("math/src/lib.rt", "pub fn calc() {}");
    let call = |shell: &str| {
        p.cmd()
            .env("DANGER_BUILD_HOST", shell)
            .args(["c", "math", "--lib", "--json"])
            .output()
            .unwrap()
    };
    let ok = stdout(call("cat >/dev/null; echo compiled"));
    for field in [
        r#""compiler":"rattle""#,
        r#""outcome":"type_checked""#,
        r#""verdict":null"#,
        r#""stdout":"""#,
    ] {
        assert!(ok.contains(field), "{ok}");
    }
    let broken = call("cat >/dev/null; echo other");
    assert_eq!(broken.status.code(), Some(4));
    assert!(String::from_utf8(broken.stdout)
        .unwrap()
        .contains("did not confirm"));
    let bad = call("cat >/dev/null; echo ' --> /tmp/math-rattle-x86_64.5BcaDE/crate/src/lib.rt:1:8' >&2; exit 17");
    assert_eq!(bad.status.code(), Some(4));
    let json = String::from_utf8(bad.stdout).unwrap();
    assert_eq!(json.lines().count(), 1);
    assert!(
        json.contains("math/src/lib.rt:1:8") && json.contains(r#""outcome":"error""#),
        "{json}"
    );
}

#[test]
fn check_and_test_discover_models_in_the_selected_workspace_member() {
    let p = Project::new("workspace-discovery");
    p.file(
        "Cargo.toml",
        "[workspace]\nmembers=['app','plain']\nresolver='2'\n",
    );
    p.file("app/Cargo.toml", APP);
    p.file("app/src/main.rs", RUST);
    p.file(
        "app/src/counter.dg",
        include_str!("../../../bench/agent/counter/counter.dg"),
    );
    p.file("plain/Cargo.toml", &APP.replace("tiny-app", "plain"));
    p.file("plain/src/main.rs", RUST);
    for args in [
        vec!["check", "-p", "tiny-app"],
        vec!["test", "--package=tiny-app"],
        vec!["c", "-ptiny-app"],
    ] {
        let out = p
            .cmd()
            .env("DANGER_TOOLCHAIN", p.0.join("missing"))
            .args(args)
            .args(["--explorer", "mir"])
            .output()
            .unwrap();
        assert!(error(out).contains("DANGER_TOOLCHAIN"));
    }
    let listed = stdout(p.run(&["test", "-ptiny-app", "--list", "--json"]));
    assert!(
        listed.contains("counter") && listed.contains(r#""planned":"#),
        "{listed}"
    );
    assert!(!p.0.join("target").exists() && !p.0.join("Cargo.lock").exists());
    stdout(p.run(&["check", "-p", "plain"]));
    stdout(p.run(&["check", "--cargo", "-p", "tiny-app"]));
    stdout(p.run(&["check", "-p", "tiny-app", "-p", "plain"]));
    stdout(p.run(&["check", "-p", "tiny-app", "--offline"]));
    assert!(stdout(p.run(&["test", "-p", "tiny-app", "small_test"])).contains("small_test"));
}

#[cfg(unix)]
#[test]
fn local_rattle_deps_stage_only_declared_modules_in_order_and_never_fallback_on_proofs() {
    let p = Project::new("rattle-deps");
    p.file("MODULE.bazel", "");
    p.file(
        "app/BUILD.bazel",
        r#"rattle_library(name = "math", deps = ["//common", "//library/std"])"#,
    );
    p.file("app/src/lib.rt", "pub fn f() -> u8 { common::answer() }");
    p.file("common/BUILD.bazel", "rattle_library(name = \"common\")");
    p.file(
        "common/src/lib.rt",
        "mod more; pub fn answer() -> u8 { more::value() }",
    );
    p.file("common/src/more.rt", "pub fn value() -> u8 { 42 }");
    p.file("common/src/private.rt", "do not stage");
    p.file("common/src/unrelated.txt", "do not stage");
    let capture = "cat > script; echo compiled";
    let run = |args: &[&str]| {
        p.cmd()
            .env("DANGER_BUILD_HOST", capture)
            .args(args)
            .output()
            .unwrap()
    };
    for args in [
        vec!["build", "app", "--rattle-deps", "--verdict"],
        vec!["build", "--rattle-deps", "app", "-r"],
    ] {
        assert!(error(run(&args)).contains("--unproved"));
        assert!(!p.0.join("script").exists());
    }
    let res = stdout(run(&["check", "--rattle-deps", "app", "--json"]));
    assert!(
        res.contains(r#""outcome":"type_checked""#) && res.contains(r#""verdict":null"#),
        "{res}"
    );
    let script = fs::read_to_string(p.0.join("script")).unwrap();
    assert!(!script.contains("rattle-deps-") && script.contains("cargo-math.XXXXXX"));
    let archive = script
        .lines()
        .skip_while(|s| !s.contains("base64 -d > \"$dir/crates.tar.gz\""))
        .skip(1)
        .take_while(|s| *s != "__DANGER_END_OF_TEXT__")
        .collect::<Vec<_>>()
        .join("\n");
    // Decode the submitted payload as data. Never execute a received script.
    let decode = if cfg!(target_os = "macos") {
        "base64 -D"
    } else {
        "base64 -d"
    };
    p.file("payload", &format!("{archive}\n"));
    let output = Command::new("sh")
        .arg("-c")
        .arg(format!(
            "mkdir sent && {decode} < payload | tar -xzf - -C sent"
        ))
        .current_dir(&p.0)
        .output()
        .unwrap();
    stdout(output);
    let sent = p.0.join("sent");
    assert_eq!(
        fs::read_to_string(sent.join("crates.tsv")).unwrap(),
        "common\tunits/common/src/lib.rt\t-\nmath\tunits/math/src/lib.rt\tcommon\n"
    );
    assert!(sent.join("units/common/src/more.rt").is_file());
    assert!(
        !sent.join("units/common/src/private.rt").exists()
            && !sent.join("units/common/src/unrelated.txt").exists()
    );
    assert!(!sent.join("units/common/BUILD.bazel").exists());
    assert!(!p.0.join("app/target").exists());
    assert_eq!(
        fs::read_dir(p.0.join("cache/danger-build/stage"))
            .unwrap()
            .count(),
        0
    );
    fs::remove_file(p.0.join("script")).unwrap();
    p.file(
        "common/BUILD.bazel",
        "rattle_library(name = \"common\", deps = select({}))",
    );
    assert!(error(run(&["check", "app", "--rattle-deps"])).contains("literal"));
    assert!(!p.0.join("script").exists());
    p.file("common/BUILD.bazel", "rattle_library(name = \"common\")");
    fs::remove_file(p.0.join("common/src/more.rt")).unwrap();
    std::os::unix::fs::symlink("private.rt", p.0.join("common/src/more.rt")).unwrap();
    assert!(error(run(&["check", "app", "--rattle-deps"])).contains("symlink"));
    assert!(!p.0.join("script").exists());
    assert_eq!(
        fs::read_dir(p.0.join("cache/danger-build/stage"))
            .unwrap()
            .count(),
        0
    );
}

#[test]
fn rattle_deps_require_a_rattle_crate() {
    let p = Project::new("rattle-deps-help");
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", RUST);
    p.file("src/lib.rt", "pub fn value() {}");
    for cmd in ["build", "run", "check"] {
        assert!(stdout(p.run(&[cmd, "--help"])).contains("--rattle-deps"));
        assert!(error(p.run(&[cmd, "--rattle-deps", "src/main.rs"])).contains("Rattle project"));
    }
    assert!(error(p.run(&["build", "--rattle-deps"])).contains("Rattle project"));
    assert!(error(p.run(&["check", "--rattle-deps", "src/lib.rt"])).contains("BUILD.bazel"));
}

#[cfg(unix)]
#[test]
fn linked_dependencies_must_stay_tracked_inside_the_same_workspace() {
    use std::os::unix::fs::symlink;
    let p = Project::new("tracked-rt-modules");
    p.file("work/MODULE.bazel", "");
    p.file(
        "work/app/BUILD.bazel",
        r#"rattle_binary(name="app",deps=["//math"])"#,
    );
    p.file("work/app/src/main.rt", "fn main() { math::answer(); }");
    p.file("work/math/BUILD.bazel", r#"rattle_library(name="math")"#);
    p.file(
        "work/math/src/lib.rt",
        "mod sum; pub fn answer() -> u8 { sum::answer() }",
    );
    p.file("work/math/src/sum/worker.rt", "pub fn value() -> u8 { 42 }");
    p.file(
        "work/shared/common.rt",
        "mod worker; pub fn answer() -> u8 { worker::value() }",
    );
    p.file("outside.rt", "pub fn secret() {}");
    let module = p.0.join("work/math/src/sum.rt");
    symlink("../../shared/common.rt", &module).unwrap();
    let git = |args: &[&str]| {
        assert!(Command::new("git")
            .current_dir(&p.0)
            .args(args)
            .status()
            .unwrap()
            .success())
    };
    git(&["init", "-q"]);
    git(&["add", "--", "work/math/src/sum.rt", "outside.rt"]);
    let run = |args: &[&str]| {
        p.cmd().env("DANGER_BUILD_HOST", r#"cat > request; echo ' --> /tmp/cargo-app.Aa12xQ/units/math/src/sum.rt:1:7' >&2; exit 1"#).args(["b","work/app","--rattle-deps"]).args(args).output().unwrap()
    };
    let invalid = || {
        assert!(error(run(&[])).contains("symlink"));
        assert!(!p.0.join("request").exists());
    };
    invalid();
    git(&["add", "--", "work/shared/common.rt"]);
    for path in [
        "work/math/src/lib.rt",
        "work/shared/common.rt",
        "work/math/BUILD.bazel",
    ] {
        assert!(error(run(&["--output", path])).contains("overwrite"));
        assert!(!p.0.join("request").exists());
    }
    let message = error(run(&[]));
    assert!(message.contains("work/math/src/sum.rt:1:7"), "{message}");
    assert!(!message.contains("danger-build/stage"), "{message}");
    fs::remove_file(p.0.join("request")).unwrap();
    fs::remove_file(&module).unwrap();
    symlink("../../../outside.rt", &module).unwrap();
    git(&["add", "--", "work/math/src/sum.rt"]);
    invalid();
    assert_eq!(
        fs::read_dir(p.0.join("cache/danger-build/stage"))
            .unwrap()
            .count(),
        0
    );
}

#[test]
fn cargo_json_preserves_package_selection_and_exit_status_without_a_schedule_verdict() {
    let p = Project::new("cargo-report");
    p.file(
        "my work/Cargo.toml",
        "[workspace]\nmembers=['a','b']\nresolver='2'\n",
    );
    p.file("my work/a/Cargo.toml", APP);
    p.file("my work/a/src/lib.rs", "pub fn value() -> u32 { 42 }");
    p.file(
        "my work/b/Cargo.toml",
        &APP.replace("tiny-app", "other-app"),
    );
    p.file("my work/b/src/main.rs", "fn main() { let n: bool = 42; }");
    let report = stdout(p.run(&["c", "--json", "my work", "--lib", "-ptiny-app", "--offline"]));
    assert_eq!(report.lines().count(), 1);
    for field in [
        r#""kind":"type_check""#,
        r#""compiler":"cargo""#,
        r#""library":true"#,
        r#""outcome":"type_checked""#,
        r#""verdict":null,"states":null"#,
        r#""exit_code":0"#,
        "Cargo.toml",
    ] {
        assert!(report.contains(field), "{report}");
    }
    let bad = p.run(&[
        "check",
        "--manifest-path=my work/Cargo.toml",
        "--workspace",
        "--locked",
        "--json",
    ]);
    assert_eq!(bad.status.code(), Some(101), "{bad:?}");
    let report = String::from_utf8(bad.stdout).unwrap();
    assert_eq!(report.lines().count(), 1);
    for field in [
        r#""exit_code":101"#,
        r#""outcome":"error""#,
        r#""library":null"#,
        "E0308",
        "main.rs:1:",
    ] {
        assert!(report.contains(field), "{report}");
    }
    let raw = stdout(p.run(&[
        "check",
        "my work",
        "-p",
        "tiny-app",
        "--message-format=json",
    ]));
    assert!(raw.contains(r#""reason":"build-finished""#), "{raw}");
    assert!(!raw.contains("type_checked"));
}

#[test]
fn json_changes_the_report_without_changing_the_checker_in_mixed_packages() {
    let p = Project::new("mixed-report");
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", RUST);
    p.file(
        "src/model.dg",
        include_str!("../../../bench/agent/counter/counter.dg"),
    );
    for args in [
        vec!["check", "--json", "--cargo"],
        vec!["check", "--cargo", "--json"],
        vec!["check", "--all-targets", "--json"],
    ] {
        let report = stdout(p.run(&args));
        assert!(report.contains(r#""compiler":"cargo""#), "{report}");
        assert!(report.contains(r#""verdict":null"#));
    }
    let report = stdout(p.run(&["check", "--json", "--explorer=local", "--module=model"]));
    assert!(report.contains(r#""outcome":"pass""#), "{report}");
    assert!(!report.contains("type_checked"));
    for flags in [
        vec!["check", "--json", "--json"],
        vec!["check", "--bin", "--json"],
        vec!["check", "--jobs", "--json"],
        vec!["check", "--manifest-path", "--json"],
        vec!["check", "--json", "--explorer=local", "--locked"],
        vec!["check", "--message-format", "short", "--json"],
        vec!["c", "--json", "--cargo", "--module", "model"],
    ] {
        let out = p.run(&flags);
        assert_eq!(out.status.code(), Some(4));
        let report = String::from_utf8(out.stdout).unwrap();
        assert_eq!(report.lines().count(), 1);
        assert!(report.contains(r#""outcome":"error""#), "{report}");
    }
}

#[test]
fn package_at_a_workspace_root_explains_cargo_and_never_implies_schedule_coverage() {
    let p = Project::new("plain-workspace");
    p.file(
        "Cargo.toml",
        &format!("[workspace]\nmembers = ['lib']\n{APP}"),
    );
    p.file("src/main.rs", RUST);
    p.file("lib/Cargo.toml", &APP.replace("tiny-app", "helper"));
    p.file("lib/src/lib.rs", "");
    let guide = stdout(p.cmd().env("PATH", "").output().unwrap());
    for part in [
        "Cargo workspace",
        "tiny-app",
        "danger check",
        "No concurrency models",
        "danger demo",
    ] {
        assert!(guide.contains(part), "{guide}");
    }
    assert!(!guide.contains("NAME") && !guide.contains("danger test --list"));
    assert!(!p.0.join("Cargo.lock").exists() && !p.0.join("target").exists());
    let checked = p.run(&["check"]);
    assert!(checked.status.success());
    let info = String::from_utf8(checked.stderr).unwrap();
    assert!(
        info.contains("Rust type check passed for tiny-app")
            && info.contains("No thread schedules")
            && info.contains("danger demo"),
        "{info}"
    );
    for args in [
        vec!["check", "--cargo"],
        vec!["check", "--quiet"],
        vec!["check", "--message-format=json"],
        vec!["check", "--workspace"],
    ] {
        let out = p.run(&args);
        assert!(out.status.success(), "{out:?}");
        assert!(!String::from_utf8_lossy(&out.stderr).contains("No thread schedules"));
    }
    p.file("src/main.rs", "fn main(){let a:u32=false;}");
    let bad = p.run(&["check"]);
    assert_eq!(bad.status.code(), Some(101));
    let error = String::from_utf8(bad.stderr).unwrap();
    assert!(error.contains("E0308") && !error.contains("type check passed"));
}

#[test]
fn ordinary_install_discovers_all_models_and_can_replay_a_fault_without_a_module_path() {
    let p = Project::new("model-workspace");
    p.file("Cargo.toml", &format!("[workspace]\nmembers=[]\n{APP}"));
    p.file(
        "src/main.rs",
        "compile_error!(\"no Cargo build for isolated models\");",
    );
    let counter = include_str!("../../../bench/agent/counter/counter.dg");
    p.file("src/queue/dispatch.dg", counter);
    p.file(
        "src/writer/window.dg",
        &counter.replace("racy", "lost_write"),
    );
    p.file("src/more.dg", "fn model() {} // expect [] => pass;");
    let guide = stdout(p.cmd().env("PATH", "").output().unwrap());
    for part in [
        "2 concurrency models",
        "queue::dispatch",
        "writer::window",
        "danger check",
        "8 checks",
        "danger check --variant racy",
        "danger check --cargo",
    ] {
        assert!(guide.contains(part), "{guide}");
    }
    assert!(!guide.contains("NAME") && !guide.contains("more.dg"));
    assert!(!guide.contains("--explorer local"), "{guide}");
    let configured = stdout(
        p.cmd()
            .env("PATH", "")
            .env("DANGER_BUILD_HOST", "exit 97")
            .output()
            .unwrap(),
    );
    for part in [
        "Explore all models locally",
        "No Rattle setup needed",
    ] {
        assert!(configured.contains(part), "{configured}");
    }
    assert!(!p.0.join("cache").exists() && !p.0.join("target").exists());
    let plan = stdout(
        p.cmd()
            .env("PATH", "")
            .args(["test", "--list", "--json"])
            .output()
            .unwrap(),
    );
    assert!(plan.contains(r#""explorer":"local","outcome":"planned","exit_code":0,"planned":8"#), "{plan}");
    assert!(!p.0.join("Cargo.lock").exists() && !p.0.join("cache").exists());
    let doctor = stdout(p.run(&["doctor"]));
    assert!(
        doctor.contains("locally") && !doctor.contains("require Rattle"),
        "{doctor}"
    );
    let text = stdout(p.run(&["check"]));
    assert!(
        text.contains("2 of 2 models passed") && text.matches("15 states").count() == 2,
        "{text}"
    );
    let json = stdout(p.run(&["c", "--json", "--fine"]));
    assert_eq!(json.lines().count(), 1);
    assert!(
        json.contains(r#""kind":"model_checks""#)
            && json.contains(r#""complete":true"#)
            && json.matches(r#""--fine""#).count() == 2,
        "{json}"
    );
    let matched = stdout(p.run(&["test", "--json"]));
    assert!(matched.contains(r#""passed":8,"failed":0"#), "{matched}");
    assert!(stdout(p.run(&["check", "--module", "window", "--json"])).contains("writer::window"));
    let bad = p.run(&["check", "--variant", "racy", "--json"]);
    assert_eq!(bad.status.code(), Some(1));
    let result = String::from_utf8(bad.stdout).unwrap();
    assert!(
        result.contains(r#""module":"queue::dispatch""#)
            && result.contains("violates nothing_lost"),
        "{result}"
    );
    let human = p.run(&["check", "--max-states=8"]);
    assert_eq!(human.status.code(), Some(2));
    let hint = String::from_utf8(human.stdout).unwrap();
    assert_eq!(
        hint.matches("No verdict. Try a higher state limit").count(),
        2,
        "{hint}"
    );
    let retry = hint
        .lines()
        .find_map(|line| line.split_once("with danger ").map(|(_, args)| args))
        .unwrap();
    assert!(
        retry.ends_with("--module queue::dispatch --max-states 16"),
        "{hint}"
    );
    let verbose = p.run(&["check", "--max-states=8", "--verbose"]);
    assert_eq!(verbose.status.code(), Some(2));
    assert!(String::from_utf8(verbose.stdout).unwrap().contains("stopped after"));
    stdout(p.run(&retry.split_whitespace().collect::<Vec<_>>()));
    let small = p.run(&["check", "--max-states=1", "--json"]);
    assert_eq!(small.status.code(), Some(2));
    let report = String::from_utf8(small.stdout).unwrap();
    assert!(
        report.contains(r#""complete":false"#)
            && report.matches(r#""outcome":"incomplete""#).count() == 3,
        "{report}"
    );
    p.file("src/other/dispatch.dg", counter);
    for flag in [["--module", "dispatch"], ["--variant", "racy"]] {
        let info = error(p.run(&["check", flag[0], flag[1]]));
        assert!(
            info.contains("queue::dispatch") && info.contains("other::dispatch"),
            "{info}"
        );
    }
    assert!(error(p.run(&["check", "--variant", "typo"])).contains("lost_write"));
    assert!(!p.0.join("Cargo.lock").exists());
}

#[test]
fn all_models_check_keeps_failures_failures_even_if_expected_and_continues() {
    let p = Project::new("mixed-defaults");
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", RUST);
    let counter = include_str!("../../../bench/agent/counter/counter.dg");
    p.file(
        "src/broken.dg",
        &counter
            .replace("if racy {", "if !racy {")
            .replace("expect [] => pass;", "expect [] => violates nothing_lost;")
            .replace(
                "expect [racy] => violates nothing_lost;",
                "expect [racy] => pass;",
            ),
    );
    p.file("src/good.dg", counter);
    let out = p.run(&["check", "--json"]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let report = String::from_utf8(out.stdout).unwrap();
    assert!(
        report.contains(r#""passed":1,"failed":1,"complete":true"#)
            && report.contains("violates nothing_lost")
            && report.contains("Counterexample"),
        "{report}"
    );
    p.file("src/broken.dg", "proc worker { store unknown = 1; }");
    let out = p.run(&["check", "--json"]);
    assert_eq!(out.status.code(), Some(4));
    let report = String::from_utf8(out.stdout).unwrap();
    assert!(
        report.contains(r#""passed":1,"failed":1,"complete":false"#)
            && report.contains("broken.dg"),
        "{report}"
    );
    assert_eq!(report.lines().count(), 1);
}

#[test]
fn users_can_preview_a_mir_only_model_before_setting_up_the_host() {
    let p = Project::new("preflight-mir");
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", RUST);
    p.file(
        "src/work_queue.dg",
        "shared x: u8 = 0;\nfn submit(n: u8) -> u8 { if n == 0 { return 0; } store x = n; submit(n - 1) }\nproc p { let k: u8 = submit(2); }\ninvariant c: x < 3;\nexpect [] => pass;\n",
    );
    let show = stdout(p.cmd().env("PATH", "").output().unwrap());
    assert!(
        show.contains("needs Rattle") && show.contains("danger test --list"),
        "{show}"
    );
    let configured = stdout(
        p.cmd()
            .env("PATH", "")
            .env("DANGER_BUILD_HOST", "exit 97")
            .output()
            .unwrap(),
    );
    assert!(
        configured.contains("with Rattle where one needs its package") && !configured.contains("--explorer local"),
        "{configured}"
    );
    let plan = stdout(
        p.cmd()
            .env("PATH", "")
            .args(["test", "--list", "--json"])
            .output()
            .unwrap(),
    );
    let planned = plan
        .split("\"planned\":")
        .nth(1)
        .and_then(|tail| tail.split(&[',', '}'][..]).next().and_then(|v| v.parse::<usize>().ok()));
    assert!(
        plan.contains(r#""explorer":"mir""#)
            && plan.contains(r#""planned":"#)
            && planned.is_some(),
        "{plan}"
    );
    let failure = error(p.run(&["check"]));
    assert!(
        failure.contains("submit")
            && failure.contains("danger doctor")
            && !failure.contains("Checking work_queue locally"),
        "{failure}"
    );
    assert!(!p.0.join("target").exists() && !p.0.join("cache").exists());
}

#[test]
fn fresh_clone_explains_only_uninitialized_path_dependencies() {
    let p = Project::new("submodules");
    p.file(
        "Cargo.toml",
        r#"[package]
name = "app"
version = "1.0.0"
edition = "2021"
[dependencies]
small = { path = "vendor/kit/small", optional = true }
# extras = { path = "vendor/extras" }
"#,
    );
    p.file("src/main.rs", "fn main() {}");
    p.file(".git/HEAD", "ref: refs/heads/main");
    p.file(".gitmodules", "[submodule \"small\"]\n path = vendor/kit\n[submodule \"extras\"]\n path = vendor/extras\n");
    let hint = "git submodule update --init -- vendor/kit";
    let welcome = stdout(p.cmd().env("PATH", "").output().unwrap());
    let failure = error(p.run(&["check"]));
    for text in [welcome, failure] {
        assert!(
            text.contains(hint) && !text.contains("vendor/extras"),
            "{text}"
        );
    }
    assert!(!p.0.join("vendor").exists());
    let raw = error(p.run(&["check", "--cargo"]));
    assert!(!raw.contains(hint));
    p.file("vendor/kit/small/Cargo.toml", "");
    assert!(!stdout(p.run(&[])).contains("submodule update"));
}

#[test]
fn shared_helpers_are_portable_and_deleting_one_never_uses_the_cache() {
    let p = Project::new("helpers");
    p.file(
        "inputs/jobs.dg",
        r#"#[path = "rules/queue.dg"]
pub mod queue;
shared job: usize = 0;
proc Worker { store job = queue::first(); }
invariant priority: job < 2;
expect [] => pass;
"#,
    );
    let helper = "inputs/rules/queue.dg";
    p.file(
        helper,
        "//! Chosen under the queue lock.\npub fn first() -> usize { 1 } // trailing comment",
    );
    let emit = || p.run(&["emit", "inputs/jobs.dg"]);
    let folder = PathBuf::from(stdout(emit()).trim());
    for file in ["jobs.rs", "src/check.rs"] {
        let contents = fs::read_to_string(folder.join(file)).unwrap();
        assert!(
            contents.contains("pub mod queue {")
                && contents.contains("pub fn first() -> usize { 1 }")
        );
        assert!(!contents.contains("rules/queue.dg"));
    }
    p.file(helper, "pub fn first() -> usize { 7 }");
    stdout(emit());
    assert!(fs::read_to_string(folder.join("src/check.rs"))
        .unwrap()
        .contains("usize { 7 }"));
    fs::remove_file(p.0.join(helper)).unwrap();
    let missing = error(emit());
    assert!(
        missing.contains("jobs.dg:1") && missing.contains("queue.dg"),
        "{missing}"
    );
    p.file(
        "inputs/bad.dg",
        "#[path = \"../outside.rs\"] mod helper;\nproc Job {}\nexpect [] => pass;",
    );
    assert!(error(p.run(&["emit", "inputs/bad.dg"])).contains("under the model"));
    #[cfg(unix)]
    {
        p.file("outside.rs", "pub fn first() -> usize { 9 }");
        std::os::unix::fs::symlink(p.0.join("outside.rs"), p.0.join(helper)).unwrap();
        assert!(error(emit()).contains("under the model"));
    }
}

#[cfg(unix)]
#[test]
fn package_check_and_test_each_build_once_without_mixing_variants_or_reusing_a_failed_binary() {
    use std::os::unix::fs::PermissionsExt;
    let p = Project::new("batch models");
    p.file("Cargo.toml", APP);
    p.file(
        "src/main.rs",
        "compile_error!(\"must not build the Rust application\");",
    );
    let counter = include_str!("../../../bench/agent/counter/counter.dg");
    p.file("src/in/count.dg", counter);
    p.file("src/out/count.dg", &counter.replace("racy", "different"));
    p.file(
        "tools/cargo",
        r#"#!/bin/sh
printf '%s\n' "$1" >> "$calls"
exec "$real_cargo" "$@"
"#,
    );
    fs::set_permissions(p.0.join("tools/cargo"), fs::Permissions::from_mode(0o755)).unwrap();
    let mut paths = vec![p.0.join("tools")];
    paths.extend(std::env::split_paths(&std::env::var_os("PATH").unwrap()));
    let run = |command: &str, cargo: &str| {
        let log = p.0.join("calls");
        fs::write(&log, "").unwrap();
        let out = p
            .cmd()
            .env("PATH", std::env::join_paths(&paths).unwrap())
            .env("real_cargo", env!("CARGO"))
            .env("calls", &log)
            .args([command, "--json"])
            .output()
            .unwrap();
        assert_eq!(fs::read_to_string(log).unwrap(), cargo, "{out:?}");
        out
    };
    for command in ["check", "test", "check"] {
        let result = stdout(run(command, ""));
        let count = if command == "test" { 8 } else { 2 };
        assert!(
            result.contains(&format!(r#""passed":{count},"failed":0"#)),
            "{result}"
        );
    }
    // Rust diagnostics happen after Danger's front end. Keep the healthy
    // sibling's result, never the broken checker's old executable.
    p.file(
        "src/in/count.dg",
        &format!("fn invalid() -> usize {{ false }}\n{counter}"),
    );
    let failure = run("check", "");
    assert_eq!(failure.status.code(), Some(4), "{failure:?}");
    let json = String::from_utf8(failure.stdout).unwrap();
    assert!(
        json.contains(r#""passed":1,"failed":1,"complete":false"#)
            && json.contains("src/in/count.dg:1: mismatched types"),
        "{json}"
    );
    p.file("src/in/count.dg", counter);
    assert!(stdout(run("check", "")).contains(r#""passed":2"#));
    assert!(!p.0.join("Cargo.lock").exists() && !p.0.join("target").exists());
}

#[test]
fn missing_cargo_has_one_actionable_message_for_the_entire_package() {
    let p = Project::new("no-cargo-batch");
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", RUST);
    for file in ["src/a.dg", "src/b.dg"] {
        p.file(
            file,
            include_str!("../../../bench/agent/counter/counter.dg"),
        );
    }
    let msg = error(p.cmd().env("PATH", "").arg("check").output().unwrap());
    assert_eq!(msg.matches("rustup.rs").count(), 1, "{msg}");
    assert!(msg.contains("danger demo"), "{msg}");
}

#[cfg(unix)]
#[test]
fn doctor_only_warns_about_different_builds_and_never_executes_them() {
    use std::os::unix::fs::PermissionsExt;
    let p = Project::new("doctor-duplicates");
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", RUST);
    let script = "#!/bin/sh\ntouch executed\n#".to_owned() + &"a".repeat(20_000);
    let mut paths = Vec::new();
    for name in ["one", "two"] {
        let file = format!("{name}/danger");
        p.file(&file, &script);
        fs::set_permissions(p.0.join(file), fs::Permissions::from_mode(0o755)).unwrap();
        paths.push(p.0.join(name));
    }
    paths.extend(
        std::env::split_paths(&std::env::var_os("PATH").unwrap())
            .filter(|dir| !dir.join("danger").is_file()),
    );
    let check = || {
        stdout(
            p.cmd()
                .env("PATH", std::env::join_paths(&paths).unwrap())
                .args(["doctor", "--json"])
                .output()
                .unwrap(),
        )
    };
    assert!(!check().contains("two/danger"));
    let mut other = script;
    other.pop();
    other.push('b');
    p.file("two/danger", &other);
    let report = check();
    assert!(
        report.contains("two/danger") && report.contains("one/danger"),
        "{report}"
    );
    assert!(!p.0.join("executed").exists());
}

#[test]
fn a_new_rust_user_can_follow_the_suggested_commands_through_an_expected_failure() {
    let p = Project::new("first-steps");
    p.file("Cargo.toml", APP);
    p.file("src/main.rs", RUST);
    p.file("src/counter.rs", "fn existing() {}");
    let guide = stdout(p.cmd().env("PATH", "").output().unwrap());
    let save = "danger example counter -o src/counter_model.dg";
    assert!(guide.contains(save), "{guide}");
    let checked = p.run(&["check"]);
    assert!(checked.status.success());
    let text = String::from_utf8(checked.stderr).unwrap();
    assert!(
        text.contains(save) && text.contains("No thread schedules"),
        "{text}"
    );
    assert!(!p.0.join("src/counter_model.dg").exists());
    let copy = p.run(&["example", "counter", "-o", "src/counter_model.dg"]);
    assert!(copy.status.success());
    let hints = String::from_utf8(copy.stderr).unwrap();
    assert!(
        hints.contains("danger check src/counter_model.dg --variant racy"),
        "{hints}"
    );
    let result = stdout(p.run(&["check"]));
    assert!(
        result.contains("RESULT: PASS") && result.contains("1 invariant"),
        "{result}"
    );
    let fault = p.run(&["check", "--variant", "racy"]);
    assert_eq!(fault.status.code(), Some(1));
    let detail = String::from_utf8(fault.stderr).unwrap();
    assert!(
        detail.contains("expects `violates nothing_lost` for racy")
            && detail.contains("danger test src/counter_model.dg"),
        "{detail}"
    );
    let trace = String::from_utf8(fault.stdout).unwrap();
    assert!(
        trace.contains("Counterexample") && !trace.contains("Fix the program"),
        "{trace}"
    );
    assert!(stdout(p.run(&["test"])).contains("4 matched, 0 failed"));
    assert_eq!(
        fs::read_to_string(p.0.join("src/counter.rs")).unwrap(),
        "fn existing() {}"
    );
}

/// The scripted host always passes, so what comes back is the front end's own judgment.
#[cfg(unix)]
#[test]
fn a_mir_pass_does_not_stand_on_relaxed_accesses_that_race() {
    let p = Project::new("relaxed-mir");
    p.file("response", &format!("{RULES}\nRESULT: PASS, 99 states, 245 transitions\n"));
    let model = |flag: &str, data: &str| format!(
        "shared data: u64 = 0; shared flag: bool = false;\n\
         proc w {{ store{data} data = 42; store{flag} flag = true; }}\n\
         proc r {{ load@acquire flag until |v| v; let d = load{data} data; assert!(d == 42); }}\n\
         expect [] => pass;"
    );
    let run = |name: &str, args: &[&str]| {
        let output = p.cmd()
            .env("DANGER_BUILD_HOST", "cat > /dev/null; cat response")
            .args(["check", name, "--explorer", "mir"]).args(args).output().unwrap();
        (output.status.code(), String::from_utf8(output.stdout).unwrap())
    };
    p.file("relaxed.dg", &model("@relaxed", "@relaxed"));
    let (code, text) = run("relaxed.dg", &[]);
    assert_eq!(code, Some(3), "{text}");
    assert!(text.contains("RESULT: REFUSED, 99 states") && text.contains("this `let d` at line 3") && !text.contains("RESULT: PASS"), "{text}");
    let (_, json) = run("relaxed.dg", &["--json"]);
    assert!(json.contains(r#""outcome":"refused","verdict":null,"states":99"#), "{json}");
    p.file("mixed.dg", &model("@release", "@relaxed"));
    assert_eq!(run("mixed.dg", &[]).0, Some(3));
    p.file("release.dg", "shared x: u8 = 0; proc w { store@release x = 1; store x = 2; }");
    let (code, text) = run("release.dg", &[]);
    assert!(code == Some(3) && text.contains("a `@release` at line 1 beside a sequentially consistent operation"), "{text}");
    p.file("plain.dg", "shared x: u8 = 0; proc w { store x = 1; }");
    let (code, text) = run("plain.dg", &[]);
    assert!(code == Some(0) && text.contains("RESULT: PASS"), "{text}");
    for (name, body, wanted) in [
        ("loose.rs", "x.store(1, Relaxed)", 3),
        ("spin.rs", "x.swap(1, Ordering::Acquire)", 3),
        ("exchange.rs", "x.compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire)", 0),
        ("ordered.rs", "x.store(1, Ordering::Release)", 0),
        ("chooses.rs", "std::danger::choose(0..3)", 3),
    ] {
        p.file(name, &format!("fn main() {{ let _ = {body}; }}"));
        let (code, text) = run(name, &[]);
        assert_eq!(code, Some(wanted), "{name}: {text}");
    }

    p.file("response", "INVARIANT VIOLATED: `safe`\nRESULT: FAIL, 9 states\n");
    let output = p.cmd().env("DANGER_BUILD_HOST", "cat > /dev/null; cat response; exit 1")
        .args(["check", "relaxed.dg", "--explorer", "mir", "--json"]).output().unwrap();
    let json = String::from_utf8(output.stdout).unwrap();
    assert!(json.contains(r#""outcome":"fail","verdict":"violates safe""#), "{json}");
}

/// What stopped agents who had read only the language page.
#[test]
fn a_model_written_from_the_language_page_gets_answers_it_can_use() {
    let p = Project::new("first-model");
    let said = |args: &[&str]| {
        let run = p.cmd().args(args).output().unwrap();
        (run.status.code(), format!("{}{}", String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr)))
    };
    let bank = |verdict: &str| {
        format!(
            "variant wrong_order; shared bank: [Mutex<i64>; 3] = [2; 3];
            proc teller[t in 0..2] {{
                let a: usize = choose(0..3); let b: usize = choose(0..3);
                if a != b {{
                    let first: usize = if a < b || wrong_order {{ a }} else {{ b }};
                    let second: usize = a + b - first;
                    lock from = bank[first] {{ lock to = bank[second] {{ *from -= 1; *to += 1; }} }}
                }}
            }}
            invariant kept: bank[0] + bank[1] + bank[2] == 6;
            expect [] => pass; expect [wrong_order] => {verdict};"
        )
    };
    p.file("bank.dg", &bank("deadlock"));
    let (code, text) = said(&["test", "bank.dg"]);
    assert_eq!(code, Some(0), "{text}");
    p.file("named.dg", &bank("violates deadlock"));
    let (code, text) = said(&["test", "named.dg"]);
    assert!(code == Some(4) && text.contains("write `=> deadlock`"), "{text}");

    let mail = |claim: &str| {
        format!(
            "variant unordered; #[derive(Clone, Copy)] enum Msg {{ Add }} shared x: u8 = 0;
            proc adder daemon mailbox<Msg> {{ let mut seen: u8 = 0; loop {{ receive {{ Msg::Add => {{ seen = 1; store x = seen; }} }} }} }}
            proc boss {{ if unordered {{ send to adder: Msg::Add; }} send to adder: Msg::Add; }}
            invariant small: {claim}; lemma helps: x <= 1;"
        )
    };
    p.file("mail.dg", &mail("x < 2 && adder[0].seen < 2"));
    let (code, text) = said(&["check", "mail.dg", "--json"]);
    assert!(code == Some(0) && text.contains(r#""not_checked":"`helps` is a lemma"#), "{text}");
    p.file("alone.dg", &mail("x < 2 && adder.seen < 2"));
    let (code, text) = said(&["check", "alone.dg"]);
    assert_eq!(code, Some(0), "{text}");
    p.file("set.dg", "shared x: u8 = 0; proc p[i in 0..1] { let mut seen: u8 = 0; seen = load x; store x = seen; } invariant c: p.seen < 2;");
    for command in ["check", "prove"] {
        let (code, text) = said(&[command, "set.dg"]);
        assert!(code != Some(0) && text.contains("write `p[0].seen`"), "{text}");
    }

    let (_, page) = said(&["help", "agents"]);
    assert!(page.contains("](https://github.com/JackDanger/danger/blob/main/docs/") && !page.contains("](docs/") && !page.contains("CONTRIBUTING"));
}

#[test]
fn a_reader_who_stops_reading_ends_the_command_quietly() {
    let p = Project::new("closed-pipe");
    p.file("one.dg", "shared x: u8 = 0; proc p { store x = 1; } invariant c: x < 2;");
    let mut child = p.cmd().args(["check", "one.dg"]).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn().unwrap();
    drop(child.stdout.take());
    let out = child.wait_with_output().unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stderr).matches("panicked").count(), 0, "{}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn a_runtime_that_this_binary_was_not_built_with_is_refused() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let other = std::env::temp_dir().join(format!("danger-cli-other-runtime-{}", std::process::id()));
    let rt = other.join("crates").join("danger-rt");
    fs::create_dir_all(rt.join("src")).unwrap();
    fs::copy(root.join("crates/danger-rt/Cargo.toml"), rt.join("Cargo.toml")).unwrap();
    fs::write(rt.join("src/lib.rs"), "pub struct Older;\n").unwrap();
    fs::write(other.join("m.dg"), "shared x: u8 = 0;\nproc p { store x = 1; }\ninvariant small: x <= 1;\n").unwrap();
    let out = start::danger().current_dir(&other).env("DANGER_HOME", &other).args(["check", "m.dg"]).output().unwrap();
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let _ = fs::remove_dir_all(&other);
    assert!(!out.status.success(), "{text}");
    assert!(text.contains("is not the one this danger was built with"), "{text}");
}

#[test]
fn a_check_of_one_claim_judges_only_that_claim() {
    let dir = std::env::temp_dir().join(format!("danger-cli-check-only-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("m.dg"), "shared x: u8 = 0;\nproc p { store x = 1; store x = 2; }\ninvariant small: x <= 1;\ninvariant byte: x <= 2;\n").unwrap();
    let run = |args: &[&str]| {
        let out = start::danger().current_dir(&dir).args(args).output().unwrap();
        (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    let (ok, text) = run(&["check", "m.dg"]);
    assert!(!ok && text.contains("small"), "{text}");
    let (ok, text) = run(&["check", "m.dg", "--only", "byte"]);
    assert!(ok && text.contains("1 invariant"), "only `byte` is judged: {text}");
    let (ok, text) = run(&["check", "m.dg", "--only", "nope"]);
    assert!(!ok && text.contains("--only nope: no claim has that name"), "{text}");
    let (ok, text) = run(&["check", "m.dg", "--only", "byte", "--prove"]);
    assert!(!ok && text.contains("danger prove FILE.dg --only CLAIM"), "{text}");
    let (ok, text) = run(&["test", "m.dg", "--only", "byte"]);
    assert!(!ok && text.contains("`danger test` runs every `expect`"), "{text}");
    let _ = fs::remove_dir_all(&dir);
}

/// A spec's claim is named for `--only` as an `expect` names it, `SPEC.CLAIM`, or by its name alone.
#[test]
fn a_check_of_one_claim_takes_a_spec_claim_by_its_spec_name() {
    let dir = std::env::temp_dir().join(format!("danger-cli-check-only-spec-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let spec = "spec Table {\n    var a: u64 = 0;\n    action t() when a < 3 { a = a + 1; }\n    invariant small: a < 2;\n    invariant within: a < 5;\n}\nexpect [] spec Table => violates Table.small;\n";
    fs::write(dir.join("m.dg"), spec).unwrap();
    let run = |args: &[&str]| {
        let out = start::danger().current_dir(&dir).args(args).output().unwrap();
        (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    let (ok, text) = run(&["check", "m.dg", "--spec", "Table", "--only", "Table.within"]);
    assert!(ok, "only `Table.within` is judged: {text}");
    let (ok, text) = run(&["check", "m.dg", "--spec", "Table", "--only", "within"]);
    assert!(ok, "{text}");
    let (ok, text) = run(&["check", "m.dg", "--spec", "Table", "--only", "Table.small"]);
    assert!(!ok && text.contains("small"), "{text}");
    let (ok, text) = run(&["check", "m.dg", "--spec", "Table", "--only", "Other.small"]);
    assert!(!ok && text.contains("--only Other.small: no claim has that name") && text.contains("`SPEC.CLAIM`"), "{text}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn emit_functions_writes_the_functions_alone() {
    let dir = std::env::temp_dir().join(format!("danger-cli-emit-functions-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("m.dg"), "param N: u64 = 3;\nvariant fast;\nconst W: usize = 4;\nfn step(st: [u64; W]) -> [u64; W] { let mut o: [u64; W] = st; o[0] = st[1].saturating_add(N); o }\nshared x: u64 = 0;\nproc p { let a: [u64; W] = step([0; W]); store x = a[0]; }\ninvariant small: x <= N;\n").unwrap();
    let out = start::danger().current_dir(&dir).args(["emit", "m.dg", "--functions", "-o", "f.rs"]).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let text = fs::read_to_string(dir.join("f.rs")).unwrap();
    assert!(text.contains("pub const N: u64 = 3;") && text.contains("fn step") && text.contains("cfg!(feature = \"fast\")"), "{text}");
    assert!(!text.contains("danger_rt") && !text.contains("proc ") && !text.contains("derive"), "{text}");
    fs::write(dir.join("c.dg"), "fn pick() -> u64 { choose(0..3) }\nshared x: u64 = 0;\nproc p { store x = pick(); }\n").unwrap();
    let out = start::danger().current_dir(&dir).args(["emit", "c.dg", "--functions"]).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    assert!(out.status.success() && !text.contains("fn pick"), "a function that only a model can run is left out: {text}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_claim_digest_keeps_through_edits_its_slice_does_not_reach() {
    let p = Project::new("claim-digest");
    let program = "shared x: u8 = 0;\nfn low(v: u8) -> bool { v <= LOW }\nconst LOW: u8 = 2;\nfn high(v: u8) -> bool { v < 9 }\n\
                   proc a[i in 0..2] { fetch x += 1; }\ninvariant two: low(x);\ninvariant nine: high(x);\n";
    let digests = |text: &str| {
        p.file("pair.dg", text);
        let out = stdout(p.run(&["digest", "pair.dg", "--claims", "--json", "--", "--max-states", "100"]));
        assert!(out.contains("\"command\":\"digest\"") && out.contains("\"claim\":\"@run\""), "{out}");
        let get = |claim: &str| {
            let at = out.find(&format!("\"claim\":\"{claim}\"")).unwrap();
            let from = at + out[at..].find("\"digest\":\"").unwrap() + 10;
            out[from..from + 64].to_string()
        };
        (get("two"), get("nine"))
    };
    let (two, nine) = digests(program);
    // `nine` reaches only high(); a comment changes nothing.
    assert_eq!(digests(&program.replace("v <= LOW", "v <= /* the bound */ LOW")), (two.clone(), nine.clone()));
    let edited = digests(&program.replace("v < 9", "v < 8"));
    assert_eq!(edited.0, two);
    assert_ne!(edited.1, nine);
    // `two` reaches LOW through low(); a process edit moves both.
    let edited = digests(&program.replace("LOW: u8 = 2", "LOW: u8 = 3"));
    assert_ne!(edited.0, two);
    assert_eq!(edited.1, nine);
    let edited = digests(&program.replace("fetch x += 1;", "fetch x += 1; fetch x += 0;"));
    assert!(edited.0 != two && edited.1 != nine);
    let bad = p.run(&["digest", "pair.dg", "--claim", "nope"]);
    assert!(!bad.status.success() && String::from_utf8_lossy(&bad.stderr).contains("no claim `nope`"));
}

#[test]
fn a_recorded_check_carries_through_a_step_it_never_dispatched() {
    let p = Project::new("record-calls");
    let program = "param SCEN: u64 = 0;\nfn step_a(x: u64) -> u64 { x + 1 }\nfn step_b(x: u64) -> u64 { x + 2 }\nfn helper(x: u64) -> u64 { x }\n\
                   fn step_of(p: u64, x: u64) -> u64 { if p == 0 { step_a(helper(x)) } else { step_b(x) } }\n\
                   spec S {\n    var x: u64 = 0;\n    var p: u64 = SCEN;\n    action go() when x < 3 { x = step_of(p, x); }\n    invariant small: x < 10;\n}\n\
                   model a { SCEN = 0; }\nmodel b { SCEN = 1; }\n";
    p.file("t.dg", program);
    let refused = p.run(&["check", "t.dg", "--spec", "S", "--model", "a", "--record-calls", "a.calls"]);
    assert!(!refused.status.success() && String::from_utf8_lossy(&refused.stderr).contains("--explorer local"));
    for model in ["a", "b"] {
        let out = p.run(&["check", "t.dg", "--spec", "S", "--model", model, "--explorer", "local", "--record-calls", &format!("{model}.calls")]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    }
    let sidecar = fs::read_to_string(p.0.join("a.calls")).unwrap();
    assert!(sidecar.contains("called step_a ") && !sidecar.contains("called step_b ") && sidecar.contains("claim small "), "{sidecar}");
    let carries = |sidecar: &str, text: &str| {
        p.file("e.dg", text);
        let out = p.run(&["digest", "--carry", sidecar, "e.dg"]);
        assert!(matches!(out.status.code(), Some(0 | 1)), "{}", String::from_utf8_lossy(&out.stderr));
        out.status.success()
    };
    let b_edit = program.replace("x + 2 }", "x + 5 }");
    assert!(carries("a.calls", &b_edit), "model a never dispatches step_b");
    assert!(!carries("b.calls", &b_edit), "model b does");
    assert!(!carries("a.calls", &program.replace("x + 1 }", "x + 4 }")));
    assert!(!carries("a.calls", &program.replace("fn helper(x: u64) -> u64 { x }", "fn helper(x: u64) -> u64 { step_b(x) - 2 }")));
    assert!(carries("a.calls", &program.replace("fn step_a(", "// the insert\nfn step_a(")));
}

#[test]
fn a_recorded_check_carries_through_a_scenario_it_never_runs() {
    let p = Project::new("record-calls-fold");
    // turn() dispatches on the param itself: every model calls it.
    let program = "param SCEN: u64 = 0;\nvariant leak;\nfn turn(x: u64) -> u64 {\n    if SCEN == 1 { return x + 2; }\n    if leak { return x + 9; }\n    x + 1\n}\n\
                   spec S {\n    var x: u64 = 0;\n    action go() when x < 3 { x = turn(x); }\n    invariant small: x < 10;\n}\n\
                   model a { SCEN = 0; }\nmodel b { SCEN = 1; }\n";
    p.file("t.dg", program);
    for model in ["a", "b"] {
        let out = p.run(&["check", "t.dg", "--spec", "S", "--model", model, "--explorer", "local", "--record-calls", &format!("{model}.calls")]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    }
    let sidecar = fs::read_to_string(p.0.join("a.calls")).unwrap();
    assert!(sidecar.contains("called turn ") && sidecar.contains("\nslices v2\n"), "{sidecar}");
    let carries = |sidecar: &str, text: &str, from: Option<&str>| {
        p.file("e.dg", text);
        let mut args = vec!["digest", "--carry", sidecar, "e.dg"];
        args.extend(from.map(|f| ["--from", f]).into_iter().flatten());
        let out = p.run(&args);
        assert!(matches!(out.status.code(), Some(0 | 1)), "{}", String::from_utf8_lossy(&out.stderr));
        out.status.success()
    };
    // Scenario 1's branch, a new scenario and the variant's branch: model a runs none of them.
    let unrelated = program.replace("x + 2; }", "x + 3; }").replace("    x + 1\n", "    if SCEN == 7 { return 0; }\n    x + 1\n").replace("x + 9", "x + 8");
    assert!(carries("a.calls", &unrelated, None), "model a never runs these branches");
    assert!(!carries("b.calls", &unrelated, None), "model b runs the first");
    // What model a runs.
    let related = program.replace("    x + 1\n", "    x + 2\n");
    assert!(!carries("a.calls", &related, None));
    assert!(!carries("a.calls", &program.replace("if SCEN == 1 {", "if SCEN <= 1 {"), None));
    // With --from, the recorded file is read again: the same answers.
    assert!(carries("a.calls", &unrelated, Some("t.dg")));
    assert!(!carries("a.calls", &related, Some("t.dg")));
    // A --from that is not the file the check read carries nothing.
    p.file("other.dg", &related);
    assert!(!carries("a.calls", &related, Some("other.dg")));
}

#[test]
fn a_recorded_proof_carries_through_a_function_the_prover_never_read() {
    let p = Project::new("record-calls-prove");
    let program = "variant bug;\nfn step_a(x: u64) -> u64 { x + 1 }\nfn step_b(x: u64) -> u64 { x + 2 }\n\
                   fn step_of(x: u64) -> u64 { if bug { step_b(x) } else { step_a(x) } }\n\
                   spec S {\n    var x: u64 = 0;\n    action go() when x < 3 { x = step_of(x); }\n    invariant small: x <= 3;\n}\n";
    p.file("t.dg", program);
    let out = p.run(&["prove", "t.dg", "--spec", "S", "--cases", "--record-calls", "a.calls"]);
    assert!(out.status.success(), "{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let sidecar = fs::read_to_string(p.0.join("a.calls")).unwrap();
    assert!(sidecar.contains("\nmode prove\n") && sidecar.contains("called step_a ") && !sidecar.contains("called step_b "), "{sidecar}");
    let carries = |sidecar: &str, text: &str| {
        p.file("e.dg", text);
        let out = p.run(&["digest", "--carry", sidecar, "e.dg"]);
        assert!(matches!(out.status.code(), Some(0 | 1)), "{}", String::from_utf8_lossy(&out.stderr));
        out.status.success()
    };
    assert!(carries("a.calls", &program.replace("x + 2 }", "x + 9 }")), "prover never read step_b");
    assert!(!carries("a.calls", &program.replace("x + 1 }", "x + 9 }")), "prover read step_a");

    let check_prove = p.run(&["check", "t.dg", "--spec", "S", "--prove", "--record-calls", "c.calls"]);
    assert!(check_prove.status.success(), "{}{}", String::from_utf8_lossy(&check_prove.stdout), String::from_utf8_lossy(&check_prove.stderr));
    let sidecar2 = fs::read_to_string(p.0.join("c.calls")).unwrap();
    assert!(sidecar2.contains("\nmode prove\n") && sidecar2.contains("called step_a ") && !sidecar2.contains("called step_b "), "{sidecar2}");
    assert!(carries("c.calls", &program.replace("x + 2 }", "x + 9 }")));
    assert!(!carries("c.calls", &program.replace("x + 1 }", "x + 9 }")));
}

#[test]
fn a_recorded_process_check_and_proof_cut_uncalled_helpers_and_pin_inlined_ops() {
    let p = Project::new("record-calls-proc");
    let program = "variant alt;\n\
                   shared val: u64 = 0;\n\
                   fn step_a(x: u64) -> u64 { x + 1 }\n\
                   fn step_b(x: u64) -> u64 { x + 2 }\n\
                   fn step_of(x: u64) -> u64 { if !alt { step_a(x) } else { step_b(x) } }\n\
                   fn do_store(v: u64) { store val = v; }\n\
                   proc p {\n    let y: u64 = step_of(0);\n    do_store(y);\n}\n\
                   invariant small: val <= 3;\n";
    p.file("t.dg", program);
    let check = p.run(&["check", "t.dg", "--explorer", "local", "--record-calls", "c.calls"]);
    assert!(check.status.success(), "{}{}", String::from_utf8_lossy(&check.stdout), String::from_utf8_lossy(&check.stderr));
    let prove = p.run(&["prove", "t.dg", "--record-calls", "p.calls"]);
    assert!(prove.status.success(), "{}{}", String::from_utf8_lossy(&prove.stdout), String::from_utf8_lossy(&prove.stderr));
    let sidecar_c = fs::read_to_string(p.0.join("c.calls")).unwrap();
    let sidecar_p = fs::read_to_string(p.0.join("p.calls")).unwrap();
    assert!(sidecar_c.contains("called step_a ") && !sidecar_c.contains("called step_b "), "{sidecar_c}");
    assert!(sidecar_p.contains("called step_a ") && !sidecar_p.contains("called step_b "), "{sidecar_p}");
    let carries = |sidecar: &str, text: &str| {
        p.file("e.dg", text);
        let out = p.run(&["digest", "--carry", sidecar, "e.dg"]);
        assert!(matches!(out.status.code(), Some(0 | 1)), "{}", String::from_utf8_lossy(&out.stderr));
        out.status.success()
    };
    let edit_uncalled = program.replace("x + 2 }", "x + 9 }");
    let edit_called = program.replace("x + 1 }", "x + 9 }");
    let edit_inlined = program.replace("store val = v;", "store val = v + 0;");
    let add_op_to_uncalled = program.replace("fn step_b(x: u64) -> u64 { x + 2 }", "fn step_b(x: u64) -> u64 { store val = x; x + 2 }");
    for sidecar in ["c.calls", "p.calls"] {
        assert!(carries(sidecar, &edit_uncalled), "{sidecar}: uncalled pure helper must carry");
        assert!(!carries(sidecar, &edit_called), "{sidecar}: called helper must invalidate");
        assert!(!carries(sidecar, &edit_inlined), "{sidecar}: inlined op helper must invalidate");
        assert!(!carries(sidecar, &add_op_to_uncalled), "{sidecar}: adding Danger op to uncalled helper must pin and invalidate");
    }
}

#[test]
fn linearization_matches_the_worker_identity_and_result_at_the_label() {
    let p = Project::new("linear_queue");
    p.file("queue.dg", include_str!("../../../examples/linear_queue.dg"));
    stdout(p.run(&["test", "queue.dg", "--brief"]));
    for (bug, message) in [
        ("wrong_item", "producer at published must take enqueue"),
        ("wrong_result", "consumer at removed must take dequeue"),
    ] {
        let run = p.run(&["check", "queue.dg", "--variant", bug]);
        let out = String::from_utf8_lossy(&run.stdout);
        assert_eq!(run.status.code(), Some(1), "{out}");
        assert!(out.contains(message), "{out}");
    }
}

#[test]
fn an_expect_that_names_an_unreachable_liveness_claim_ends() {
    // `danger test` asks the checker for the claims an `expect` names (`--until`). The counter has
    // no bound, so no run that the search makes shows `finishes` broken; the search must still stop
    // past the failure it found, as `danger check` does, and not run for ever.
    let p = Project::new("until_bound");
    p.file("count.dg", r#"
        variant bad;
        shared n: u64 = 0;
        shared fin: bool = false;
        proc p { loop { if bad { let v = load n; store n = v + 1; } else { store fin = true; break; } } }
        invariant zero: n == 0;
        property finishes: eventually fin;
        expect [] => pass;
        expect [bad] => violates zero, finishes;
    "#);
    let log = p.0.join("test.log");
    let mut child = p.cmd().args(["test", "count.dg"]).stdout(fs::File::create(&log).unwrap()).spawn().unwrap();
    let started = std::time::Instant::now();
    while child.try_wait().unwrap().is_none() {
        if started.elapsed() > std::time::Duration::from_secs(600) {
            let _ = child.kill();
            panic!("danger test did not end");
        }
        std::thread::sleep(std::time::Duration::from_millis(200));
    }
    let status = child.wait().unwrap();
    let text = fs::read_to_string(&log).unwrap();
    assert_eq!(status.code(), Some(1), "{text}");
    assert!(text.contains("expected violates zero, finishes, got violates zero"), "{text}");
}

#[test]
fn linearization_at_completion_is_the_return_not_the_deferred_unlock() {
    // Under `--fine` (and when liveness splits locks) a lock is released by a later transition
    // of its own. A call whose effect is its last locked block returns in that block's step; the
    // unlock that follows must not be taken for the completion, or the effect lands outside
    // every linearization point. `danger test` runs both atomicity modes.
    let p = Project::new("linear_unlock");
    p.file("locked.dg", r#"
        variant early;
        shared cell: Mutex<[u64; 2]> = [0; 2];
        proc writer[i in 0..2] {
            lock b = cell {
                if early { b[i] = 1; }
            }
            lock b = cell {
                b[i] = 1;
            }
        }
        proc reader {
            lock b = cell { let _seen: u64 = b[0]; }
        }
        spec Slots {
            var slot: [u64; 2] = [0; 2];
            action set(k: usize in 0..2usize) when slot[k] == 0 { slot[k] = 1; }
            action look() {}
        }
        #[linearizable(writer => set(i), reader => look)]
        refines Slots { slot: *cell }
        expect [] => pass;
        expect [early] => violates Slots;
    "#);
    let out = stdout(p.run(&["test", "locked.dg"]));
    assert!(out.contains("default       fine    pass"), "{out}");
    let run = p.run(&["check", "locked.dg", "--fine", "--variant", "early"]);
    let out = String::from_utf8_lossy(&run.stdout);
    assert_eq!(run.status.code(), Some(1), "{out}");
    assert!(out.contains("abstract state changed outside a linearization point"), "{out}");
}

#[test]
fn linearization_rejects_missing_or_repeated_points_even_when_the_action_stutters() {
    let p = Project::new("linear_visits");
    p.file("visit.dg", r#"
        variant skip;
        variant repeat;
        proc call {
            if !skip {
                let mut n: u64 = 0;
                loop {
                    label commit;
                    n += 1;
                    if !repeat || n == 2 { break; }
                }
            }
        }
        spec Unit {
            var x: usize = 0;
            action noop() {}
        }
        #[linearizable(call @ commit => noop)]
        refines Unit { x: 0 }
        expect [] => pass;
        expect [skip] => violates Unit;
        expect [repeat] => violates Unit;
    "#);
    stdout(p.run(&["test", "visit.dg"]));
    for (bug, message) in [
        ("skip", "completed without reaching commit"),
        ("repeat", "reached commit twice"),
    ] {
        let run = p.run(&["check", "visit.dg", "--variant", bug]);
        let out = String::from_utf8_lossy(&run.stdout);
        assert_eq!(run.status.code(), Some(1), "{out}");
        assert!(out.contains(message), "{out}");
    }
}

#[test]
fn linearization_rejects_ambiguous_labels_and_unbound_arguments() {
    let p = Project::new("linear_invalid");
    for (body, point, reason) in [
        ("", "call @ commit => put(i)", "found 0"),
        ("label commit; label commit;", "call @ commit => put(i)", "found 2"),
        ("", "call => put(j)", "must be the index"),
        ("", "call => put", "needs the process index"),
        ("", "call => put(i + 1)", "process @ label"),
    ] {
        p.file("bad.dg", &format!(r#"
            proc call[i in 0..2] {{ {body} }}
            spec Counter {{
                var x: usize = 0;
                action put(v: usize in 0..2usize) {{ x = v; }}
            }}
            #[linearizable({point})]
            refines Counter {{ x: 0 }}
        "#));
        let err = error(p.run(&["check", "bad.dg"]));
        assert!(err.contains(reason), "{err}");
    }
}

#[test]
fn linearization_checks_repeated_calls_with_inputs_and_responses() {
    let p = Project::new("linear_repeated");
    p.file("rep.dg", r#"
        use std::sync::Mutex;
        variant bad_arg;
        variant bad_resp;
        variant bad_order;
        shared regs: Mutex<[usize; 2]> = [0; 2];
        proc client[i in 0..2] {
            let mut r: usize = 0;
            while r < 2 {
                let mut key: usize = (i + r) % 2;
                let mut val: usize = i + 1;
                let mut prev: usize = 0;
                lock g = regs {
                    prev = if bad_resp { 2 } else { g[key] };
                    g[key] = if bad_arg { 3 - val } else { val };
                }
                label swapped;
                let mut got: usize = 0;
                lock g = regs {
                    if bad_order { g[key] = 0; }
                    got = if bad_resp { 2 } else { g[key] };
                }
                label read_done;
                r += 1;
            }
        }
        spec Regs {
            var slot: [usize; 2] = [0; 2];
            action swap(k: usize in 0..2usize, v: usize in 1..3usize, out: usize in 0..3usize) when out == slot[k] {
                slot[k] = v;
            }
            action get(k: usize in 0..2usize, out: usize in 0..3usize) when out == slot[k] {}
        }
        #[linearizable(each client @ swapped => swap(key, val) -> prev, each client @ read_done => get(key) -> got)]
        refines Regs { slot: *regs }
        expect [] => pass;
        expect [bad_arg] => violates Regs;
        expect [bad_resp] => violates Regs;
        expect [bad_order] => violates Regs;
    "#);
    let out = stdout(p.run(&["test", "rep.dg"]));
    assert!(out.contains("pass") && out.contains("violates Regs"), "{out}");

    p.file("from_var.dg", r#"
        use std::sync::Mutex;
        variant wrong_out;
        shared val: Mutex<usize> = 0;
        proc client {
            let mut step: usize = 0;
            while step < 2 {
                let mut v: usize = step + 1;
                let mut out: usize = 0;
                lock g = val {
                    *g = v;
                    out = if wrong_out { 9 } else { *g };
                }
                label written;
                step += 1;
            }
        }
        spec Cell {
            var x: usize = 0;
            action put(v: usize in 1..3usize) { x = v; }
        }
        #[linearizable(each client @ written => put(v) -> out from x)]
        refines Cell { x: *val }
        expect [] => pass;
        expect [wrong_out] => violates Cell;
    "#);
    stdout(p.run(&["test", "from_var.dg"]));
    let bad = p.run(&["check", "from_var.dg", "--variant", "wrong_out"]);
    assert_eq!(bad.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&bad.stdout).contains("expected x =="));
}

#[test]
fn linearization_rejects_invalid_repeated_declarations() {
    let p = Project::new("linear_repeated_bad");
    for (body, point, reason) in [
        ("let mut v: usize = 0; label a;", "each call => put(v)", "needs a label"),
        ("let mut v: usize = 0; label a;", "each call @ a => put(v), each call @ a => put(v)", "two linearization points"),
        ("let mut v: usize = 0; label a;", "call @ a => put(v), each call @ a => put(v)", "two linearization points"),
        ("let mut v: usize = 0; label a;", "each call @ a => put(missing)", "must be the index or a local variable"),
        ("let mut v: usize = 0; label a;", "each call @ a => put(v) -> v from nope", "has no variable `nope`"),
        ("let mut v: usize = 0; label a;", "each call @ a => put(v, v)", "takes 1 parameter, but the linearization point binds 2"),
    ] {
        p.file("bad.dg", &format!(r#"
            proc call[i in 0..2] {{ {body} }}
            spec Cell {{
                var x: usize = 0;
                action put(v: usize in 0..2usize) {{ x = v; }}
            }}
            #[linearizable({point})]
            refines Cell {{ x: 0 }}
        "#));
        let err = error(p.run(&["check", "bad.dg"]));
        assert!(err.contains(reason), "{point}: {err}");
    }
}

#[test]
fn spec_normal_form_and_stubborn_por_reduce_states_and_keep_violations() {
    let p = Project::new("normal_por");
    p.file("m.dg", r#"
        variant bad;
        fn canon(a: &[u64; 3]) -> [u64; 3] {
            let mut b = *a;
            b.sort();
            b
        }
        spec Workers {
            canonicalize canon;
            var w: [u64; 3] = [0, 0, 0];
            action inc0() when w[0] < 3 { w[0] += 1; }
            action inc1() when w[1] < 3 { w[1] += 1; }
            action inc2() when w[2] < 3 { w[2] += 1; }
            invariant ok: !bad || w[2] < 3;
        }
        expect [] spec Workers => pass;
        expect [bad] spec Workers => violates ok;
    "#);
    stdout(p.run(&["test", "m.dg"]));

    p.file("por.dg", r#"
        variant bad;
        spec Disjoint {
            var w: [u64; 4] = [0, 0, 0, 0];
            action a0() when w[0] < 4 { w[0] += 1; }
            action a1() when w[1] < 4 { w[1] += 1; }
            action a2() when w[2] < 4 { w[2] += 1; }
            action a3() when w[3] < 4 { w[3] += 1; }
            invariant ok: !bad || w[3] < 4;
        }
    "#);
    let states_of = |out: &str| -> usize {
        let line = out.lines().find(|l| l.starts_with("RESULT:")).unwrap_or(out);
        line.split_whitespace()
            .zip(line.split_whitespace().skip(1))
            .find(|(_, next)| *next == "states,")
            .and_then(|(n, _)| n.parse().ok())
            .unwrap_or_else(|| panic!("no state count in:\n{out}"))
    };
    let por_out = stdout(p.run(&["check", "por.dg", "--spec", "Disjoint"]));
    let full_out = stdout(p.run(&["check", "por.dg", "--spec", "Disjoint", "--", "--no-por"]));
    let (por_n, full_n) = (states_of(&por_out), states_of(&full_out));
    assert_eq!(full_n, 625, "{full_out}");
    assert!(por_n * 5 <= full_n, "expected >5x POR reduction, got {por_n} vs {full_n}\n{por_out}");

    let bug_por = p.run(&["check", "por.dg", "--spec", "Disjoint", "--variant", "bad"]);
    let bug_full = p.run(&["check", "por.dg", "--spec", "Disjoint", "--variant", "bad", "--", "--no-por"]);
    assert_eq!(bug_por.status.code(), Some(1));
    assert_eq!(bug_full.status.code(), Some(1));

    p.file("bad_normal.dg", r#"
        spec S {
            canonicalize missing_fn;
            var x: u64 = 0;
            action inc() { x += 1; }
        }
    "#);
    let err = error(p.run(&["check", "bad_normal.dg", "--spec", "S"]));
    assert!(err.contains("no function `missing_fn`"), "{err}");
}

#[test]
fn fault_adversary_library_handles_multi_pending_late_drop_session_and_partial_delete() {
    let p = Project::new("fault_lib");
    p.file("multi.dg", r#"
        variant buggy;
        spec Queue {
            var seen: [bool; 2] = [false, false];
            var both_lost: bool = false;
            var session: u64 = 0;
            var items: [u64; 2] = [1, 1];
            fault late op(k: u64, capacity 2) budget 2 droppable {
                seen[k as usize] = true;
            }
            fault session conn budget 1 {
                session += 1;
            }
            fault partial_delete gc(k: u64, capacity 1) {
                items[k as usize] = 0;
            }
            action emit(k: u64 in 0..2u64) when op.can_defer() {
                op.defer(k);
                if op.pending.len() == 2 && op.pending[0] == 0 && op.pending[1] == 1 {
                    both_lost = true;
                }
            }
            action start_gc() when gc.can_defer() && items[0] == 1 && items[1] == 1 {
                gc.defer(vec![0u64, 1u64]);
            }
            invariant two_pending_safe: !buggy || !both_lost;
            invariant session_bounded: session <= 1;
            invariant partial_delete_ok: !buggy || !(items[0] == 0 && items[1] == 1);
            cover two_pending: op.pending.len() == 2;
            cover partial_state: items[0] == 0 && items[1] == 1;
        }
        expect [] spec Queue => pass;
        expect [buggy] spec Queue => violates two_pending_safe, partial_delete_ok;
    "#);
    let out = stdout(p.run(&["test", "multi.dg"]));
    assert!(out.contains("pass") && out.contains("violates"), "{out}");

    p.file("canon.dg", r#"
        spec Canon {
            fault late op(k: u64, capacity 2) budget 2 {
                let _ = k;
            }
            action emit(k: u64 in 0..2u64) when op.can_defer() {
                op.defer(k);
            }
            invariant ordered: op.pending.len() < 2 || op.pending[0] <= op.pending[1];
        }
        expect [] spec Canon => pass;
    "#);
    stdout(p.run(&["test", "canon.dg"]));

    for (decl, reason) in [
        ("fault late op(k: u64, capacity 0) { let _ = k; }", "positive integer"),
        ("fault late op(k: u64, capacity 1) { let _ = k; }\nfault late op(k: u64, capacity 1) { let _ = k; }", "duplicate fault"),
        ("fault bogus op {}", "unknown fault kind"),
    ] {
        p.file("bad.dg", &format!("spec S {{ var x: u64 = 0; {decl} action step() {{ x = 1; }} }}"));
        let err = error(p.run(&["check", "bad.dg", "--spec", "S"]));
        assert!(err.contains(reason), "{decl}: {err}");
    }
}

#[test]
fn unbounded_aux_int_counters_prove_and_check_without_overflow() {
    let p = Project::new("aux-int");
    let model = |iters: &str, bad_budget: bool| {
        let budget = if bad_budget { "ios <= (C as Int) * acked" } else { "ios <= (C as Int + 1) * acked" };
        format!(
            r#"
use std::sync::Mutex;

param C: usize = 4;
shared buf: Mutex<usize> = 0;
aux ios: Int = 0;
aux acked: Int = 0;

proc writer {{
    {iters} {{
        lock b = buf {{
            if *b < C {{
                *b += 1;
                aux {{ acked += 1; }}
            }}
        }}
    }}
}}

proc flusher {{
    {iters} {{
        lock b = buf {{
            if *b > 0 {{
                let n: usize = *b;
                *b = 0;
                aux {{
                    ios += n as Int * (C as Int + 1);
                }}
            }}
        }}
    }}
}}

invariant credit: ios + (C as Int + 1) * (*buf) == (C as Int + 1) * acked;
invariant budget: {budget};
"#
        )
    };
    p.file("budget_prove.dg", &model("loop", false));
    let proved = stdout(p.run(&["prove", "budget_prove.dg", "--fresh"]));
    assert!(proved.contains("invariant `credit`: proved"), "{proved}");
    assert!(proved.contains("invariant `budget`: proved"), "{proved}");
    assert!(!proved.contains("up to the first integer overflow"), "Int counters should not stop at overflow:\n{proved}");

    p.file("budget_bad_prove.dg", &model("loop", true));
    let bad_proved = p.run(&["prove", "budget_bad_prove.dg", "--fresh"]);
    assert!(!bad_proved.status.success(), "expected broken Int budget proof to fail:\n{}", String::from_utf8_lossy(&bad_proved.stdout));
    assert!(!String::from_utf8_lossy(&bad_proved.stdout).contains("invariant `budget`: proved"), "{}", String::from_utf8_lossy(&bad_proved.stdout));

    p.file("budget_check.dg", &model("for _ in 0..3u64", false));
    let checked = stdout(p.run(&["check", "budget_check.dg"]));
    assert!(checked.contains("pass") || checked.contains("ok"), "{checked}");

    p.file("budget_bad.dg", &model("for _ in 0..3u64", true));
    let bad = p.run(&["check", "budget_bad.dg"]);
    assert_eq!(bad.status.code(), Some(1), "expected broken budget to fail:\n{}", String::from_utf8_lossy(&bad.stdout));
    assert!(String::from_utf8_lossy(&bad.stdout).contains("budget"), "{}", String::from_utf8_lossy(&bad.stdout));

    p.file("grow.dg", r#"
aux big: Int = 1_000_000_000_000;
proc p {
    for _ in 0..3u64 {
        aux { big = big * big; }
    }
}
invariant huge: big > 0;
"#);
    let grown = stdout(p.run(&["check", "grow.dg"]));
    assert!(grown.contains("pass") || grown.contains("ok"), "{grown}");

    p.file("bad_shared.dg", "shared x: Int = 0;\nproc p {}\n");
    let err = error(p.run(&["check", "bad_shared.dg"]));
    assert!(err.contains("aux` state only"), "{err}");

    let built = p.run(&["build", "budget_check.dg", "--output", "budget_bin"]);
    assert!(built.status.success(), "danger build should erase aux Int:\n{}", String::from_utf8_lossy(&built.stderr));
}

#[test]
fn unbounded_aux_int_credit_equation_proves_without_manual_lemma() {
    let p = Project::new("aux-int-auto");
    let model = |extra: &str, bad_budget: bool| {
        let budget = if bad_budget { "ios <= (C as Int) * acked" } else { "ios <= (C as Int + 1) * acked" };
        format!(
            r#"
use std::sync::Mutex;

param C: usize = 4;
{extra}
shared buf: Mutex<usize> = 0;
aux ios: Int = 0;
aux acked: Int = 0;

proc writer {{
    loop {{
        lock b = buf {{
            if *b < C {{
                *b += 1;
                aux {{ acked += 1; }}
            }}
        }}
    }}
}}

proc flusher {{
    loop {{
        lock b = buf {{
            if *b > 0 {{
                let n: usize = *b;
                *b = 0;
                aux {{
                    ios += n as Int * (C as Int + 1);
                }}
            }}
        }}
    }}
}}

invariant budget: {budget};
"#
        )
    };
    p.file("auto.dg", &model("", false));
    let proved = stdout(p.run(&["prove", "auto.dg", "--fresh"]));
    assert!(proved.contains("invariant `budget`: proved"), "{proved}");
    assert!(!proved.contains("up to the first integer overflow"), "{proved}");
    let checked = stdout(p.run(&["prove", "auto.dg", "--check"]));
    assert!(checked.contains("invariant `budget`: proved"), "{checked}");

    p.file("auto_bad.dg", &model("", true));
    let bad = p.run(&["prove", "auto_bad.dg", "--fresh"]);
    assert!(!bad.status.success(), "{}", String::from_utf8_lossy(&bad.stdout));
    assert!(!String::from_utf8_lossy(&bad.stdout).contains("invariant `budget`: proved"), "{}", String::from_utf8_lossy(&bad.stdout));

    p.file("constrained.dg", &model("model { C = 10; constraint C >= 10; }", false));
    let c_proved = stdout(p.run(&["prove", "constrained.dg", "--fresh"]));
    assert!(c_proved.contains("invariant `budget`: proved"), "{c_proved}");
    assert!(!c_proved.contains("up to the first integer overflow"), "{c_proved}");
    let c_checked = stdout(p.run(&["prove", "constrained.dg", "--check"]));
    assert!(c_checked.contains("invariant `budget`: proved"), "{c_checked}");

    p.file(
        "const_price.dg",
        r#"
use std::sync::Mutex;

shared buf: Mutex<usize> = 0;
aux ios: Int = 0;
aux acked: Int = 0;

proc writer {
    loop {
        lock b = buf {
            if *b < 4 {
                *b += 1;
                aux { acked += 1; }
            }
        }
    }
}

proc flusher {
    loop {
        lock b = buf {
            if *b > 0 {
                let n: usize = *b;
                *b = 0;
                aux {
                    ios += n as Int * 3;
                }
            }
        }
    }
}

invariant budget: ios <= 3 * acked;
"#,
    );
    let const_proved = stdout(p.run(&["prove", "const_price.dg", "--fresh"]));
    assert!(const_proved.contains("invariant `budget`: proved"), "{const_proved}");
    assert!(!const_proved.contains("up to the first integer overflow"), "{const_proved}");
}

#[test]
fn declarative_mailbox_disciplines_check_sim_and_replay() {
    let p = Project::new("mailbox-disciplines");
    let example = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/network_rounds.dg");
    let example_str = example.to_str().unwrap();

    let out = stdout(p.run(&["test", example_str]));
    assert!(out.contains("pass") && out.contains("violates"), "{out}");

    let late_trace = p.0.join("late.json");
    let late_trace_str = late_trace.to_str().unwrap();
    let sim_late = p.run(&[
        "sim", example_str, "--spec", "Rounds", "--variant", "late", "--seed", "2",
        "--fault", "1:send_r0", "--fault", "2:net_gst", "--fault", "3:net_tick", "--fault", "4:net_tick",
        "--write-trace", late_trace_str,
    ]);
    assert_eq!(sim_late.status.code(), Some(1), "{}", String::from_utf8_lossy(&sim_late.stdout));
    let sim_late_out = String::from_utf8_lossy(&sim_late.stdout);
    assert!(sim_late_out.contains("INVARIANT VIOLATED: `deadline`"), "{sim_late_out}");

    let replay_late = p.run(&["check", example_str, "--spec", "Rounds", "--variant", "late", "--trace", late_trace_str]);
    assert_eq!(replay_late.status.code(), Some(1), "{}", String::from_utf8_lossy(&replay_late.stdout));
    let replay_late_out = String::from_utf8_lossy(&replay_late.stdout);
    assert!(replay_late_out.contains("INVARIANT VIOLATED: `deadline`"), "{replay_late_out}");

    let trust_trace = p.0.join("trust.json");
    let trust_trace_str = trust_trace.to_str().unwrap();
    let sim_trust = p.run(&[
        "sim", example_str, "--spec", "Rounds", "--variant", "trust_one", "--seed", "1", "--seeds", "20",
        "--write-trace", trust_trace_str,
    ]);
    assert_eq!(sim_trust.status.code(), Some(1), "{}", String::from_utf8_lossy(&sim_trust.stdout));
    let sim_trust_out = String::from_utf8_lossy(&sim_trust.stdout);
    assert!(sim_trust_out.contains("INVARIANT VIOLATED: `valid`"), "{sim_trust_out}");

    let replay_trust = p.run(&["check", example_str, "--spec", "Rounds", "--variant", "trust_one", "--trace", trust_trace_str]);
    assert_eq!(replay_trust.status.code(), Some(1), "{}", String::from_utf8_lossy(&replay_trust.stdout));
    let replay_trust_out = String::from_utf8_lossy(&replay_trust.stdout);
    assert!(replay_trust_out.contains("INVARIANT VIOLATED: `valid`"), "{replay_trust_out}");

    let auth_spec = |flag: &str| {
        format!(
            r#"
spec AuthCheck {{
    var bad_from: u64 = 0;
    network ch(v: bool, peers 2, capacity 1) {flag} byzantine 1 forge in [false, true] {{
        if !v {{
            bad_from |= 1u64 << from;
        }}
    }}
    action noop() {{}}
    invariant authenticated: bad_from & !ch.faulty == 0;
}}
"#
        )
    };
    p.file("unauth.dg", &auth_spec(""));
    let unauth = p.run(&["check", "unauth.dg", "--spec", "AuthCheck"]);
    assert_eq!(unauth.status.code(), Some(1), "{}", String::from_utf8_lossy(&unauth.stdout));
    assert!(String::from_utf8_lossy(&unauth.stdout).contains("INVARIANT VIOLATED: `authenticated`"));

    p.file("auth.dg", &auth_spec("authenticated"));
    let auth_out = stdout(p.run(&["check", "auth.dg", "--spec", "AuthCheck"]));
    assert!(auth_out.contains("pass") || auth_out.contains("ok"), "{auth_out}");

    for (decl, reason) in [
        ("network m(v: bool, peers 0, capacity 1) {}", "positive integer"),
        ("network m(v: bool, peers 65, capacity 1) {}", "1..=64"),
        ("network m(v: bool, peers 2, capacity 0) {}", "positive integer"),
        ("network m(v: bool, peers 2, capacity 1) lossy_before_gst {}", "`lossy_before_gst` requires `partial_sync`"),
        ("network m(v: bool, peers 2, capacity 1) forge in [false, true] {}", "`forge` requires `byzantine`"),
        ("network m(v: bool, peers 2, capacity 1) {}\nnetwork m(v: bool, peers 2, capacity 1) {}", "duplicate network"),
        ("network m(from: bool, peers 2, capacity 1) {}", "reserved"),
        ("network m(v: bool, peers 2, capacity 1) {}\ninvariant bad: m.is_faulty(0);", "requires `byzantine`"),
    ] {
        p.file("bad_mb.dg", &format!("spec S {{ {decl}\naction tick() {{}} }}"));
        let err = error(p.run(&["check", "bad_mb.dg", "--spec", "S"]));
        assert!(err.contains(reason), "{decl}: {err}");
    }
}

#[test]
fn array_slot_dispatch_words_keep_slice_digest_stable_on_dead_edits() {
    let p = Project::new("slice-array-slot");
    let prog = |dead_body: &str| {
        format!(
            r#"
fn f0() -> u64 {{ 0 }}
fn f1() -> u64 {{ 1 }}
fn dead() -> u64 {{ {dead_body} }}
fn dispatch(m: u64) -> u64 {{
    match m {{
        0 => f0(),
        1 => f1(),
        2 => dead(),
        _ => 0,
    }}
}}
spec S {{
    var mode: [u64; 2] = [0, 0];
    var out: u64 = 0;
    action set(slot: usize in 0..2) {{
        mode[slot] = 1;
        out = dispatch(mode[slot]);
    }}
    action run(slot: usize in 0..2) {{
        match mode[slot] {{
            0 => {{ out = f0(); }}
            1 => {{ out = f1(); }}
            2 => {{ out = dead(); }}
            _ => {{}}
        }}
    }}
    invariant ok: out < 5;
}}
"#
        )
    };
    p.file("a.dg", &prog("9"));
    p.file("b.dg", &prog("42"));
    let da = stdout(p.run(&["digest", "a.dg", "--claim", "ok", "--spec", "S"]));
    let db = stdout(p.run(&["digest", "b.dg", "--claim", "ok", "--spec", "S"]));
    assert_eq!(da, db, "editing unreachable dead() branch should not change slice digest");
}

#[test]
fn pumped_overflow_works_beside_weak_orderings_mailboxes_and_long_rounds() {
    let p = Project::new("pump-weak-mail");
    p.file(
        "weak_overflow.dg",
        r#"
shared flag: u64 = 0;
shared count: u64 = 0;
proc a {
    store@relaxed flag = 1;
}
proc b {
    loop {
        fetch count += 1;
    }
}
invariant ok: count >= 0;
"#,
    );
    let weak_out = stdout(p.run(&["prove", "weak_overflow.dg", "--fresh"]));
    assert!(weak_out.contains("overflows here"), "{weak_out}");
    assert!(weak_out.contains("18446744073709551614"), "{weak_out}");

    p.file(
        "mail_overflow.dg",
        r#"
shared ticks: u64 = 0;
proc rx mailbox<u64> {
    receive {
        _v from _ => {}
    }
}
proc ticker {
    loop {
        fetch ticks += 1;
    }
}
invariant ok: ticks >= 0;
"#,
    );
    let mail_out = stdout(p.run(&["prove", "mail_overflow.dg", "--fresh"]));
    assert!(mail_out.contains("overflows here"), "{mail_out}");

    p.file(
        "weak_safe.dg",
        r#"
shared flag: u64 = 0;
shared count: u64 = 0;
proc a {
    let _ = load@relaxed flag;
}
proc b {
    loop {
        let v = load count;
        if v < 10 {
            store count = v + 1;
        }
    }
}
invariant ok: count <= 10;
"#,
    );
    let safe = stdout(p.run(&["prove", "weak_safe.dg", "--fresh"]));
    assert!(!safe.contains("overflows here"), "must not falsely pump safe loop:\n{safe}");
    assert!(safe.contains("overflow") && safe.contains("proved"), "{safe}");

    p.file(
        "long_round_overflow.dg",
        r#"
shared phase: u64 = 0;
shared total: u64 = 0;
proc p {
    loop {
        let v = load phase;
        if v < 104 {
            store phase = v + 1;
        } else {
            store phase = 0;
            fetch total += 1;
        }
    }
}
invariant ok: total >= 0;
"#,
    );
    let long_out = stdout(p.run(&["prove", "long_round_overflow.dg", "--fresh"]));
    assert!(long_out.contains("overflows here"), "{long_out}");
}

#[test]
fn pumped_overflow_handles_weak_reads_messages_and_interleaved_turns() {
    let p = Project::new("pump-weak-msg-turns");

    p.file(
        "weak_read_overflow.dg",
        r#"
shared flag: u64 = 0;
shared count: u64 = 0;
proc a {
    store@relaxed flag = 1;
}
proc b {
    loop {
        if load@relaxed flag == 1 {
            fetch@relaxed count += 1;
        }
    }
}
invariant ok: count >= 0;
"#,
    );
    let weak_read = stdout(p.run(&["prove", "weak_read_overflow.dg", "--fresh"]));
    assert!(weak_read.contains("overflows here"), "{weak_read}");

    p.file(
        "weak_read_safe.dg",
        r#"
shared flag: u64 = 0;
shared count: u64 = 0;
proc a {
    store@relaxed flag = 0;
}
proc b {
    loop {
        if load@relaxed flag == 1 {
            fetch count += 1;
        }
    }
}
invariant ok: count >= 0;
"#,
    );
    let weak_safe = stdout(p.run(&["prove", "weak_read_safe.dg", "--fresh"]));
    assert!(!weak_safe.contains("overflows here"), "must not falsely pump safe weak read:\n{weak_safe}");

    p.file(
        "ping_pong_const.dg",
        r#"
enum Msg { Ping, Pong }
shared count: u64 = 0;
proc a mailbox<Msg> {
    send to b: Msg::Ping;
    loop {
        receive {
            Msg::Pong => {
                fetch count += 1;
                send to b: Msg::Ping;
            }
            Msg::Ping => {}
        }
    }
}
proc b mailbox<Msg> {
    loop {
        receive {
            Msg::Ping => {
                send to a: Msg::Pong;
            }
            Msg::Pong => {}
        }
    }
}
invariant ok: count >= 0;
"#,
    );
    let ping_const = stdout(p.run(&["prove", "ping_pong_const.dg", "--fresh"]));
    assert!(ping_const.contains("overflows here"), "{ping_const}");

    p.file(
        "ping_pong_seq.dg",
        r#"
#[derive(Copy, Clone)]
enum Msg { Ping { seq: u64 }, Pong { seq: u64 } }
proc a mailbox<Msg> {
    send to b: Msg::Ping { seq: 0 };
    loop {
        receive {
            Msg::Pong { seq } => {
                send to b: Msg::Ping { seq };
            }
            Msg::Ping { .. } => {}
        }
    }
}
proc b mailbox<Msg> {
    loop {
        receive {
            Msg::Ping { seq } => {
                let next: u64 = seq + 1;
                send to a: Msg::Pong { seq: next };
            }
            Msg::Pong { .. } => {}
        }
    }
}
invariant ok: true;
"#,
    );
    let ping_seq = stdout(p.run(&["prove", "ping_pong_seq.dg", "--fresh"]));
    assert!(ping_seq.contains("overflows here"), "{ping_seq}");

    p.file(
        "ping_pong_safe.dg",
        r#"
#[derive(Copy, Clone)]
enum Msg { Ping { seq: u64 }, Pong { seq: u64 } }
proc a mailbox<Msg> {
    send to b: Msg::Ping { seq: 0 };
    loop {
        receive {
            Msg::Pong { seq } => {
                if seq < 5 {
                    send to b: Msg::Ping { seq };
                }
            }
            Msg::Ping { .. } => {}
        }
    }
}
proc b mailbox<Msg> {
    loop {
        receive {
            Msg::Ping { seq } => {
                if seq < 5 {
                    let next: u64 = seq + 1;
                    send to a: Msg::Pong { seq: next };
                }
            }
            Msg::Pong { .. } => {}
        }
    }
}
invariant ok: true;
"#,
    );
    let ping_safe = stdout(p.run(&["prove", "ping_pong_safe.dg", "--fresh"]));
    assert!(!ping_safe.contains("overflows here"), "must not falsely pump bounded messages:\n{ping_safe}");

    p.file(
        "round_robin_turns.dg",
        r#"
shared turn: u8 = 0;
shared n: u64 = 0;
proc p {
    let mut spins: u64 = 0;
    loop {
        if load turn == 0 {
            fetch n += 1;
            store turn = 1;
        } else {
            spins = spins.wrapping_add(1);
        }
    }
}
proc q {
    let mut spins: u64 = 0;
    loop {
        if load turn == 1 {
            store turn = 0;
        } else {
            spins = spins.wrapping_add(1);
        }
    }
}
invariant ok: n >= 0;
"#,
    );
    let rr_out = stdout(p.run(&["prove", "round_robin_turns.dg", "--fresh"]));
    assert!(rr_out.contains("overflows here"), "{rr_out}");

    p.file(
        "choose_alt_overflow.dg",
        r#"
shared x: u64 = 0;
shared n: u64 = 0;
proc p {
    loop {
        choose {
            skip => { let _ = load x; }
            inc => {
                fetch n += 1;
            }
        }
    }
}
invariant ok: n >= 0;
"#,
    );
    let choose_out = stdout(p.run(&["prove", "choose_alt_overflow.dg", "--fresh"]));
    assert!(choose_out.contains("overflows here"), "{choose_out}");
}

/// The shards of `--shards N` spill to one disk, so they share the search's one cap: each stops at its
/// part of DANGER_STATE_DISK_MB, and the cap's line says it was split.
#[test]
fn the_shards_of_a_search_share_one_spill_cap() {
    let p = Project::new("sharded-spill");
    p.file(
        "big.dg",
        "shared a: u64 = 0;\nshared b: u64 = 0;\nshared c: u64 = 0;\nproc p { for i in 0u64..60 { fetch a += 1; } }\nproc q { for i in 0u64..60 { fetch b += 1; } }\nproc r { for i in 0u64..60 { fetch c += 1; } }\ninvariant ok: a <= 60;\n",
    );
    fs::create_dir_all(p.0.join("spill")).unwrap();
    let out = p
        .cmd()
        .env("DANGER_STATE_DIR", p.0.join("spill"))
        .env("DANGER_STATE_MEMORY_MB", "1")
        .env("DANGER_STATE_DISK_MB", "2")
        .args(["check", "big.dg", "--shards", "2", "--no-liveness"])
        .output()
        .unwrap();
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert_eq!(out.status.code(), Some(2), "{text}");
    assert!(text.contains("its cap of 1 MiB to disk, as DANGER_STATE_DISK_MB sets, split among the 2 shards of the search"), "{text}");
}

#[test]
fn sharded_check_matches_unsharded_pass_and_cross_shard_failure() {
    let p = Project::new("sharded-check");
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    p.file(
        "counter.dg",
        r#"variant racy;
shared count: u8 = 0;
proc worker[i in 0..2] {
    if racy {
        let old = load count;
        store count = old + 1;
    } else {
        fetch count += 1;
    }
}
invariant sum: count == 2 || !(worker[0].done() && worker[1].done());
"#,
    );
    let counter = "counter.dg".to_owned();
    let peterson = examples.join("peterson.dg").to_str().unwrap().to_owned();
    let state_count = |raw: &str| -> u64 {
        let needle = "\"states\":";
        let start = raw.find(needle).unwrap_or_else(|| panic!("missing states in {raw}")) + needle.len();
        let tail = raw[start..].trim_start();
        let end = tail.find(|c: char| !c.is_ascii_digit()).unwrap_or(tail.len());
        tail[..end].parse().unwrap()
    };

    // 1. Pass parity on examples/counter.dg (unsharded vs --shards 3).
    let base_out = p.run(&["check", &counter, "--json"]);
    assert_eq!(
        base_out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&base_out.stdout),
        String::from_utf8_lossy(&base_out.stderr)
    );
    let base_json = String::from_utf8_lossy(&base_out.stdout).into_owned();
    let base_states = state_count(&base_json);
    assert!(base_json.contains("\"overall\":\"settled\""), "{base_json}");

    let shard_out = p.run(&["check", &counter, "--shards", "3", "--json"]);
    assert_eq!(
        shard_out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&shard_out.stdout),
        String::from_utf8_lossy(&shard_out.stderr)
    );
    let shard_json = String::from_utf8_lossy(&shard_out.stdout).into_owned();
    assert_eq!(state_count(&shard_json), base_states, "{shard_json}");
    assert!(shard_json.contains("\"overall\":\"settled\""), "{shard_json}");

    // 2. Cross-shard failure reconstruction on examples/counter.dg --variant racy.
    let fail_out = p.run(&["check", &counter, "--variant", "racy", "--shards", "3", "--json"]);
    assert_eq!(
        fail_out.status.code(),
        Some(1),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&fail_out.stdout),
        String::from_utf8_lossy(&fail_out.stderr)
    );
    let fail_json = String::from_utf8_lossy(&fail_out.stdout).into_owned();
    assert!(fail_json.contains("\"overall\":\"broken\""), "{fail_json}");
    assert!(fail_json.contains("INVARIANT VIOLATED") || fail_json.contains("sum"), "{fail_json}");

    // 3. Manual 2-process sharding with explicit --shard K/M --shard-dir DIR on peterson.dg --no-liveness.
    let peterson_base = p.run(&["check", &peterson, "--no-liveness", "--json"]);
    assert_eq!(
        peterson_base.status.code(),
        Some(2),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&peterson_base.stdout),
        String::from_utf8_lossy(&peterson_base.stderr)
    );
    let peterson_states = state_count(&String::from_utf8_lossy(&peterson_base.stdout));

    let shard_dir = p.0.join("peterson-shards");
    fs::create_dir_all(&shard_dir).unwrap();
    let shard_dir_str = shard_dir.to_str().unwrap().to_owned();
    let mut cmd0 = p.cmd();
    let mut cmd1 = p.cmd();
    cmd0.args(["check", &peterson, "--no-liveness", "--shard", "0/2", "--shard-dir", &shard_dir_str, "--json"]);
    cmd1.args(["check", &peterson, "--no-liveness", "--shard", "1/2", "--shard-dir", &shard_dir_str]);
    let h0 = std::thread::spawn(move || cmd0.output().unwrap());
    let h1 = std::thread::spawn(move || cmd1.output().unwrap());
    let o0 = h0.join().unwrap();
    let o1 = h1.join().unwrap();
    assert_eq!(
        o0.status.code(),
        Some(2),
        "shard 0 stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&o0.stdout),
        String::from_utf8_lossy(&o0.stderr)
    );
    assert_eq!(
        o1.status.code(),
        Some(2),
        "shard 1 stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&o1.stdout),
        String::from_utf8_lossy(&o1.stderr)
    );
    let o0_json = String::from_utf8_lossy(&o0.stdout);
    assert_eq!(state_count(&o0_json), peterson_states, "{o0_json}");
    assert!(o0_json.contains("\"id\":\"mutual_exclusion\"") && o0_json.contains(&format!("it holds in all {peterson_states} states")), "{o0_json}");

    // 4. Sharding refuses liveness unless --no-liveness is passed.
    let refused = p.run(&["check", &peterson, "--shards", "2"]);
    assert_eq!(
        refused.status.code(),
        Some(3),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&refused.stdout),
        String::from_utf8_lossy(&refused.stderr)
    );
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&refused.stdout),
        String::from_utf8_lossy(&refused.stderr)
    );
    assert!(combined.contains("--no-liveness"), "{combined}");
}

fn finished(p: &Project, args: &[&str]) -> (Option<i32>, String) {
    let out = p.run(args);
    (out.status.code(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

/// `danger new --model` tells its user to run each of these.
#[test]
fn a_new_model_passes_every_command_that_danger_names_next() {
    let p = Project::new("new-model");
    let (code, said) = finished(&p, &["new", "--model", "ring"]);
    assert_eq!(code, Some(0), "{said}");
    for command in ["test", "audit", "prove"] {
        assert!(said.contains(&format!("danger {command} ./ring.dg")), "{said}");
    }
    for args in [&["test", "ring.dg"][..], &["check", "ring.dg"], &["audit", "ring.dg"], &["prove", "ring.dg"], &["check", "ring.dg", "--prove"]] {
        let (code, text) = finished(&p, args);
        assert_eq!(code, Some(0), "{args:?}: {text}");
    }
    let (code, text) = finished(&p, &["check", "ring.dg", "--variant", "publish_early"]);
    assert!(code == Some(1) && text.contains("INVARIANT VIOLATED: `slot_is_next`"), "{text}");
    let (code, text) = finished(&p, &["new", "other", "--model", "handoff"]);
    assert!(code == Some(4) && text.contains("`handoff` is not a folder"), "{text}");
}

#[test]
fn a_transition_is_not_counted_as_a_refinement() {
    let p = Project::new("counted");
    p.file("steps.dg", "shared n: u64 = 0; proc p { store n = 1; } transition grows: old(n) <= n;");
    let (code, text) = finished(&p, &["check", "steps.dg"]);
    assert!(code == Some(0) && text.contains("grows") && !text.contains("1 refinement"), "{text}");
}

#[test]
fn a_run_without_a_spec_names_the_claims_it_did_not_try() {
    let p = Project::new("untried");
    let spec = "spec Counter { var n: u64 = 0; action bump() when n < 3 { n = n + 1; } invariant small: n <= 3; }";
    p.file("alone.dg", spec);
    p.file("beside.dg", &format!("shared n: u64 = 0; proc p {{ store n = 1; }} {spec}"));
    for args in [&["check", "alone.dg", "--prove"][..], &["check", "beside.dg"], &["check", "beside.dg", "--prove"], &["check", "beside.dg", "--prove", "--brief"]] {
        let (code, text) = finished(&p, args);
        assert!(code == Some(0) && text.contains("`small` is a claim of `spec Counter`, which this run did not try"), "{args:?}: {text}");
    }
    let (code, text) = finished(&p, &["check", "beside.dg", "--spec", "Counter", "--prove"]);
    assert!(code == Some(0) && text.contains("small") && !text.contains("did not try"), "{text}");
}

#[test]
fn a_missing_solver_is_named_with_its_flag() {
    let p = Project::new("no-solver");
    p.file("query.smt2", "(set-logic QF_UF) (declare-const p Bool) (assert p) (assert (not p)) (check-sat)");
    let said = error(p.run(&["certificate", "query.smt2", "--export", "no-such-solver"]));
    assert!(said.contains("--export no-such-solver"), "{said}");
}

#[test]
fn help_names_one_default_compiler_and_no_solver_to_install() {
    let p = Project::new("defaults");
    let build = stdout(p.run(&["help", "build"]));
    assert!(build.contains("Cargo package          llvm") && !build.contains("(default for") && !build.contains("(default)   "), "{build}");
    for page in ["build", "check", "audit", "lock", "prove"] {
        let text = stdout(p.run(&["help", page]));
        assert!(!text.to_lowercase().contains("z3"), "{page}: {text}");
    }
    assert!(stdout(p.run(&["--help"])).contains("  z3  "));
    p.file("query.smt2", "(assert true) (check-sat)");
    assert_eq!(stdout(p.run(&["z3", "query.smt2"])), "sat\n");
}
