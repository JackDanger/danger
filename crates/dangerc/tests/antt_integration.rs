//! Use the real AnTT kernel when available. The scripted MIR host isolates
//! proof gating from exploration. A deliberately permissive Z3 in selected
//! tests demonstrates that AnTT itself can reject the obligation.
#![cfg(unix)]

#[path = "support/start.rs"]
mod start;

use std::env;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

const EVEN: &str = "shared x: u8 = 0;
proc worker { fetch x += 2; }
invariant even: (x & 1) == 0;
expect [] => pass;";
const GOOD: &str = "from Prim.Native.Nat use ℕ, ◌+◌
from std.Path use refl, ◌≡◌
pub sum : 1 + 1 ≡ 2
sum = refl
";
const HOST: &str = "cat >host-input; echo 'RESULT: PASS, 10 states'";
/// The release `--prove` pins, which a scripted solver must claim to be.
const Z3_PIN: &str = "5.5.0";

fn home() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn live() -> bool {
    let root = env::var_os("ANTT_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| home().join("rattle/antt"));
    let available = env::var_os("ANTT").is_some()
        || ["target/release/antt", "target/debug/antt"]
            .iter()
            .any(|p| root.join(p).is_file());
    if !available {
        eprintln!("skipping live AnTT test. Set ANTT and ANTT_HOME to run it");
    }
    available
}

struct Project(PathBuf);

impl Project {
    fn new() -> Self {
        static COUNTER: AtomicUsize = AtomicUsize::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("danger-antt-test-{}-{id}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let p = Self(dir);
        p.write("model.dg", EVEN);
        p.write(
            "Cargo.toml",
            "[package]\nname='demo'\nversion='0.1.0'\nedition='2021'\n",
        );
        p.write("src/main.rs", "fn main() {}");
        p.script("z3", "cat >/dev/null; printf 'unsat\\ndone\\n'");
        p
    }

    fn write(&self, file: &str, text: &str) {
        let path = self.0.join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn script(&self, file: &str, body: &str) {
        // A scripted z3 must answer `--version` with the pin the resolver
        // wants; the prover refuses anything else before solving.
        let prefix = if file == "z3" {
            format!("if [ \"$1\" = --version ]; then echo 'Z3 version {Z3_PIN} - 64 bit'; exit 0; fi\n")
        } else {
            String::new()
        };
        self.write(file, &format!("#!/bin/sh\n{prefix}{body}\n"));
        fs::set_permissions(self.0.join(file), fs::Permissions::from_mode(0o755)).unwrap();
    }

    fn cmd(&self) -> Command {
        let mut cmd = start::danger();
        let path = env::var_os("PATH").unwrap_or_default();
        let paths = std::iter::once(self.0.clone()).chain(env::split_paths(&path));
        cmd.current_dir(&self.0)
            .args(["check", "model.dg", "--json", "--explorer=local"])
            .env("PATH", env::join_paths(paths).unwrap())
            .env("DANGER_HOME", home())
            .env("DANGER_BUILD_HOST", HOST)
            .env("DANGER_TARGET_DIR", self.0.join("target"))
            .env("DANGER_ANTT_CACHE", self.0.join("old-cache"))
            // Keep the resolver inside this project: the stub, never a
            // managed copy from an earlier run that downloaded one.
            .env("XDG_CACHE_HOME", self.0.join("old-cache"));
        cmd
    }

    fn prove(&self, success: bool) -> String {
        run(self.cmd().arg("--prove"), success)
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn run(cmd: &mut Command, success: bool) -> String {
    let out = cmd.output().unwrap();
    let text = String::from_utf8(out.stdout).unwrap();
    let code = out.status.code();
    assert!(if success { code == Some(0) } else { matches!(code, Some(3 | 4)) }, "{text}\n{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(text.lines().count(), 1, "{text}");
    if !success {
        let outcome = if code == Some(3) { r#""outcome":"refused","verdict":null"# } else { r#""outcome":"error","verdict":null"# };
        assert!(text.contains(outcome), "{text}");
    }
    text
}

#[test]
fn success_status_and_old_cache_markers_are_not_evidence() {
    let p = Project::new();
    p.write("old-cache/0000000000000000.ok", "ok\n");
    fs::create_dir_all(p.0.join("kit/lib/native")).unwrap();
    for body in [
        "exit 0",
        "echo '{\"verdict\":\"accepted\",\"exit_status\":0}'",
        "echo '{\"verdict\":\"accepted\"'",
    ] {
        p.script("checker", body);
        let text = run(
            p.cmd()
                .arg("--prove")
                .env("ANTT", p.0.join("checker"))
                .env("ANTT_HOME", p.0.join("kit")),
            false,
        );
        assert!(text.contains("AnTT proof failed"), "{text}");
        assert!(!p.0.join("host-input").exists());
    }
}

#[test]
fn ordinary_check_never_runs_a_checker_from_the_model_tree() {
    let p = Project::new();
    p.write("proofs/src/Lib.antt", GOOD);
    p.script("rattle/antt/target/release/antt", "touch invoked; exit 1");
    fs::create_dir_all(p.0.join("rattle/antt/lib/native")).unwrap();
    run(p.cmd().env("ANTT", p.0.join("rattle/antt/target/release/antt")), true);
    assert!(!p.0.join("invoked").exists());
}

#[test]
fn real_kernel_checks_masked_atomic_updates_and_reports_wide_limits() {
    if !live() {
        return;
    }
    let p = Project::new();
    p.write(
        "model.dg",
        "shared x: u8 = 254;
shared y: i8 = -128;
shared z: i64 = -1;
proc worker {
    fetch x += 2; fetch x -= 2; fetch x &= 0xfc; fetch x |= 2; fetch x ^= 2;
    store x = 0; swap x = 2; cas_weak x: 2 => 4;
    cas y: -128 => -1;
    fetch z |= 0;
}
invariant unprovable_in_name: 0 == (x & 1);
invariant negative: 0 > y;
invariant wide: z < 0;
expect [] => pass;",
    );
    let text = p.prove(true);
    assert!(
        text.contains("AnTT verified 3 initial predicate(s) and 9 exhaustive byte update lemma(s)"),
        "{text}"
    );
    assert!(text.contains("AnTT step unsupported for i64"), "{text}");
    assert!(text.contains("Z3 checks induction"), "{text}");
}

#[test]
fn real_kernel_rejects_false_base_and_wraparound_despite_a_permissive_solver() {
    if !live() {
        return;
    }
    let p = Project::new();
    for (decl, body, predicate) in [
        ("u8 = 0", "fetch x += 2;", "x > 7"),
        ("u8 = 1", "fetch x += 1;", "x >= 1"),
        ("i8 = 127", "fetch x += 1;", "x >= 0"),
        ("u8 = 1", "cas x: 2 => 0;", "x >= 1"),
        ("u8 = 0", "fetch x += 2;", "false"),
    ] {
        p.write(
            "model.dg",
            &format!("shared x: {decl};\nproc p {{ {body} }}\ninvariant bad: {predicate};\nexpect [] => pass;"),
        );
        let text = p.prove(false);
        assert!(
            text.contains("AnTT proof failed") && text.contains("model.dg:3: TypeMismatch"),
            "{text}"
        );
        assert!(!p.0.join("host-input").exists());
    }
}

#[test]
fn real_project_checks_nested_files_and_never_replaces_obligations() {
    if !live() {
        return;
    }
    let p = Project::new();
    p.write("proofs/src/Lib.antt", "pub mod Obligations\npub mod Nested\n");
    p.write("proofs/src/Obligations.antt", GOOD);
    p.write("proofs/src/Nested.antt", "pub mod Value\n");
    p.write("proofs/src/Nested/Value.antt", GOOD);
    let text = p.prove(true);
    assert!(text.contains("AnTT kernel checked 4 project file(s)"), "{text}");
    assert!(text.contains("AnTT verified 1 initial predicate"), "{text}");
    assert!(!p.0.join("old-cache").exists());
    for file in ["Nested/Value.antt", "Obligations.antt"] {
        let rel = format!("proofs/src/{file}");
        p.write(&rel, &GOOD.replace("≡ 2", "≡ 3"));
        let text = p.prove(false);
        assert!(text.contains(&format!("{rel}:4: TypeMismatch")), "{text}");
        p.write(&rel, GOOD);
    }
}

#[test]
fn refuse_project_changes_between_proof_and_explorer_publication() {
    if !live() {
        return;
    }
    let p = Project::new();
    p.write("proofs/src/Standalone.antt", GOOD);
    let host = format!("echo broken > proofs/src/Standalone.antt; {HOST}");
    let text = run(p.cmd().arg("--prove").env("DANGER_BUILD_HOST", host), false);
    assert!(
        text.contains("AnTT sources") && text.contains("changed during checking"),
        "{text}"
    );
}

#[test]
fn unsupported_predicate_names_the_gap_and_cannot_become_a_proof() {
    let p = Project::new();
    p.write("model.dg", &EVEN.replace("(x & 1) == 0", "x >= 0 || false"));
    let text = p.prove(true);
    assert!(text.contains("cannot prove") && text.contains("expected a comparison"), "{text}");
    assert!(!text.contains("AnTT verified") && !text.contains(r#""status":"proved""#), "{text}");
}

#[test]
fn inconsistent_report_fields_cannot_select_the_first_verdict() {
    let p = Project::new();
    fs::create_dir_all(p.0.join("kit/lib/native")).unwrap();
    p.script(
        "checker",
        r#"echo '{"verdict":"accepted","verdict":"rejected","exit_status":0}'"#,
    );
    let text = run(
        p.cmd()
            .arg("--prove")
            .env("ANTT", p.0.join("checker"))
            .env("ANTT_HOME", p.0.join("kit")),
        false,
    );
    assert!(text.contains("duplicate fields"), "{text}");
}

#[test]
fn real_kernel_checks_wide_constant_store_closure() {
    if !live() {
        return;
    }
    let p = Project::new();
    p.write(
        "model.dg",
        "shared x: u64 = 2;
proc worker { store x = 4; swap x = 8; cas x: 4 => 10; cas x: 3 => 5; }
invariant even: (x & 1) == 0;
expect [] => pass;",
    );
    let text = p.prove(true);
    assert!(
        text.contains("AnTT verified 1 initial predicate(s) and 4 "),
        "{text}"
    );
    assert!(!text.contains("AnTT step unsupported"), "{text}");

    p.write(
        "model.dg",
        "shared x: u64 = 2;
proc worker { cas x: 2 => 3; }
invariant even: (x & 1) == 0;
expect [] => pass;",
    );
    let text = p.prove(false);
    assert!(
        text.contains("AnTT proof failed") && text.contains("model.dg:3: TypeMismatch"),
        "{text}"
    );
}
