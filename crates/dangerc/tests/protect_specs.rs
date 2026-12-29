//! End-to-end CLI tests for `--protect-specs <git-ref>` and `danger audit` lemma ablation.
#![cfg(unix)]
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::Command;

struct Repo(PathBuf);

impl Repo {
    fn new(label: &str) -> Self {
        static MADE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = MADE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("danger-protect-cli-{label}-{}-{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).unwrap();
        let repo = Self(path);
        repo.git(&["init", "-q"]);
        repo.git(&["config", "user.email", "test@example.com"]);
        repo.git(&["config", "user.name", "Test"]);
        repo
    }

    fn git(&self, args: &[&str]) {
        let out = Command::new("git").current_dir(&self.0).args(args).output().unwrap();
        assert!(out.status.success(), "git {args:?} failed: {}", String::from_utf8_lossy(&out.stderr));
    }

    fn commit(&self, name: &str, content: &str) {
        std::fs::write(self.0.join(name), content).unwrap();
        self.git(&["add", name]);
        self.git(&["commit", "-q", "-m", "commit"]);
    }

    fn write(&self, name: &str, content: &str) {
        std::fs::write(self.0.join(name), content).unwrap();
    }

    fn danger(&self, args: &[&str]) -> (i32, String, String) {
        let output = start::danger()
            .args(args)
            .current_dir(&self.0)
            .env("DANGER_HOME", Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
            .env("DANGER_TARGET_DIR", self.0.join("target"))
            .env("CARGO_NET_OFFLINE", "true")
            .output()
            .unwrap();
        (
            output.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&output.stdout).into_owned(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    }
}

impl Drop for Repo {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const MODEL: &str = r#"
variant bug;
shared x: u8 = 0;
proc p {
    if bug { store x = 20; } else { store x = 1; }
}
invariant bounded: x <= 10;
expect [] => pass;
expect [bug] => violates bounded;
"#;

#[test]
fn protect_specs_allows_untouched_and_stronger_specs_across_commands() {
    let repo = Repo::new("pass");
    repo.commit("m.dg", MODEL);

    // Untouched passes `check`.
    let (code, stdout, stderr) = repo.danger(&["check", "m.dg", "--protect-specs", "HEAD"]);
    assert_eq!(code, 0, "stdout: {stdout}\nstderr: {stderr}");

    // Adding a stronger invariant still passes `check` and `test`.
    repo.write("m.dg", &format!("{MODEL}\ninvariant extra: x < 100;\n"));
    let (code, stdout, stderr) = repo.danger(&["check", "m.dg", "--protect-specs", "HEAD"]);
    assert_eq!(code, 0, "stdout: {stdout}\nstderr: {stderr}");

    let (code, stdout, stderr) = repo.danger(&["test", "m.dg", "--protect-specs", "HEAD"]);
    assert_eq!(code, 0, "stdout: {stdout}\nstderr: {stderr}");
}

#[test]
fn protect_specs_fails_on_drift_in_check_test_audit_and_prove_with_json_brief_and_sarif() {
    let repo = Repo::new("drift");
    repo.commit("m.dg", MODEL);

    // Weaken invariant and add an accept gap.
    let drifted = MODEL
        .replace("invariant bounded: x <= 10;", "invariant bounded: x <= 50;")
        + "\naccept overflow: \"ignored\";\n";
    repo.write("m.dg", &drifted);

    for cmd in ["check", "test", "audit", "prove"] {
        let (code, stdout, stderr) = repo.danger(&[cmd, "m.dg", "--protect-specs", "HEAD", "--json"]);
        assert_eq!(code, 1, "{cmd} --json expected exit 1:\nstdout: {stdout}\nstderr: {stderr}");
        assert!(stdout.contains("\"outcome\":\"spec_drift\""), "{cmd}: {stdout}");
        assert!(stdout.contains("\"modified_invariant\""), "{cmd}: {stdout}");
        assert!(stdout.contains("\"added_accept\""), "{cmd}: {stdout}");

        let (code, stdout, stderr) = repo.danger(&[cmd, "m.dg", "--protect-specs", "HEAD", "--brief"]);
        assert_eq!(code, 1, "{cmd} --brief expected exit 1:\nstdout: {stdout}\nstderr: {stderr}");
        assert!(stdout.contains("\"protect_specs\""), "{cmd}: {stdout}");

        let (code, stdout, stderr) = repo.danger(&[cmd, "m.dg", "--protect-specs", "HEAD", "--sarif"]);
        assert_eq!(code, 1, "{cmd} --sarif expected exit 1:\nstdout: {stdout}\nstderr: {stderr}");
        assert!(stdout.contains("\"version\":\"2.1.0\""), "{cmd}: {stdout}");
        assert!(stdout.contains("\"danger/spec-drift\""), "{cmd}: {stdout}");
    }
}

#[test]
fn audit_reports_redundant_and_load_bearing_lemmas_in_json_and_sarif() {
    let repo = Repo::new("lemmas");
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
    repo.write("m.dg", model);

    let (code, stdout, stderr) = repo.danger(&["audit", "m.dg", "--json"]);
    assert_eq!(code, 2, "expected weak audit exit 2:\nstdout: {stdout}\nstderr: {stderr}");
    assert!(stdout.contains("\"name\":\"y_even\""), "{stdout}");
    assert!(stdout.contains("\"status\":\"load_bearing\""), "{stdout}");
    assert!(stdout.contains("\"name\":\"y_redundant\""), "{stdout}");
    assert!(stdout.contains("\"status\":\"redundant\""), "{stdout}");

    let (code, stdout, stderr) = repo.danger(&["audit", "m.dg", "--sarif"]);
    assert_eq!(code, 2, "expected weak audit exit 2:\nstdout: {stdout}\nstderr: {stderr}");
    assert!(stdout.contains("\"danger/redundant-lemma\""), "{stdout}");
    assert!(stdout.contains("y_redundant"), "{stdout}");
}
