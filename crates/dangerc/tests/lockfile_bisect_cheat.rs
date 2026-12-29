//! End-to-end integration tests for `danger lock`, `danger bisect`, and
//! adversarial "cheat" synthesis in `danger audit`.

use std::path::{Path, PathBuf};
use std::process::Command;

fn danger_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_danger"))
}

fn temp_dir(tag: &str) -> PathBuf {
    static SEQ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "danger-int-p4-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn run_danger(args: &[&str], cwd: &Path) -> std::process::Output {
    let mut cmd = Command::new(danger_bin());
    cmd.current_dir(cwd).args(args);
    if let Some(home) = std::env::var_os("HOME") {
        let cached_z3 = PathBuf::from(home)
            .join(".cache/danger/z3/5.5.0/aarch64-apple-darwin/bin/z3");
        if cached_z3.is_file() && std::env::var_os("DANGER_Z3").is_none() {
            cmd.env("DANGER_Z3", cached_z3);
        }
    }
    cmd.output().expect("failed to execute danger")
}

#[test]
fn cli_lock_generates_verifies_and_reports_drift_with_exit_2() {
    let dir = temp_dir("lock");
    let dg = dir.join("tiny.dg");
    let proof = dir.join("tiny.proof");
    std::fs::write(
        &dg,
        "shared x: u8 = 0;\ninvariant ok: x <= 1;\nproc p { store x = 1; }\n",
    )
    .unwrap();
    std::fs::write(&proof, "x <= 1\n").unwrap();

    // Generate lockfile.
    let gen = run_danger(&["lock", ".", "--json"], &dir);
    assert_eq!(
        gen.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&gen.stderr)
    );
    let gen_out = String::from_utf8_lossy(&gen.stdout);
    assert!(gen_out.contains("\"schema\":\"danger-proof-lock/v1\""), "{gen_out}");
    assert!(gen_out.contains("\"lock_sha256\":\""), "{gen_out}");
    assert!(gen_out.contains("\"antt_clean\":true"), "{gen_out}");
    assert!(dir.join("danger.lock.json").is_file());

    // Check passes cleanly (exit 0).
    let ok = run_danger(&["lock", ".", "--check", "--json"], &dir);
    assert_eq!(ok.status.code(), Some(0));
    let ok_out = String::from_utf8_lossy(&ok.stdout);
    assert!(ok_out.contains("\"ok\":true"), "{ok_out}");

    // Modify `.proof` -> `--check` exits 2 with drifted file.
    std::fs::write(&proof, "x <= 2\n").unwrap();
    let drift = run_danger(&["lock", ".", "--check", "--json"], &dir);
    assert_eq!(drift.status.code(), Some(2), "expected exit 2 on drift");
    let drift_out = String::from_utf8_lossy(&drift.stdout);
    assert!(drift_out.contains("\"ok\":false"), "{drift_out}");
    assert!(drift_out.contains("proof_sha256 changed"), "{drift_out}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn cli_bisect_pinpoints_exact_breaking_commit_end_to_end() {
    let dir = temp_dir("bisect");
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(&dir)
            .env("GIT_AUTHOR_NAME", "Tester")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "Tester")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .args(args)
            .output()
            .expect("git");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_owned()
    };

    git(&["init", "-b", "main"]);
    let model = dir.join("counter.dg");

    // Commit 1 (good)
    std::fs::write(
        &model,
        "shared x: u8 = 0;\ninvariant bounded: x <= 1;\nproc p { store x = 1; }\n",
    )
    .unwrap();
    git(&["add", "counter.dg"]);
    git(&["commit", "-m", "c1: valid model"]);
    let good = git(&["rev-parse", "HEAD"]);

    // Commit 2 (still good)
    std::fs::write(
        &model,
        "// harmless comment\nshared x: u8 = 0;\ninvariant bounded: x <= 1;\nproc p { store x = 1; }\n",
    )
    .unwrap();
    git(&["commit", "-am", "c2: add comment"]);

    // Commit 3 (culprit: breaks invariant)
    std::fs::write(
        &model,
        "shared x: u8 = 0;\ninvariant bounded: x <= 1;\nproc p { store x = 2; }\n",
    )
    .unwrap();
    git(&["commit", "-am", "c3: store 2 breaks bounded"]);
    let culprit_sha = git(&["rev-parse", "HEAD"]);

    // Commit 4 (still broken)
    std::fs::write(
        &model,
        "// still broken\nshared x: u8 = 0;\ninvariant bounded: x <= 1;\nproc p { store x = 2; }\n",
    )
    .unwrap();
    git(&["commit", "-am", "c4: later edit"]);

    // Leave dirty working tree changes to verify bisect does not touch it.
    let dirty = "// dirty uncommitted work\n";
    std::fs::write(&model, dirty).unwrap();

    let out = run_danger(&["bisect", &good, "counter.dg", "--check", "--json"], &dir);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains(&culprit_sha), "expected culprit {culprit_sha} in:\n{stdout}");
    assert!(stdout.contains("c3: store 2 breaks bounded"), "{stdout}");
    assert_eq!(
        std::fs::read_to_string(&model).unwrap(),
        dirty,
        "working tree must not be modified by bisect"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn cli_audit_reports_cheat_accepted_in_text_json_brief_and_sarif() {
    let dir = temp_dir("cheat");
    let rs = dir.join("weak.rs");
    std::fs::write(
        &rs,
        r#"
#[requires(x < 100)]
#[ensures(|ret| ret >= x)]
fn bump(x: u64) -> u64 {
    x + 1
}
"#,
    )
    .unwrap();

    // Text output
    let text = run_danger(&["audit", "weak.rs"], &dir);
    assert_eq!(text.status.code(), Some(2), "expected exit 2 (weak) for cheat_accepted");
    let text_out = String::from_utf8_lossy(&text.stdout);
    assert!(text_out.contains("cheat_accepted"), "{text_out}");
    assert!(text_out.contains("return x"), "{text_out}");

    // JSON output
    let json = run_danger(&["audit", "weak.rs", "--json"], &dir);
    assert_eq!(json.status.code(), Some(2));
    let json_out = String::from_utf8_lossy(&json.stdout);
    assert!(json_out.contains("\"cheats\":["), "{json_out}");
    assert!(json_out.contains("\"status\":\"cheat_accepted\""), "{json_out}");
    assert!(json_out.contains("\"return x\""), "{json_out}");

    // Brief output
    let brief = run_danger(&["audit", "weak.rs", "--brief"], &dir);
    assert_eq!(brief.status.code(), Some(2));
    let brief_out = String::from_utf8_lossy(&brief.stdout);
    assert!(brief_out.contains("\"cheats\":["), "{brief_out}");
    assert!(brief_out.contains("\"cheat_accepted\""), "{brief_out}");

    // SARIF output
    let sarif = run_danger(&["audit", "weak.rs", "--sarif"], &dir);
    assert_eq!(sarif.status.code(), Some(2));
    let sarif_out = String::from_utf8_lossy(&sarif.stdout);
    assert!(sarif_out.contains("\"danger/cheat-accepted\""), "{sarif_out}");

    let _ = std::fs::remove_dir_all(&dir);
}
