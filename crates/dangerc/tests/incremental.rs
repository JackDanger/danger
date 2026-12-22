use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn danger_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_danger"))
}

fn temp_dir(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "danger-inc-test-{label}-{}-{}",
        std::process::id(),
        COUNTER.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn has_local_rattle_toolchain() -> bool {
    let out = Command::new(danger_bin())
        .args(["doctor", "--json"])
        .output();
    let Ok(out) = out else { return false };
    let text = String::from_utf8_lossy(&out.stdout);
    text.contains("\"name\":\"Rattle\"") && text.contains("\"status\":\"ok\"")
}

fn shared_mir_cache() -> PathBuf {
    if let Some(dir) = std::env::var_os("MIR_CACHE").filter(|v| !v.is_empty()) {
        return PathBuf::from(dir);
    }
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/mir")
}

fn run_danger(args: &[&str], cwd: &Path, target_dir: &Path, extra_env: &[(&str, &str)]) -> std::process::Output {
    let mut cmd = Command::new(danger_bin());
    cmd.args(args)
        .current_dir(cwd)
        .env("DANGER_TARGET_DIR", target_dir)
        .env("MIR_CACHE", shared_mir_cache())
        .env("DANGER_DAEMON_IDLE_SECS", "30");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.output().expect("failed to execute danger")
}

#[test]
fn daemon_help_and_status_succeed() {
    let dir = temp_dir("cli");
    let target = dir.join("target");
    let help = run_danger(&["daemon", "--help"], &dir, &target, &[]);
    assert!(help.status.success(), "stderr: {}", String::from_utf8_lossy(&help.stderr));
    let stdout = String::from_utf8_lossy(&help.stdout);
    assert!(stdout.contains("danger daemon <status|stop>"), "stdout: {stdout}");

    let status = run_danger(&["daemon", "status"], &dir, &target, &[]);
    assert!(status.status.success(), "stderr: {}", String::from_utf8_lossy(&status.stderr));

    let stop = run_danger(&["daemon", "stop"], &dir, &target, &[]);
    assert!(stop.status.success(), "stderr: {}", String::from_utf8_lossy(&stop.stderr));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn incremental_cargo_edit_error_recovery_and_features() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir("cargo");
    let pkg = dir.join("app");
    let target = dir.join("target");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("Cargo.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[features]\nalt = []\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.rs"),
        "#[cfg(feature = \"alt\")] fn tag() -> &'static str { \"alt\" }\n\
         #[cfg(not(feature = \"alt\"))] fn tag() -> &'static str { \"base\" }\n\
         fn main() { println!(\"{}:v1\", tag()); }\n",
    )
    .unwrap();

    // 1. Initial build via daemon
    let out1 = run_danger(&["build", "--backend", "rattle", "--unproved"], &pkg, &target, &[]);
    assert!(out1.status.success(), "build 1 failed:\n{}", String::from_utf8_lossy(&out1.stderr));
    let bin1 = PathBuf::from(String::from_utf8_lossy(&out1.stdout).lines().last().unwrap().trim());
    let run1 = Command::new(&bin1).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run1.stdout).trim(), "base:v1");

    // 2. Edit main.rs -> incremental rebuild produces new output
    fs::write(
        pkg.join("src/main.rs"),
        "mod helper;\nfn main() { println!(\"v2:{}\", helper::num()); }\n",
    )
    .unwrap();
    fs::write(pkg.join("src/helper.rs"), "pub fn num() -> u32 { 42 }\n").unwrap();
    let out2 = run_danger(&["build", "--backend", "rattle", "--unproved"], &pkg, &target, &[]);
    assert!(out2.status.success(), "build 2 failed:\n{}", String::from_utf8_lossy(&out2.stderr));
    let bin2 = PathBuf::from(String::from_utf8_lossy(&out2.stdout).lines().last().unwrap().trim());
    let run2 = Command::new(&bin2).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run2.stdout).trim(), "v2:42");

    // 3. Introduce type error -> fails and removes stale binary
    fs::write(pkg.join("src/helper.rs"), "pub fn num() -> u32 { \"nope\" }\n").unwrap();
    let out3 = run_danger(&["build", "--backend", "rattle", "--unproved"], &pkg, &target, &[]);
    assert!(!out3.status.success(), "expected type error to fail build");
    assert!(!bin2.exists(), "stale executable should be removed on failed incremental build");

    // 4. Fix error -> recovery build succeeds with updated output
    fs::write(pkg.join("src/helper.rs"), "pub fn num() -> u32 { 99 }\n").unwrap();
    let out4 = run_danger(&["build", "--backend", "rattle", "--unproved"], &pkg, &target, &[]);
    assert!(out4.status.success(), "recovery failed:\n{}", String::from_utf8_lossy(&out4.stderr));
    let run4 = Command::new(&bin2).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run4.stdout).trim(), "v2:99");

    // 5. Custom --output + DANGER_NO_DAEMON=1 fallback
    let custom = dir.join("custom_out");
    let out5 = run_danger(
        &["build", "--backend", "rattle", "--unproved", "--output", custom.to_str().unwrap()],
        &pkg,
        &target,
        &[("DANGER_NO_DAEMON", "1")],
    );
    assert!(out5.status.success(), "NO_DAEMON failed:\n{}", String::from_utf8_lossy(&out5.stderr));
    let run5 = Command::new(&custom).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run5.stdout).trim(), "v2:99");

    // Cleanly stop isolated daemon
    let _ = run_danger(&["daemon", "stop"], &pkg, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn incremental_standalone_rs_edits() {
    if !cfg!(unix) || !has_local_rattle_toolchain() {
        return;
    }
    let dir = temp_dir("standalone");
    let target = dir.join("target");
    let rs = dir.join("prog.rs");
    fs::write(&rs, "fn main() { println!(\"standalone=1\"); }\n").unwrap();

    let out1 = run_danger(
        &["build", "--backend", "rattle", "--unproved", rs.to_str().unwrap()],
        &dir,
        &target,
        &[],
    );
    assert!(out1.status.success(), "standalone 1 failed:\n{}", String::from_utf8_lossy(&out1.stderr));
    let bin = PathBuf::from(String::from_utf8_lossy(&out1.stdout).lines().last().unwrap().trim());
    let run1 = Command::new(&bin).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run1.stdout).trim(), "standalone=1");

    fs::write(&rs, "fn main() { println!(\"standalone=2\"); }\n").unwrap();
    let out2 = run_danger(
        &["build", "--backend", "rattle", "--unproved", rs.to_str().unwrap()],
        &dir,
        &target,
        &[],
    );
    assert!(out2.status.success(), "standalone 2 failed:\n{}", String::from_utf8_lossy(&out2.stderr));
    let run2 = Command::new(&bin).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run2.stdout).trim(), "standalone=2");

    let _ = run_danger(&["daemon", "stop"], &dir, &target, &[]);
    let _ = fs::remove_dir_all(&dir);
}
