use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn danger_bin() -> &'static str {
    env!("CARGO_BIN_EXE_danger")
}

fn write_temp_dg(name: &str, body: &str) -> (PathBuf, PathBuf) {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("danger_antt_e2e_{}_{}_{}", std::process::id(), name, id));
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.dg"));
    fs::write(&path, body).unwrap();
    let cache = dir.join("cache");
    (path, cache)
}

fn run_check(path: &PathBuf, cache_dir: &PathBuf) -> Output {
    Command::new(danger_bin())
        .args(["check", "--prove"])
        .arg(path)
        .env("DANGER_ANTT_CACHE", cache_dir)
        .output()
        .expect("failed to execute danger binary")
}

fn combined(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

#[test]
fn antt_passing_proof_and_cache_hit() {
    let (path, cache) = write_temp_dg(
        "antt_ok",
        r#"shared seq: u64 = 0;
proc worker {
    fetch seq += 1;
}
invariant seq_nonneg: seq >= 0;
"#,
    );

    let first = run_check(&path, &cache);
    let txt1 = combined(&first);
    assert!(first.status.success(), "expected AnTT pass, got:\n{txt1}");
    if txt1.contains("skipped AnTT") {
        return; // environment without prebuilt antt
    }
    assert!(txt1.contains("AnTT verified"), "expected AnTT verified, got:\n{txt1}");

    // Second run with the same content must hit the incremental proof cache.
    let second = run_check(&path, &cache);
    let txt2 = combined(&second);
    assert!(second.status.success(), "expected cached AnTT pass, got:\n{txt2}");
    assert!(txt2.contains("cache hit"), "expected cache hit on second run, got:\n{txt2}");
}

#[test]
fn antt_failing_proof_maps_diagnostic_back_to_dg_line() {
    let (path, cache) = write_temp_dg(
        "antt_bad",
        "shared seq: u64 = 0;\nproc worker {\n    fetch seq += 1;\n}\ninvariant impossible: false;\n",
    );

    let out = run_check(&path, &cache);
    let txt = combined(&out);
    if txt.contains("skipped AnTT") {
        return; // environment without prebuilt antt
    }
    assert!(!out.status.success(), "expected AnTT failure, got:\n{txt}");
    let expected_loc = format!("{}:5:", path.display());
    assert!(
        txt.contains(&expected_loc),
        "expected diagnostic mapped back to `{expected_loc}`, got:\n{txt}"
    );
}

#[test]
fn antt_checks_project_proofs_src_and_catches_broken_antt_file() {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("danger_antt_proj_{}_{}", std::process::id(), id));
    let proofs_src = dir.join("proofs").join("src");
    fs::create_dir_all(&proofs_src).unwrap();
    let cache = dir.join("cache");

    // Valid .dg file with a broken hand-written proof in proofs/src/Broken.antt.
    let dg_path = dir.join("model.dg");
    fs::write(
        &dg_path,
        "shared seq: u64 = 0;\nproc worker {\n    fetch seq += 1;\n}\ninvariant seq_nonneg: seq >= 0;\n",
    )
    .unwrap();
    fs::write(proofs_src.join("Lib.antt"), "pub mod Broken\n").unwrap();
    fs::write(
        proofs_src.join("Broken.antt"),
        "from Prim.Native.Nat use ℕ\npub bad : ℕ → ℕ\nbad n = \"nope\"\n",
    )
    .unwrap();

    let out = run_check(&dg_path, &cache);
    let txt = combined(&out);
    if txt.contains("skipped AnTT") {
        return;
    }
    assert!(
        !out.status.success(),
        "expected broken proofs/src/Broken.antt to fail danger check, got:\n{txt}"
    );
    assert!(
        txt.contains("Broken.antt") || txt.contains("AnTT proof failed"),
        "expected Broken.antt failure diagnostic, got:\n{txt}"
    );
}
