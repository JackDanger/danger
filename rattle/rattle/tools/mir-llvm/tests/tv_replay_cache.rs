//! End-to-end integration tests for content-addressed per-function proof replay
//! caching in `mir-llvm emit --verify-codegen` and `mir-llvm replay-codegen`.
#[allow(dead_code)]
#[path = "../src/decode.rs"]
mod decode;
#[allow(dead_code)]
#[path = "../src/encode.rs"]
mod encode;
#[allow(dead_code)]
#[path = "../src/mir.rs"]
mod mir;
#[allow(dead_code)]
#[path = "../src/program.rs"]
mod program;
#[allow(dead_code)]
#[path = "../src/fx.rs"]
mod fx;

use mir::{BinaryOp, Entry, Function, FunctionRef, IntTy, Mode, Operand, Rvalue, Statement, Ty};
use program::item_id;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn find_llvm_bin() -> Option<PathBuf> {
    let candidates = [
        std::env::var_os("LLVM_BIN").map(PathBuf::from),
        Some(PathBuf::from("/opt/homebrew/opt/llvm@22/bin")),
        Some(PathBuf::from("/opt/homebrew/opt/llvm@19/bin")),
        Some(PathBuf::from("/opt/homebrew/opt/llvm/bin")),
        Some(PathBuf::from("/usr/local/opt/llvm/bin")),
        Some(PathBuf::from("/usr/bin")),
    ];
    candidates.into_iter().flatten().find(|dir| {
        dir.join("opt").is_file()
            && dir.join("llc").is_file()
            && dir.join("llvm-objdump").is_file()
    })
}

fn find_z3() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("DANGER_Z3").filter(|v| !v.is_empty()) {
        let path = PathBuf::from(p);
        if path.is_file() {
            return Some(path);
        }
    }
    for dir in ["/opt/homebrew/bin", "/usr/local/bin", "/usr/bin"] {
        let p = PathBuf::from(dir).join("z3");
        if p.is_file() {
            return Some(p);
        }
    }
    None
}

fn find_or_build_antt(antt_home: &Path) -> PathBuf {
    if let Some(p) = std::env::var_os("ANTT").filter(|v| !v.is_empty()) {
        return PathBuf::from(p);
    }
    let release = antt_home.join("target/release/antt");
    if release.is_file() {
        return release;
    }
    // Reuse an already-built test AnTT binary under target/ if present.
    let exe = std::env::current_exe().unwrap();
    let tv_tools_antt = exe.parent().unwrap().join("tv-tools/antt/debug/antt");
    if tv_tools_antt.is_file() {
        return tv_tools_antt;
    }
    let build_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/debug/build/mir-llvm");
    if let Ok(entries) = fs::read_dir(&build_root) {
        for entry in entries.flatten() {
            let candidate = entry.path().join("out/tv-tools/antt/debug/antt");
            if candidate.is_file() {
                return candidate;
            }
        }
    }
    let dest = exe.parent().unwrap().join("tv-tools/antt");
    let status = Command::new(env!("CARGO"))
        .args(["build", "--locked", "-p", "antt", "--bin", "antt"])
        .arg("--manifest-path")
        .arg(antt_home.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&dest)
        .status()
        .expect("build bundled AnTT");
    assert!(status.success(), "building bundled AnTT failed");
    dest.join("debug/antt")
}

fn write_executable(path: &Path, content: &str) {
    fs::write(path, content).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
    }
}

fn read_count(path: &Path) -> usize {
    fs::read_to_string(path)
        .unwrap_or_default()
        .lines()
        .count()
}

fn reset_count(path: &Path) {
    let _ = fs::remove_file(path);
}

fn make_add_fn(delta: u128) -> Function {
    let u32_ty = Ty::Int(IntTy::U32);
    Function {
        generics: Default::default(),
        parameters: vec![u32_ty],
        result: u32_ty,
        variables: vec![u32_ty],
        entry: Entry::Start,
        body: vec![
            Statement::Assign(
                1,
                Rvalue::Binary(
                    BinaryOp::Add(Mode::Wrapping),
                    u32_ty,
                    Operand::Copy(0),
                    Operand::Constant(u32_ty, delta),
                ),
            ),
            Statement::Return(Operand::Copy(1)),
        ],
    }
}

fn make_caller_fn(callee: u64) -> Function {
    let u32_ty = Ty::Int(IntTy::U32);
    Function {
        generics: Default::default(),
        parameters: vec![u32_ty],
        result: u32_ty,
        variables: vec![u32_ty, u32_ty],
        entry: Entry::Start,
        body: vec![
            Statement::Call(
                1,
                FunctionRef::Function(callee, vec![]),
                vec![Operand::Copy(0)],
            ),
            Statement::Assign(
                2,
                Rvalue::Binary(
                    BinaryOp::Add(Mode::Wrapping),
                    u32_ty,
                    Operand::Copy(1),
                    Operand::Constant(u32_ty, 2),
                ),
            ),
            Statement::Return(Operand::Copy(2)),
        ],
    }
}

fn make_mask_fn(mask: u128) -> Function {
    let u32_ty = Ty::Int(IntTy::U32);
    Function {
        generics: Default::default(),
        parameters: vec![u32_ty],
        result: u32_ty,
        variables: vec![u32_ty],
        entry: Entry::Start,
        body: vec![
            Statement::Assign(
                1,
                Rvalue::Binary(
                    BinaryOp::BitAnd,
                    u32_ty,
                    Operand::Copy(0),
                    Operand::Constant(u32_ty, mask),
                ),
            ),
            Statement::Return(Operand::Copy(1)),
        ],
    }
}

fn write_unit(path: &Path, helper_delta: u128, mask: u128) {
    let helper_id = item_id(&["demo", "helper"]);
    let caller_id = item_id(&["demo", "caller"]);
    let unchanged_id = item_id(&["demo", "unchanged"]);
    let mut template = b"rattle 1 mir\n".to_vec();
    template.extend_from_slice(&0u64.to_le_bytes());
    template.extend_from_slice(&[0u8; 12]);
    let bytes = encode::unit_file(
        &template,
        &[
            (helper_id, "demo::helper".into(), make_add_fn(helper_delta)),
            (
                caller_id,
                "demo::caller".into(),
                make_caller_fn(helper_id),
            ),
            (
                unchanged_id,
                "demo::unchanged".into(),
                make_mask_fn(mask),
            ),
        ],
    )
    .unwrap();
    fs::write(path, bytes).unwrap();
    fs::write(format!("{}.inline", path.display()), "format 1\n").unwrap();
}

fn run_mir_llvm(
    args: &[&str],
    llvm_bin: &Path,
    z3: &Path,
    antt_home: &Path,
    antt: &Path,
    extra_env: &[(&str, &str)],
) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_mir-llvm"));
    cmd.args(args)
        .env("LLVM_BIN", llvm_bin)
        .env("DANGER_Z3", z3)
        .env("ANTT_HOME", antt_home)
        .env("ANTT", antt);
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.output().expect("execute mir-llvm")
}

#[test]
fn end_to_end_incremental_replay_cache_and_tamper_rejection() {
    let Some(llvm_bin) = find_llvm_bin() else {
        eprintln!("skipping end-to-end TV cache test: opt/llc/llvm-objdump not found");
        return;
    };
    let Some(real_z3) = find_z3() else {
        eprintln!("skipping end-to-end TV cache test: z3 not found");
        return;
    };
    let antt_home = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../antt")
        .canonicalize()
        .expect("bundled AnTT home");
    let real_antt = find_or_build_antt(&antt_home);

    let tmp = std::env::temp_dir().join(format!("danger-tv-e2e-cache-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let cache_dir = tmp.join("cache");
    let z3_log = tmp.join("z3.count");
    let antt_log = tmp.join("antt.count");
    let z3_wrap = tmp.join("z3-wrap.sh");
    let antt_wrap = tmp.join("antt-wrap.sh");
    let z3_sub = if real_z3
        .file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|n| n == "danger" || n == "danger.exe" || n.starts_with("danger-"))
    {
        " z3"
    } else {
        ""
    };
    write_executable(
        &z3_wrap,
        &format!(
            "#!/bin/sh\necho 1 >> \"{}\"\nexec \"{}\"{z3_sub} \"$@\"\n",
            z3_log.display(),
            real_z3.display()
        ),
    );
    write_executable(
        &antt_wrap,
        &format!(
            "#!/bin/sh\necho 1 >> \"{}\"\nexec \"{}\" \"$@\"\n",
            antt_log.display(),
            real_antt.display()
        ),
    );

    let rtm_v1 = tmp.join("v1.rtm");
    write_unit(&rtm_v1, 1, 255);
    let facts_v1 = tmp.join("v1.pfacts");
    fs::write(
        &facts_v1,
        "format 1\n\
         param_range helper 0 0 1000 u\n\
         param_range caller 0 0 1000 u\n\
         param_range unchanged 0 0 1000 u\n",
    )
    .unwrap();
    let obj_v1 = tmp.join("v1.o");

    let target = "aarch64";
    let triple = "arm64-apple-macosx14.0.0";
    let layout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32";

    // 1. Cold run: all 3 functions checked via Z3 + AnTT.
    reset_count(&z3_log);
    reset_count(&antt_log);
    let out = run_mir_llvm(
        &[
            "emit",
            "--verify-codegen",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            "--crate",
            "demo",
            "--target",
            target,
            "--target-triple",
            triple,
            "--target-datalayout",
            layout,
            "--proof-facts",
            facts_v1.to_str().unwrap(),
            "--output",
            obj_v1.to_str().unwrap(),
            rtm_v1.to_str().unwrap(),
        ],
        &llvm_bin,
        &z3_wrap,
        &antt_home,
        &antt_wrap,
        &[],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "cold emit failed:\n{stderr}");
    assert!(
        stderr.contains("TV cache: 0 hit(s), 3 re-checked"),
        "expected 0 hits / 3 re-checked:\n{stderr}"
    );
    let cold_z3 = read_count(&z3_log);
    assert!(cold_z3 >= 6, "expected Z3 queries on cold run, got {cold_z3}");
    assert_eq!(read_count(&antt_log), 1, "expected 1 AnTT run on cold run");

    // 2. Warm replay-codegen: 100% cache hit, 0 SMT queries, 0 AnTT runs, identical receipts.
    reset_count(&z3_log);
    reset_count(&antt_log);
    let out = run_mir_llvm(
        &[
            "replay-codegen",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            obj_v1.to_str().unwrap(),
        ],
        &llvm_bin,
        &z3_wrap,
        &antt_home,
        &antt_wrap,
        &[],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "warm replay failed:\n{stderr}");
    assert!(
        stderr.contains("TV cache: 3 hit(s), 0 re-checked (0 SMT queries run,"),
        "expected full cache hit:\n{stderr}"
    );
    assert_eq!(read_count(&z3_log), 0, "warm replay must run 0 Z3 queries");
    assert_eq!(read_count(&antt_log), 0, "warm replay must run 0 AnTT checks");

    // 3. --no-cache opt-out: re-runs all Z3 queries and AnTT.
    reset_count(&z3_log);
    reset_count(&antt_log);
    let out = run_mir_llvm(
        &["replay-codegen", "--no-cache", obj_v1.to_str().unwrap()],
        &llvm_bin,
        &z3_wrap,
        &antt_home,
        &antt_wrap,
        &[],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "--no-cache replay failed:\n{stderr}");
    assert!(!stderr.contains("TV cache:"), "unexpected cache log:\n{stderr}");
    assert_eq!(read_count(&z3_log), cold_z3);
    assert_eq!(read_count(&antt_log), 1);

    // 4. 1-function edit on independent `unchanged`: 2 hits (`helper`, `caller`), 1 re-checked (`unchanged`).
    let rtm_v2 = tmp.join("v2.rtm");
    write_unit(&rtm_v2, 1, 127);
    let obj_v2 = tmp.join("v2.o");
    reset_count(&z3_log);
    reset_count(&antt_log);
    let out = run_mir_llvm(
        &[
            "emit",
            "--verify-codegen",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            "--crate",
            "demo",
            "--target",
            target,
            "--target-triple",
            triple,
            "--target-datalayout",
            layout,
            "--proof-facts",
            facts_v1.to_str().unwrap(),
            "--output",
            obj_v2.to_str().unwrap(),
            rtm_v2.to_str().unwrap(),
        ],
        &llvm_bin,
        &z3_wrap,
        &antt_home,
        &antt_wrap,
        &[],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "1-fn edit v2 failed:\n{stderr}");
    assert!(
        stderr.contains("TV cache: 2 hit(s), 1 re-checked"),
        "expected 2 hits / 1 re-checked:\n{stderr}"
    );
    let one_fn_z3 = read_count(&z3_log);
    assert!(
        one_fn_z3 > 0 && one_fn_z3 < cold_z3,
        "expected partial Z3 run: {one_fn_z3} vs cold {cold_z3}"
    );
    assert_eq!(read_count(&antt_log), 1);

    // 5. 1-function edit on callee `helper`: 1 hit (`unchanged`), 2 re-checked (`helper` + `caller`).
    let rtm_v3 = tmp.join("v3.rtm");
    write_unit(&rtm_v3, 3, 255);
    let obj_v3 = tmp.join("v3.o");
    reset_count(&z3_log);
    reset_count(&antt_log);
    let out = run_mir_llvm(
        &[
            "emit",
            "--verify-codegen",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            "--crate",
            "demo",
            "--target",
            target,
            "--target-triple",
            triple,
            "--target-datalayout",
            layout,
            "--proof-facts",
            facts_v1.to_str().unwrap(),
            "--output",
            obj_v3.to_str().unwrap(),
            rtm_v3.to_str().unwrap(),
        ],
        &llvm_bin,
        &z3_wrap,
        &antt_home,
        &antt_wrap,
        &[],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "callee edit v3 failed:\n{stderr}");
    assert!(
        stderr.contains("TV cache: 1 hit(s), 2 re-checked"),
        "expected 1 hit / 2 re-checked on callee edit:\n{stderr}"
    );

    // 6a. Narrowing callee `helper`'s contract to 0..=500 while `caller` allows 0..=1000:
    // MUST force a cache miss on `caller` and REJECT (counterexample at x=501..1000).
    let facts_v4_bad = tmp.join("v4-bad.pfacts");
    fs::write(
        &facts_v4_bad,
        "format 1\n\
         param_range helper 0 0 500 u\n\
         param_range caller 0 0 1000 u\n\
         param_range unchanged 0 0 1000 u\n",
    )
    .unwrap();
    let out = run_mir_llvm(
        &[
            "emit",
            "--verify-codegen",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            "--crate",
            "demo",
            "--target",
            target,
            "--target-triple",
            triple,
            "--target-datalayout",
            layout,
            "--proof-facts",
            facts_v4_bad.to_str().unwrap(),
            "--output",
            tmp.join("v4-bad.o").to_str().unwrap(),
            rtm_v1.to_str().unwrap(),
        ],
        &llvm_bin,
        &z3_wrap,
        &antt_home,
        &antt_wrap,
        &[],
    );
    assert!(
        !out.status.success(),
        "narrowed callee contract violated by caller must be rejected"
    );
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("translation counterexample"),
        "expected translation counterexample:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );

    // 6b. Widening callee `helper`'s contract to 0..=2000:
    // `unchanged` hits cache, BOTH `helper` and `caller` re-check and succeed.
    let facts_v4 = tmp.join("v4.pfacts");
    fs::write(
        &facts_v4,
        "format 1\n\
         param_range helper 0 0 2000 u\n\
         param_range caller 0 0 1000 u\n\
         param_range unchanged 0 0 1000 u\n",
    )
    .unwrap();
    let obj_v4 = tmp.join("v4.o");
    let out = run_mir_llvm(
        &[
            "emit",
            "--verify-codegen",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            "--crate",
            "demo",
            "--target",
            target,
            "--target-triple",
            triple,
            "--target-datalayout",
            layout,
            "--proof-facts",
            facts_v4.to_str().unwrap(),
            "--output",
            obj_v4.to_str().unwrap(),
            rtm_v1.to_str().unwrap(),
        ],
        &llvm_bin,
        &z3_wrap,
        &antt_home,
        &antt_wrap,
        &[],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "callee contract edit v4 failed:\n{stderr}");
    assert!(
        stderr.contains("TV cache: 1 hit(s), 2 re-checked"),
        "expected 1 hit / 2 re-checked on callee contract edit:\n{stderr}"
    );

    // 7. Negative tamper tests with warm cache:
    // (a) Tampered callee in optimized IR -> cache miss & rejected.
    let tamper_llvm = tmp.join("tamper-llvm");
    fs::create_dir_all(&tamper_llvm).unwrap();
    for tool in ["llc", "llvm-objdump"] {
        #[cfg(unix)]
        std::os::unix::fs::symlink(llvm_bin.join(tool), tamper_llvm.join(tool)).unwrap();
    }
    write_executable(
        &tamper_llvm.join("opt"),
        &format!(
            "#!/bin/sh\nset -eu\n\"{}\" \"$@\"\n\
             python3 -c 'import sys; p=sys.argv[1]; s=open(p).read(); \
             assert \"add i32 %arg0, 1\" in s or \"add nuw nsw i32 %arg0, 1\" in s; \
             s=s.replace(\"add nuw nsw i32 %arg0, 1\", \"add nuw nsw i32 %arg0, 9\", 1).replace(\"add i32 %arg0, 1\", \"add i32 %arg0, 9\", 1); \
             open(p, \"w\").write(s)' optimized.ll\n",
            llvm_bin.join("opt").display()
        ),
    );
    let out = run_mir_llvm(
        &[
            "emit",
            "--verify-codegen",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            "--crate",
            "demo",
            "--target",
            target,
            "--target-triple",
            triple,
            "--target-datalayout",
            layout,
            "--proof-facts",
            facts_v1.to_str().unwrap(),
            "--output",
            tmp.join("tamper-callee.o").to_str().unwrap(),
            rtm_v1.to_str().unwrap(),
        ],
        &tamper_llvm,
        &z3_wrap,
        &antt_home,
        &antt_wrap,
        &[],
    );
    assert!(
        !out.status.success(),
        "tampered callee must be rejected even with warm cache"
    );
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("translation counterexample"),
        "expected translation counterexample:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );

    // (b) Tampered contract (false ret_range on `unchanged`) -> cache miss & rejected.
    let bad_facts = tmp.join("bad.pfacts");
    fs::write(
        &bad_facts,
        "format 1\n\
         param_range helper 0 0 1000 u\n\
         param_range caller 0 0 1000 u\n\
         param_range unchanged 0 0 1000 u\n\
         ret_range unchanged 0 10 u\n",
    )
    .unwrap();
    let out = run_mir_llvm(
        &[
            "emit",
            "--verify-codegen",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            "--crate",
            "demo",
            "--target",
            target,
            "--target-triple",
            triple,
            "--target-datalayout",
            layout,
            "--proof-facts",
            bad_facts.to_str().unwrap(),
            "--output",
            tmp.join("tamper-contract.o").to_str().unwrap(),
            rtm_v1.to_str().unwrap(),
        ],
        &llvm_bin,
        &z3_wrap,
        &antt_home,
        &antt_wrap,
        &[],
    );
    assert!(!out.status.success(), "tampered contract must be rejected");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("translation counterexample"),
        "expected translation counterexample:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );

    // (c) Tampered ABI/flags (mutated target triple in optimized IR) -> rejected even with warm cache.
    let tamper_abi_llvm = tmp.join("tamper-abi-llvm");
    fs::create_dir_all(&tamper_abi_llvm).unwrap();
    for tool in ["llc", "llvm-objdump"] {
        #[cfg(unix)]
        std::os::unix::fs::symlink(llvm_bin.join(tool), tamper_abi_llvm.join(tool)).unwrap();
    }
    write_executable(
        &tamper_abi_llvm.join("opt"),
        &format!(
            "#!/bin/sh\nset -eu\n\"{}\" \"$@\"\n\
             python3 -c 'p=\"optimized.ll\"; s=open(p).read(); \
             s=s.replace(\"arm64-apple-macosx14.0.0\", \"arm64-apple-macosx15.0.0\", 1); \
             open(p, \"w\").write(s)'\n",
            llvm_bin.join("opt").display()
        ),
    );
    let out = run_mir_llvm(
        &[
            "replay-codegen",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            obj_v1.to_str().unwrap(),
        ],
        &tamper_abi_llvm,
        &z3_wrap,
        &antt_home,
        &antt_wrap,
        &[],
    );
    assert!(!out.status.success(), "tampered ABI target triple must be rejected");

    // (d) Tampered machine instruction byte in installed `v1.o` -> replay rejects.
    let orig_obj = fs::read(&obj_v1).unwrap();
    let mut bad_obj = orig_obj.clone();
    *bad_obj.last_mut().unwrap() ^= 0xff;
    fs::write(&obj_v1, &bad_obj).unwrap();
    let out = run_mir_llvm(
        &[
            "replay-codegen",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            obj_v1.to_str().unwrap(),
        ],
        &llvm_bin,
        &z3_wrap,
        &antt_home,
        &antt_wrap,
        &[],
    );
    assert!(!out.status.success(), "tampered object bytes must be rejected");
    fs::write(&obj_v1, &orig_obj).unwrap();

    // (e) Tampered relocation injected into objdump -> rejected.
    let tamper_reloc_llvm = tmp.join("tamper-reloc-llvm");
    fs::create_dir_all(&tamper_reloc_llvm).unwrap();
    for tool in ["opt", "llc"] {
        #[cfg(unix)]
        std::os::unix::fs::symlink(llvm_bin.join(tool), tamper_reloc_llvm.join(tool)).unwrap();
    }
    write_executable(
        &tamper_reloc_llvm.join("llvm-objdump"),
        &format!(
            "#!/bin/sh\nset -eu\n\"{}\" \"$@\" | \
             python3 -c 'import sys; s=sys.stdin.read(); \
             s=s.replace(\"<_unchanged>:\\n\", \"<_unchanged>:\\n       0: ARM64_RELOC_BRANCH26 _helper\\n\", 1); \
             sys.stdout.write(s)'\n",
            llvm_bin.join("llvm-objdump").display()
        ),
    );
    let out = run_mir_llvm(
        &[
            "replay-codegen",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            obj_v1.to_str().unwrap(),
        ],
        &tamper_reloc_llvm,
        &z3_wrap,
        &antt_home,
        &antt_wrap,
        &[],
    );
    assert!(!out.status.success(), "tampered relocation must be rejected");

    // (f1) Tampered cached `.tvcache` entry -> forces cache miss and re-checks via Z3 + AnTT.
    let mut cache_entries: Vec<PathBuf> = fs::read_dir(&cache_dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "tvcache"))
        .collect();
    cache_entries.sort();
    assert!(!cache_entries.is_empty());
    // Corrupt ALL cache entries so replay MUST miss and re-verify every function.
    for path in &cache_entries {
        let mut bytes = fs::read(path).unwrap();
        let mid = bytes.len() / 2;
        bytes[mid] ^= 0x5a;
        fs::write(path, bytes).unwrap();
    }
    reset_count(&z3_log);
    reset_count(&antt_log);
    let out = run_mir_llvm(
        &[
            "replay-codegen",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            obj_v1.to_str().unwrap(),
        ],
        &llvm_bin,
        &z3_wrap,
        &antt_home,
        &antt_wrap,
        &[],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "recovery from corrupt cache failed:\n{stderr}");
    assert!(
        stderr.contains("TV cache: 0 hit(s), 3 re-checked"),
        "corrupted cache entries must force full re-check:\n{stderr}"
    );
    assert_eq!(read_count(&z3_log), cold_z3);
    assert_eq!(read_count(&antt_log), 1);

    // (f2) Tampered receipt or proof in `v1.o.tv/` -> rejected even with warm cache!
    let tv_dir = tmp.join("v1.o.tv");
    for rel in [
        "unchanged.tvcert",
        "queries/unchanged-1.smt2",
        "src/Instances.antt",
    ] {
        let target_file = tv_dir.join(rel);
        let orig = fs::read(&target_file).unwrap();
        let mut tampered = orig.clone();
        tampered.push(b'\n');
        fs::write(&target_file, &tampered).unwrap();
        let out = run_mir_llvm(
            &[
                "replay-codegen",
                "--cache-dir",
                cache_dir.to_str().unwrap(),
                obj_v1.to_str().unwrap(),
            ],
            &llvm_bin,
            &z3_wrap,
            &antt_home,
            &antt_wrap,
            &[],
        );
        assert!(
            !out.status.success(),
            "tampering {rel} must be rejected even with warm cache"
        );
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("TV replay mismatch"),
            "expected TV replay mismatch for {rel}:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        fs::write(&target_file, &orig).unwrap();
    }

    let _ = fs::remove_dir_all(&tmp);
}
