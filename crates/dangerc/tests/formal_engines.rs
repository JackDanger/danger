use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn danger_bin() -> &'static str {
    env!("CARGO_BIN_EXE_danger")
}

fn write_temp_dg(name: &str, body: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("danger_formal_e2e_{}_{}_{}", std::process::id(), name, id));
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.dg"));
    fs::write(&path, body).unwrap();
    path
}

fn run_check(path: &PathBuf, extra_args: &[&str]) -> Output {
    let mut cmd = Command::new(danger_bin());
    cmd.arg("check").arg(path);
    for arg in extra_args {
        cmd.arg(arg);
    }
    cmd.output().expect("failed to execute danger binary")
}

fn combined_of(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn stdout_of(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn e2e_exec_graph_mp_pass_and_fail_on_arm64() {
    let bad = write_temp_dg(
        "mp_bad",
        r#"
        shared data: u64 = 0;
        shared flag: u64 = 0;
        proc writer {
            store @relaxed data = 42;
            store @relaxed flag = 1;
        }
        proc reader {
            let f: u64 = load @relaxed flag;
            let d: u64 = load @relaxed data;
        }
        "#,
    );
    let out_bad = run_check(&bad, &["--arch", "aarch64"]);
    let txt_bad = stdout_of(&out_bad);
    assert!(!out_bad.status.success(), "expected failure on relaxed MP, got:\n{txt_bad}");
    assert!(txt_bad.contains("exec-graph MP violation"), "got:\n{txt_bad}");

    let good = write_temp_dg(
        "mp_good",
        r#"
        shared data: u64 = 0;
        shared flag: u64 = 0;
        proc writer {
            store @relaxed data = 42;
            store @release flag = 1;
        }
        proc reader {
            let f: u64 = load @acquire flag;
            let d: u64 = load @relaxed data;
        }
        "#,
    );
    let out_good = run_check(&good, &["--arch", "aarch64", "--optimize"]);
    let txt_good = stdout_of(&out_good);
    assert!(txt_good.contains("exec-graph proved MP publication"), "got:\n{txt_good}");
    assert!(txt_good.contains("store data     @relaxed = @relaxed"), "got:\n{txt_good}");
    assert!(txt_good.contains("store flag     @release = @release"), "got:\n{txt_good}");
    assert!(txt_good.contains("load flag     @acquire = @acquire"), "got:\n{txt_good}");
}

#[test]
fn e2e_durability_crash_cut_pass_and_fail() {
    let bad = write_temp_dg(
        "dur_bad",
        r#"
        #[durable]
        shared header_data: u64 = 0;
        #[durable]
        shared primary_bit: u64 = 0;
        proc writer {
            store header_data = 1;
            store primary_bit = 1;
        }
        "#,
    );
    let out_bad = run_check(&bad, &[]);
    let txt_bad = stdout_of(&out_bad);
    assert!(!out_bad.status.success(), "expected flip-before-flush failure, got:\n{txt_bad}");
    assert!(txt_bad.contains("crash-safety violation"), "got:\n{txt_bad}");

    let good = write_temp_dg(
        "dur_good",
        r#"
        #[durable]
        shared header_data: u64 = 0;
        #[durable]
        shared primary_bit: u64 = 0;
        fn persist_barrier() {}
        proc writer {
            store header_data = 1;
            persist_barrier();
            store primary_bit = 1;
            persist_barrier();
        }
        "#,
    );
    let out_good = run_check(&good, &[]);
    let txt_good = combined_of(&out_good);
    assert!(out_good.status.success(), "expected durable pass, got:\n{txt_good}");
    assert!(txt_good.contains("crash-safety proved"), "got:\n{txt_good}");
}

#[test]
fn e2e_csl_framing_pass_and_fail() {
    let bad = write_temp_dg(
        "csl_bad",
        r#"
        shared m: Mutex<u64> = 0;
        proc worker {
            lock g1 = m {
                lock g2 = m {
                    *g2 += 1;
                }
            }
        }
        "#,
    );
    let out_bad = run_check(&bad, &[]);
    let txt_bad = combined_of(&out_bad);
    assert!(!out_bad.status.success(), "expected CSL violation, got:\n{txt_bad}");
    assert!(
        txt_bad.contains("CSL error")
            || txt_bad.contains("separation violation")
            || txt_bad.contains("already locked"),
        "got:\n{txt_bad}"
    );

    let good = write_temp_dg(
        "csl_good",
        r#"
        shared m: Mutex<u64> = 0;
        proc worker {
            lock g = m {
                *g += 1;
            }
        }
        "#,
    );
    let out_good = run_check(&good, &[]);
    let txt_good = stdout_of(&out_good);
    assert!(out_good.status.success(), "expected CSL pass, got:\n{txt_good}");
    assert!(txt_good.contains("CSL ResourceHeap + BorrowStack verified"), "got:\n{txt_good}");
}

#[test]
fn e2e_smt_induction_pass_and_fail() {
    let good = write_temp_dg(
        "smt_good",
        r#"
        shared seq: u64 = 0;
        proc worker {
            fetch seq += 1;
        }
        invariant seq_nonneg: seq >= 0;
        "#,
    );
    let out_good = run_check(&good, &["--prove"]);
    let txt_good = stdout_of(&out_good);
    assert!(out_good.status.success(), "expected Z3 pass, got:\n{txt_good}");
    assert!(
        txt_good.contains("proved inductive for all N (z3)") || txt_good.contains("monotonic"),
        "got:\n{txt_good}"
    );

    let bad = write_temp_dg(
        "smt_bad",
        r#"
        shared seq: u64 = 0;
        proc worker {
            fetch seq += 1;
        }
        invariant seq_capped: seq <= 5;
        "#,
    );
    let out_bad = run_check(&bad, &["--prove"]);
    let txt_bad = stdout_of(&out_bad);
    // If z3 is installed, expect real CTI error.
    if txt_bad.contains("(z3)") {
        assert!(!out_bad.status.success(), "expected Z3 CTI failure, got:\n{txt_bad}");
        assert!(txt_bad.contains("failed induction (z3)"), "got:\n{txt_bad}");
    }
}

#[test]
fn e2e_tv_bv_equiv_pass_and_fail() {
    let good = write_temp_dg(
        "tv_good",
        r#"
        shared dummy: u64 = 0;
        guarantees tv_shift_ok: x * 8 == x << 3;
        proc worker {
            fetch dummy += 1;
        }
        invariant dummy_nonneg: dummy >= 0;
        "#,
    );
    let out_good = run_check(&good, &["--prove"]);
    let txt_good = combined_of(&out_good);
    if !Command::new("z3").arg("--version").output().is_ok_and(|out| out.status.success()) {
        assert!(!out_good.status.success() && txt_good.contains("Z3"), "{txt_good}");
        return;
    }
    assert!(out_good.status.success(), "expected Z3 QF_BV pass, got:\n{txt_good}");
    assert!(txt_good.contains("proved via Z3 QF_BV"), "got:\n{txt_good}");

    let bad = write_temp_dg(
        "tv_bad",
        r#"
        shared dummy: u64 = 0;
        guarantees tv_shift_bad: x * 8 == x << 2;
        proc worker {
            fetch dummy += 1;
        }
        invariant dummy_nonneg: dummy >= 0;
        "#,
    );
    let out_bad = run_check(&bad, &["--prove"]);
    let txt_bad = combined_of(&out_bad);
    assert!(!out_bad.status.success(), "expected Z3 QF_BV disprove, got:\n{txt_bad}");
    assert!(txt_bad.contains("DISPROVED via Z3 QF_BV"), "got:\n{txt_bad}");
}

#[test]
fn e2e_mpst_and_security_and_abstract_interp() {
    let bad_sec = write_temp_dg(
        "sec_bad",
        r#"
        shared secret_key: u64 = 0;
        proc worker {
            let s: u64 = load secret_key;
            if s > 0 {
                let _x: u64 = 1;
            }
        }
        "#,
    );
    let out_sec = run_check(&bad_sec, &[]);
    let txt_sec = stdout_of(&out_sec);
    assert!(!out_sec.status.success(), "expected non-interference error, got:\n{txt_sec}");
    assert!(txt_sec.contains("non-interference violated"), "got:\n{txt_sec}");

    let abs_prog = write_temp_dg(
        "abs_ok",
        r#"
        shared count: u64 = 0;
        proc worker {
            fetch count += 2;
        }
        "#,
    );
    let out_abs = run_check(&abs_prog, &[]);
    let txt_abs = stdout_of(&out_abs);
    assert!(out_abs.status.success(), "expected pass, got:\n{txt_abs}");
    assert!(txt_abs.contains("interval widening on `count`"), "got:\n{txt_abs}");
}

#[test]
fn refinement_verdict_comes_from_the_declared_map_and_actions() {
    // Both models have one process and one action. Only the second takes
    // a concrete step that cannot be simulated by that action.
    for (amount, passes) in [(1, true), (2, false)] {
        let file = write_temp_dg("simulation", &format!(
            "spec Counter {{
                var count: u64 = 0;
                action increment() {{ count += 1; }}
            }}
            shared actual: u64 = 0;
            refines Counter {{ count: actual, }}
            proc writer {{ store actual = {amount}; }}
            expect [] => {};",
            if passes { "pass" } else { "violates Counter" }
        ));
        let out = run_check(&file, &[]);
        let text = combined_of(&out);
        assert_eq!(out.status.success(), passes, "{text}");
        assert!(!text.contains("forward simulation to"), "{text}");
        if !passes {
            assert!(text.contains("neither a stutter nor an abstract Next step"), "{text}");
        }
    }
}
