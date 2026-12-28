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
    let dir = std::env::temp_dir().join(format!(
        "danger_formal_e2e_{}_{}_{}",
        std::process::id(),
        name,
        id
    ));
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

/// CI installs Z3, so its absence there is a failure.
fn live_z3() -> bool {
    let live = Command::new("z3")
        .arg("--version")
        .output()
        .is_ok_and(|out| out.status.success());
    assert!(
        live || std::env::var_os("CI").is_none(),
        "CI runs the solver cases: put z3 on PATH"
    );
    live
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
    assert!(
        !out_bad.status.success(),
        "expected failure on relaxed MP, got:\n{txt_bad}"
    );
    assert!(
        txt_bad.contains("exec-graph MP violation"),
        "got:\n{txt_bad}"
    );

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
    assert!(
        txt_good.contains("exec-graph proved MP publication"),
        "got:\n{txt_good}"
    );
    assert!(
        txt_good.contains("store data     @relaxed = @relaxed"),
        "got:\n{txt_good}"
    );
    assert!(
        txt_good.contains("store flag     @release = @release"),
        "got:\n{txt_good}"
    );
    assert!(
        txt_good.contains("load flag     @acquire = @acquire"),
        "got:\n{txt_good}"
    );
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
        invariant consistent: primary_bit == 0 || header_data == 1;
        proc writer {
            store header_data = 1;
            store primary_bit = 1;
        }
        "#,
    );
    let out_bad = run_check(&bad, &[]);
    let txt_bad = stdout_of(&out_bad);
    assert!(
        !out_bad.status.success(),
        "expected flip-before-flush failure, got:\n{txt_bad}"
    );
    assert!(
        txt_bad.contains("crash-safety violation"),
        "got:\n{txt_bad}"
    );

    let good = write_temp_dg(
        "dur_good",
        r#"
        #[durable]
        shared header_data: u64 = 0;
        #[durable]
        shared primary_bit: u64 = 0;
        invariant consistent: primary_bit == 0 || header_data == 1;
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
    assert!(
        out_good.status.success(),
        "expected durable pass, got:\n{txt_good}"
    );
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
    assert!(
        !out_bad.status.success(),
        "expected CSL violation, got:\n{txt_bad}"
    );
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
    assert!(
        out_good.status.success(),
        "expected CSL pass, got:\n{txt_good}"
    );
    assert!(
        txt_good.contains("exclusive lock permissions checked in 1 lexical lock region"),
        "got:\n{txt_good}"
    );
}

#[test]
fn e2e_smt_induction_pass_and_fail() {
    let available = live_z3();
    let good = write_temp_dg(
        "smt_good",
        r#"
        shared seq: u8 = 0;
        proc worker[i in 0..2] { fetch seq += 2; }
        invariant even: (seq & 1) == 0;
        expect [] => pass;
        "#,
    );
    let out = run_check(&good, &["--prove", "--json"]);
    let text = combined_of(&out);
    if available {
        assert!(
            out.status.success() && text.contains("proved inductive"),
            "{text}"
        );
    } else {
        assert_eq!(out.status.code(), Some(4), "{text}");
        assert!(text.contains("z3"), "{text}");
    }

    // The bounded execution passes in every case. A claim that more
    // processes break must still fail the request before the explorer starts.
    for (name, initial, body, predicate, expected) in [
        (
            "one_more",
            0,
            "fetch x += 1;",
            "x <= 1",
            "a run reaches a state that violates it",
        ),
        (
            "hidden",
            1,
            "fetch x += 1; cas x: 3 => 0;",
            "x >= 1",
            "a run reaches a state that violates it",
        ),
        (
            "suffix",
            0,
            "fetch x += 1;",
            "x >= 0 && x != 2",
            "a run reaches a state that violates it",
        ),
    ] {
        let source = format!(
            "param N: usize = 8; model {{ N = 1; }} shared x: u8 = {initial}; proc worker[i in 0..N] {{ {body} }} invariant bad: {predicate}; expect [] => pass;"
        );
        let path = write_temp_dg(name, &source);
        let out = run_check(&path, &["--prove", "--json"]);
        let text = combined_of(&out);
        assert_eq!(
            out.status.code(),
            Some(if available { 2 } else { 4 }),
            "{text}"
        );
        assert!(!text.contains("`bad`: proved"), "{text}");
        if available {
            assert!(
                text.contains(expected) && text.contains("--model other"),
                "{text}"
            );
        }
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
    let out_good = run_check(&good, &["--prove", "--verbose"]);
    let txt_good = combined_of(&out_good);
    if !live_z3() {
        assert!(
            !out_good.status.success() && txt_good.contains("Z3"),
            "{txt_good}"
        );
        return;
    }
    assert!(
        out_good.status.success(),
        "expected Z3 QF_BV pass, got:\n{txt_good}"
    );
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
    assert!(
        !out_bad.status.success(),
        "expected Z3 QF_BV disprove, got:\n{txt_bad}"
    );
    assert!(
        txt_bad.contains("DISPROVED via Z3 QF_BV"),
        "got:\n{txt_bad}"
    );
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
    let out_sec = run_check(&bad_sec, &["--strict"]);
    let txt_sec = stdout_of(&out_sec);
    assert!(
        !out_sec.status.success(),
        "expected non-interference error, got:\n{txt_sec}"
    );
    assert!(
        txt_sec.contains("non-interference violated"),
        "got:\n{txt_sec}"
    );

    let abs_prog = write_temp_dg(
        "abs_ok",
        r#"
        shared count: u64 = 0;
        proc worker {
            fetch count += 2;
        }
        "#,
    );
    let out_abs = run_check(&abs_prog, &["--verbose"]);
    let txt_abs = stdout_of(&out_abs);
    assert!(out_abs.status.success(), "expected pass, got:\n{txt_abs}");
    assert!(
        txt_abs.contains("interval widening on `count`"),
        "got:\n{txt_abs}"
    );
}

#[test]
fn refinement_verdict_comes_from_the_declared_map_and_actions() {
    // Both models have one process and one action. Only the second takes
    // a concrete step that cannot be simulated by that action.
    for (amount, passes) in [(1, true), (2, false)] {
        let file = write_temp_dg(
            "simulation",
            &format!(
                "spec Counter {{
                var count: u64 = 0;
                action increment() {{ count += 1; }}
            }}
            shared actual: u64 = 0;
            refines Counter {{ count: actual, }}
            proc writer {{ store actual = {amount}; }}
            expect [] => {};",
                if passes { "pass" } else { "violates Counter" }
            ),
        );
        let out = run_check(&file, &[]);
        let text = combined_of(&out);
        assert_eq!(out.status.success(), passes, "{text}");
        assert!(!text.contains("forward simulation to"), "{text}");
        if !passes {
            assert!(
                text.contains("neither a stutter nor an abstract Next step"),
                "{text}"
            );
        }
    }
}

#[test]
fn formal_errors_and_module_selection_agree_in_human_and_json_results() {
    let path = write_temp_dg(
        "selected",
        "shared x: u64 = 0;
        proc w { store x = 1; }
        invariant bounded: x <= 1;
        expect [] => pass;",
    );
    let root = path.parent().unwrap();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname='scope'\nversion='0.1.0'\nedition='2021'\n",
    )
    .unwrap();
    fs::write(root.join("src/main.rs"), "fn main() {}").unwrap();
    fs::copy(&path, root.join("src/good.dg")).unwrap();
    fs::write(
        root.join("src/bad.dg"),
        "shared x: u64 = 0;
        shared y: u64 = 0;
        proc a { store @relaxed x = 1; let u = load @relaxed y; }
        proc b { store @relaxed y = 1; let v = load @relaxed x; }
        expect [] => pass;",
    )
    .unwrap();
    let run = |args: &[&str]| {
        Command::new(danger_bin())
            .current_dir(root)
            .env("DANGER_TARGET_DIR", root.join("cache"))
            .args(["check", "--arch=aarch64", "--explorer=local"])
            .args(args)
            .output()
            .unwrap()
    };
    let good = run(&["--json", "--module=good"]);
    let text = stdout_of(&good);
    assert!(
        good.status.success() && text.contains(r#""outcome":"pass""#),
        "{good:?}"
    );
    assert!(
        text.contains(r#""formal":{"#) && !text.contains("SB violation"),
        "{text}"
    );
    for args in [vec!["--module=bad"], vec!["--module=bad", "--json"]] {
        let bad = run(&args);
        let text = stdout_of(&bad);
        assert_eq!(bad.status.code(), Some(3), "{bad:?}");
        assert!(
            text.contains("SB violation") && !text.contains("RESULT: PASS"),
            "{text}"
        );
        if args.len() == 2 {
            assert_eq!(text.lines().count(), 1, "{text}");
            assert!(
                text.contains(r#""outcome":"refused","verdict":null,"exit_code":3"#),
                "{text}"
            );
        }
    }
    let batch = run(&["--json"]);
    assert!(!batch.status.success());
    let text = stdout_of(&batch);
    assert!(
        text.contains(r#""passed":1,"failed":1"#) && text.contains("SB violation"),
        "{text}"
    );
    fs::remove_dir_all(root).unwrap();
}
