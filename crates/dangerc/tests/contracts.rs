//! End-to-end CLI tests for automated SMT-backed per-function contracts (`#[requires]`, `#[ensures]`, `#[decreases]`).
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::Output;

fn run(args: &[&str]) -> (i32, String, String) {
    let Output { status, stdout, stderr } = start::danger().args(args).output().expect("danger runs");
    (
        status.code().unwrap_or(-1),
        String::from_utf8_lossy(&stdout).into_owned(),
        String::from_utf8_lossy(&stderr).into_owned(),
    )
}

fn write_temp(name: &str, content: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("contracts");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    std::fs::write(&path, content).unwrap();
    path
}

#[test]
fn prove_rs_contracts_with_z3_and_cvc5() {
    let path = write_temp(
        "valid.rs",
        r#"
#[requires(lo <= hi)]
#[ensures(|ret| ret >= lo && ret <= hi)]
pub fn clamp(x: u64, lo: u64, hi: u64) -> u64 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn main() {
    assert_eq!(clamp(5, 1, 10), 5);
}
"#,
    );
    let p = path.to_str().unwrap();

    // 1. `danger prove FILE.rs --json` (and with `--solver /tmp/cvc5` when available)
    let mut args = vec!["prove", p, "--json"];
    if Path::new("/tmp/cvc5").exists() {
        args.extend(["--solver", "/tmp/cvc5"]);
    }
    let (code, out, err) = run(&args);
    assert_eq!(code, 0, "prove failed:\nstdout:\n{out}\nstderr:\n{err}");
    assert!(out.contains("\"status\":\"settled\""), "expected settled JSON:\n{out}");
    assert!(out.contains("contract::clamp"), "expected contract::clamp in JSON:\n{out}");

    // 2. `danger check FILE.rs --prove --brief`
    let (code, out, err) = run(&["check", p, "--prove", "--brief"]);
    assert_eq!(code, 0, "check --prove failed:\nstdout:\n{out}\nstderr:\n{err}");
    assert!(out.contains("\"outcome\":\"settled\""), "expected settled brief:\n{out}");

    // 3. `danger check FILE.rs` compiles cleanly with rustc (attributes stripped, zero runtime cost)
    let (code, out, err) = run(&["check", p]);
    assert_eq!(code, 0, "rustc check failed:\nstdout:\n{out}\nstderr:\n{err}");
}

#[test]
fn prove_and_check_broken_contract_report_counterexample_in_json_and_sarif() {
    let path = write_temp(
        "broken.rs",
        r#"
#[ensures(|ret| ret > x)]
pub fn overflow_inc(x: u8) -> u8 {
    x + 1
}
"#,
    );
    let p = path.to_str().unwrap();

    let (code, out, err) = run(&["prove", p, "--json"]);
    assert_eq!(code, 1, "expected exit 1 for broken contract:\nstdout:\n{out}\nstderr:\n{err}");
    assert!(out.contains("\"status\":\"broken\""), "expected broken status:\n{out}");
    assert!(out.contains("x = 255"), "expected concrete counterexample x = 255:\n{out}");

    let (code, sarif, err) = run(&["check", p, "--prove", "--sarif"]);
    assert_eq!(code, 1, "expected exit 1 for check --prove --sarif:\nstdout:\n{sarif}\nstderr:\n{err}");
    assert!(sarif.contains("\"version\":\"2.1.0\""), "expected SARIF 2.1.0:\n{sarif}");
    assert!(sarif.contains("danger/claim-broken"), "expected broken claim rule in SARIF:\n{sarif}");
    assert!(sarif.contains("x = 255"), "expected counterexample in SARIF:\n{sarif}");
}

#[test]
fn dg_model_calls_contracted_helper_and_proves_end_to_end() {
    let path = write_temp(
        "modular.dg",
        r#"
#[requires(n <= 10)]
#[decreases(n)]
#[ensures(|r| r <= n * 2)]
fn double_rec(n: u64) -> u64 {
    if n == 0 { 0 } else { 2 + double_rec(n - 1) }
}

shared val: u64 = 0;

proc worker {
    let x: u64 = load val;
    if x <= 10 {
        let y: u64 = double_rec(x);
        store val = y;
    }
}

invariant bounded: val <= 20;
"#,
    );
    let p = path.to_str().unwrap();

    // `danger check FILE.dg --prove --json` verifies both the contract and the model invariant.
    let (code, out, err) = run(&["check", p, "--prove", "--json"]);
    assert_eq!(code, 0, "dg check --prove failed:\nstdout:\n{out}\nstderr:\n{err}");
    assert!(out.contains("\"outcome\":\"settled\""), "expected settled outcome:\n{out}");
    assert!(out.contains("contract::double_rec"), "expected contract::double_rec:\n{out}");
}

#[test]
fn audit_catches_redundant_precondition_in_json_and_sarif() {
    let path = write_temp(
        "redundant.rs",
        r#"
#[requires(x < 100)]
#[requires(y < 50)]
#[ensures(|ret| ret == x + 1)]
pub fn bump(x: u64, y: u64) -> u64 {
    x + 1
}
"#,
    );
    let p = path.to_str().unwrap();

    let (code, out, err) = run(&["audit", p, "--json"]);
    assert_eq!(code, 2, "expected exit 2 (weak) for redundant precondition:\nstdout:\n{out}\nstderr:\n{err}");
    assert!(out.contains("\"status\":\"redundant\""), "expected redundant status:\n{out}");
    assert!(out.contains("y < 50"), "expected y < 50 flagged as redundant:\n{out}");

    let (code, sarif, err) = run(&["audit", p, "--sarif"]);
    assert_eq!(code, 2, "expected exit 2 for audit --sarif:\nstdout:\n{sarif}\nstderr:\n{err}");
    assert!(sarif.contains("danger/redundant-precondition"), "expected SARIF rule:\n{sarif}");
}

#[test]
fn a_file_without_contracts_is_never_called_proved() {
    let path = write_temp("none.rs", "pub fn inc(x: u8) -> u8 { x + 1 }\npub fn main() {}\n");
    let p = path.to_str().unwrap();
    for args in [&["prove", p][..], &["check", p, "--prove"], &["audit", p]] {
        let (code, out, err) = run(args);
        assert!(code == 4 && format!("{out}{err}").contains("no function with a contract"), "{args:?}: {code}\n{out}\n{err}");
    }
}

#[test]
fn an_audit_of_contracts_that_are_not_proved_says_so() {
    let path = write_temp("open.rs", "#[ensures(result > x)]\npub fn same(x: u8) -> u8 { x }\npub fn main() {}\n");
    let (code, out, err) = run(&["audit", path.to_str().unwrap()]);
    assert!(code == 4 && format!("{out}{err}").contains("is proved, so there is none to audit"), "{code}\n{out}\n{err}");
}

#[test]
fn mut_ref_arrays_and_loop_invariants_prove_with_z3_cvc5_and_build_cleanly() {
    let path = write_temp(
        "mut_and_loops.rs",
        r#"
#[requires(*x < 100)]
#[ensures(*x == old(*x) + 1)]
pub fn inc(x: &mut u64) {
    *x += 1;
}

#[requires(*x < 99)]
#[ensures(*x == old(*x) + 2)]
pub fn inc_twice(x: &mut u64) {
    inc(x);
    inc(x);
}

#[requires(i < 4)]
#[ensures(a[i] == v)]
pub fn set_elem(a: &mut [u64; 4], i: usize, v: u64) {
    a[i] = v;
}

#[requires(n <= 1000000)]
#[ensures(|ret| ret == n)]
pub fn count_to(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    #[decreases(n - i)]
    while i < n {
        i += 1;
    }
    i
}

pub fn main() {
    let mut x = 5;
    inc_twice(&mut x);
    assert_eq!(x, 7);
    let mut a = [0u64; 4];
    set_elem(&mut a, 2, 42);
    assert_eq!(a[2], 42);
    assert_eq!(count_to(10), 10);
}
"#,
    );
    let p = path.to_str().unwrap();

    // 1. `danger prove FILE.rs --json` (+ `--solver /tmp/cvc5` when available)
    let mut args = vec!["prove", p, "--json"];
    if Path::new("/tmp/cvc5").exists() {
        args.extend(["--solver", "/tmp/cvc5"]);
    }
    let (code, out, err) = run(&args);
    assert_eq!(code, 0, "prove failed:\nstdout:\n{out}\nstderr:\n{err}");
    assert!(out.contains("\"status\":\"settled\""), "expected settled JSON:\n{out}");
    assert!(out.contains("contract::inc"), "expected contract::inc:\n{out}");
    assert!(out.contains("contract::inc_twice"), "expected contract::inc_twice:\n{out}");
    assert!(out.contains("contract::set_elem"), "expected contract::set_elem:\n{out}");
    assert!(out.contains("contract::count_to"), "expected contract::count_to:\n{out}");

    // 2. `danger check FILE.rs --prove --brief`
    let (code, out, err) = run(&["check", p, "--prove", "--brief"]);
    assert_eq!(code, 0, "check --prove failed:\nstdout:\n{out}\nstderr:\n{err}");
    assert!(out.contains("\"outcome\":\"settled\""), "expected settled brief:\n{out}");

    // 3. `danger check FILE.rs` compiles cleanly with rustc (all contract & loop attrs stripped)
    let (code, out, err) = run(&["check", p]);
    assert_eq!(code, 0, "rustc check failed:\nstdout:\n{out}\nstderr:\n{err}");
}

#[test]
fn broken_mut_ref_and_loop_invariant_report_counterexamples() {
    let path = write_temp(
        "broken_mut_loop.rs",
        r#"
#[requires(*x < 100)]
#[ensures(*x == old(*x) + 1)]
pub fn bad_inc(x: &mut u64) {
    *x += 2;
}

#[requires(n <= 100)]
#[ensures(|ret| ret == n)]
pub fn bad_loop(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i == 0)]
    while i < n {
        i += 1;
    }
    i
}
"#,
    );
    let p = path.to_str().unwrap();

    let (code, out, err) = run(&["prove", p, "--json"]);
    assert_eq!(code, 1, "expected exit 1 for broken mut/loop contracts:\nstdout:\n{out}\nstderr:\n{err}");
    assert!(out.contains("\"status\":\"broken\""), "expected broken status:\n{out}");
    assert!(out.contains("after: *x ="), "expected concrete post *x counterexample:\n{out}");
    assert!(out.contains("not preserved"), "expected loop invariant preservation failure:\n{out}");
}

#[test]
fn inferred_loop_proof_rechecks_and_rejects_tampering() {
    let path = write_temp(
        "inferred.rs",
        r#"
#[ensures(|result| result == n)]
fn count(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut j: u64 = 0;
    while i != n { i += 1; j += 1; }
    j
}

#[requires(n <= u64::MAX / 2)]
#[ensures(|result| result == 2 * n)]
fn double(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut j: u64 = 0;
    while i < n { i = i + 1; j = 2 + j; }
    j
}
"#,
    );
    let p = path.to_str().unwrap();
    let proof = path.with_added_extension("proof");
    let _ = std::fs::remove_file(&proof);
    let check = ["prove", p, "--check", "--json"];
    assert_eq!(run(&check).0, 2);
    assert!(!proof.exists());
    let (code, out, err) = run(&["prove", p, "--json"]);
    assert_eq!(code, 0, "{out}\n{err}");
    let saved = std::fs::read_to_string(&proof).unwrap();
    assert!(saved.contains("fact i <= n;") && saved.contains("fact j == i;"), "{saved}");
    assert!(saved.contains("fact i <= 9223372036854775807 && j == i * 2;"), "{saved}");
    assert_eq!(run(&check).0, 0);
    if Path::new("/tmp/cvc5").exists() {
        let (code, out, err) = run(&["prove", p, "--check", "--solver", "/tmp/cvc5", "--json"]);
        assert_eq!(code, 0, "{out}\n{err}");
    }
    let tampered = saved.replace("j == i * 2", "j == i * 3");
    std::fs::write(&proof, &tampered).unwrap();
    let (code, out, err) = run(&check);
    assert_eq!(code, 2, "{out}\n{err}");
    assert!(out.contains("stale"), "{out}");
    assert_eq!(std::fs::read_to_string(&proof).unwrap(), tampered);
    let (code, out, err) = run(&["check", p, "--prove", "--json"]);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(out.contains("inferred i <= n"), "{out}");
}

#[test]
fn cargo_contracts_link_external_modules_and_workspace_members() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("contracts-workspace");
    let write = |name: &str, text: &str| {
        let file = root.join(name);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("Cargo.toml", "[workspace]\nmembers=['base','app']\nresolver='2'\n");
    write("base/Cargo.toml", "[package]\nname='base'\nversion='0.1.0'\nedition='2021'\n");
    write("app/Cargo.toml", "[package]\nname='app'\nversion='0.1.0'\nedition='2021'\n[dependencies]\nbase={path='../base'}\n");
    write("base/src/lib.rs", "pub mod math;");
    write("base/src/math.rs", "#[requires(x < 255)] #[ensures(|r| r == x + 1)] pub fn inc(x: u8) -> u8 { x + 1 } #[ensures(|r| r == a[0])] pub fn first(a: &[u8; 4]) -> u8 { a[0] }");
    let caller = "#[requires(x < 255)] #[ensures(|r| r == x + 1)] pub fn inc(x: u8) -> u8 { base::math::inc(x) }";
    write("app/src/lib.rs", caller);
    let path = root.to_str().unwrap();
    let check = || run(&["check", path, "--prove", "--json"]);
    let (code, out, err) = check();
    assert_eq!(code, 0, "{out} {err}");
    assert!(out.contains("math.rs") && out.replace("\\\\", "/").contains("app/src/lib.rs"), "{out}");
    let (code, out, err) = run(&["audit", path, "--json"]);
    assert!(matches!(code, 0 | 1) && out.contains("contract"), "{code} {out} {err}");
    let build = || run(&["build", path, "--release", "--contracts"]);
    let (code,out,err)=build();
    assert_eq!(code,0,"{out} {err}");
    assert!(err.contains("Elided 1 verified projection"), "{err}");
    assert_eq!(std::fs::read_to_string(root.join("app/src/lib.rs")).unwrap(), caller);
    write("app/src/lib.rs", &caller.replace("x < 255", "x <= 255"));
    let (code, out, err) = check();
    assert_eq!(code, 1, "{out} {err}");
    assert_ne!(build().0, 0);
    write("app/src/lib.rs", &caller.replace("base::math", "unknown::math"));
    assert_eq!(check().0, 4);
}

#[test]
fn cargo_contracts_support_imports_reexports_and_renamed_deps() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("contracts-imports");
    let _ = std::fs::remove_dir_all(&root);
    let write = |name: &str, text: &str| {
        let file = root.join(name);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("Cargo.toml", "[workspace]\nmembers=['base','mid','app']\nresolver='2'\n");
    write("base/Cargo.toml", "[package]\nname='base'\nversion='0.1.0'\nedition='2021'\n");
    write("mid/Cargo.toml", "[package]\nname='mid'\nversion='0.1.0'\nedition='2021'\n[dependencies]\nb={package='base',path='../base'}\n");
    write("app/Cargo.toml", "[package]\nname='app'\nversion='0.1.0'\nedition='2021'\n[dependencies]\nlayer={package='mid',path='../mid'}\n");
    write("base/src/lib.rs", "pub mod math;\npub mod ops;\npub use self::math::inc;\n");
    write("base/src/math.rs", "#[requires(x < 255)] #[ensures(|r| r == x + 1)] pub fn inc(x: u8) -> u8 { x + 1 }");
    write("base/src/ops.rs", "#[requires(x < 254)] #[ensures(|r| r == x + 2)] pub fn inc2(x: u8) -> u8 { crate::math::inc(crate::math::inc(x)) }");
    write("mid/src/lib.rs", "pub use b::{inc as step, ops::{self, inc2 as step2}};\n#[requires(x < 255)] #[ensures(|r| r == x + 1)] pub fn via_mid(x: u8) -> u8 { step(x) }\n");
    write("app/src/lib.rs", "use layer::{step, step2, ops, via_mid};\n#[requires(x < 254)] #[ensures(|r| r == x + 2)] pub fn run_all(x: u8) -> u8 { step2(x) }\n#[requires(x < 255)] #[ensures(|r| r == x + 1)] pub fn run_one(x: u8) -> u8 { step(x) }\n#[requires(x < 254)] #[ensures(|r| r == x + 2)] pub fn run_mod(x: u8) -> u8 { ops::inc2(x) }\n#[requires(x < 255)] #[ensures(|r| r == x + 1)] pub fn run_mid(x: u8) -> u8 { via_mid(x) }\n");
    let path = root.to_str().unwrap();
    let (code, out, err) = run(&["check", path, "--prove", "--json"]);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(out.contains("\"outcome\":\"settled\""), "{out}");
    let (code, out, err) = run(&["build", path, "--release", "--contracts"]);
    assert_eq!(code, 0, "{out}\n{err}");
    write("base/src/math.rs", "#[requires(x < 100)] #[ensures(|r| r == x + 1)] pub fn inc(x: u8) -> u8 { x + 1 }");
    let (code, out, err) = run(&["check", path, "--prove", "--json"]);
    assert_eq!(code, 1, "{out}\n{err}");
    let (code, out, err) = run(&["build", path, "--release", "--contracts"]);
    assert_ne!(code, 0, "{out}\n{err}");
    write("base/src/math.rs", "#[requires(x < 255)] #[ensures(|r| r == x + 1)] pub fn inc(x: u8) -> u8 { x + 1 }");
    write("app/src/lib.rs", "use layer::*;\n#[ensures(|r| r == x)] pub fn id(x: u8) -> u8 { x }\n");
    let (code, out, err) = run(&["check", path, "--prove"]);
    assert_eq!(code, 4, "{out}\n{err}");
    assert!(format!("{out}{err}").contains("glob"), "{out}\n{err}");
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn certified_dependency_release_replays_the_locked_source_without_smt() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("certified-{}", std::process::id()));
    for member in ["gate", "client"] {
        std::fs::create_dir_all(root.join(member).join("src")).unwrap();
    }
    let write = |file: &str, text: &str| std::fs::write(root.join(file),text).unwrap();
    write("Cargo.toml", "[workspace]\nmembers=['gate','client']\nresolver='2'\n");
    write("gate/Cargo.toml","[package]\nname='gate'\nversion='0.1.0'\nedition='2021'\n");
    write("client/Cargo.toml","[package]\nname='client'\nversion='0.1.0'\nedition='2021'\n[dependencies]\ngate={path='../gate'}\n");
    write("client/src/lib.rs","pub fn use_gate(a: bool) -> bool { gate::both(a, true) }");
    let source = "#[ensures(|r| r == (b && a))] pub fn both(a: bool,b: bool)->bool { a && b }";
    let second = "#[ensures(|r| r == (a && b))] pub fn reverse(a: bool,b: bool)->bool { b && a }";
    let source = format!("{source}\n{second}");
    write("gate/src/lib.rs",&source);
    // Alethe output of cvc5 1.5.0 for the negated postcondition.
    let proof = r#"
(
(assume a0 (not (= (and v0 v1) (and v1 v0))))
(step t0 (cl (and v1 v0) (not v1) (not v0)) :rule and_neg)
(step t1 (cl (and v1 v0) (not v0) (not v1)) :rule reordering :premises (t0))
(step t2 (cl (and v0 v1) (not v0) (not v1)) :rule and_neg)
(step t3 (cl (not (and v0 v1)) (not (and v1 v0))) :rule not_equiv2 :premises (a0))
(step t4 (cl (not (and v1 v0)) v0) :rule and_pos :args (1))
(step t5 (cl v0 (not (and v1 v0))) :rule reordering :premises (t4))
(step t6 (cl (not (and v1 v0)) v1) :rule and_pos :args (0))
(step t7 (cl v1 (not (and v1 v0))) :rule reordering :premises (t6))
(step t8 (cl (not (and v1 v0))) :rule resolution :premises (t2 t3 t5 t7))
(step t9 (cl (not (and v0 v1)) v0) :rule and_pos :args (0))
(step t10 (cl v0 (not (and v0 v1))) :rule reordering :premises (t9))
(step t11 (cl (and v0 v1) (and v1 v0)) :rule not_equiv1 :premises (a0))
(step t12 (cl (and v0 v1)) :rule resolution :premises (t11 t8))
(step t13 (cl v0) :rule resolution :premises (t10 t12))
(step t14 (cl (not (and v0 v1)) v1) :rule and_pos :args (1))
(step t15 (cl v1 (not (and v0 v1))) :rule reordering :premises (t14))
(step t16 (cl v1) :rule resolution :premises (t15 t12))
(step t17 (cl) :rule resolution :premises (t1 t8 t13 t16))
)
"#;
    // Rename the two variables throughout the second refutation.
    let reverse = proof.replace(" v0", " temp").replace(" v1", " v0").replace(" temp", " v1");
    let bundle = format!("{proof}\n{reverse}");
    write("gate/src/lib.rs.alethe",&bundle);
    let invoke = |args:&[&str]| start::danger().current_dir(&root).args(args).output().unwrap();
    let build = || invoke(&["build","--release","--contracts","--certified"]);
    assert!(!build().status.success());
    for args in [
        &["certificate","gate/src/lib.rs","--receipt","receipt.json"][..],
        &["verify-receipt","receipt.json"],
        &["lock","."],
    ] {
        let output=invoke(args);
        assert!(output.status.success(),"{output:?}");
    }
    let lock = std::fs::read_to_string(root.join("danger.lock.json")).unwrap();
    assert!(lock.contains(r#""claims_count":2"#), "{lock}");
    let output=build();
    assert!(output.status.success(),"{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("Proved 2 function contracts"));
    let sidecar = root.join("gate/src/lib.rs.alethe");
    let check = || invoke(&["lock", ".", "--check"]);
    std::fs::remove_file(&sidecar).unwrap();
    assert!(!check().status.success());
    assert!(!build().status.success());
    write("gate/src/lib.rs.alethe", &bundle);
    assert!(invoke(&["lock", ".", "--embed"]).status.success());
    let portable = std::fs::read_to_string(root.join("danger.lock.json")).unwrap();
    assert!(portable.contains(r#""alethe":"#));
    std::fs::remove_file(&sidecar).unwrap();
    assert!(check().status.success());
    let output = build();
    assert!(output.status.success(), "{output:?}");
    assert!(!sidecar.exists());
    assert!(!invoke(&["lock", ".", "--embed", "--check"]).status.success());
    assert!(!invoke(&["lock", ".", "--embed"]).status.success());
    assert_eq!(std::fs::read_to_string(root.join("danger.lock.json")).unwrap(), portable);
    write("danger.lock.json", &portable.replace(":rule and_pos", ":rule hole"));
    assert!(!check().status.success());
    assert!(!build().status.success());
    write("danger.lock.json", &portable);
    write("gate/src/lib.rs", &source.replace("{ b && a }", "{ b || a }"));
    assert!(!check().status.success());
    assert!(!build().status.success());
    write("gate/src/lib.rs", &source);
    for bad in [
        proof.to_owned(),
        format!("{bundle}{proof}"),
        format!("{reverse}{proof}"),
        format!("{proof}{proof}"),
        format!("{proof}{}", reverse.replace(":rule and_pos",":rule hole")),
    ] {
        write("gate/src/lib.rs.alethe",&bad);
        assert!(!invoke(&["certificate","gate/src/lib.rs"]).status.success());
        assert!(!invoke(&["lock","."]).status.success());
        assert!(!build().status.success());
    }
    write("gate/src/lib.rs.alethe",&bundle);
    write("gate/src/lib.rs",&source.replace("{ a && b }","{ a || b }"));
    assert!(!build().status.success());
    assert!(!invoke(&["lock","."]).status.success());
    assert!(!invoke(&["verify-receipt","receipt.json"]).status.success());
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn certified_dependency_release_replays_bitvector_and_array_obligations_without_smt() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("certified-rup-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    for member in ["gate", "arrays", "client"] {
        std::fs::create_dir_all(root.join(member).join("src")).unwrap();
    }
    let write = |file: &str, text: &str| std::fs::write(root.join(file), text).unwrap();
    write("Cargo.toml", "[workspace]\nmembers=['gate','arrays','client']\nresolver='2'\n");
    write("gate/Cargo.toml", "[package]\nname='gate'\nversion='0.1.0'\nedition='2021'\n");
    write("arrays/Cargo.toml", "[package]\nname='arrays'\nversion='0.1.0'\nedition='2021'\n");
    write(
        "client/Cargo.toml",
        "[package]\nname='client'\nversion='0.1.0'\nedition='2021'\n[dependencies]\ngate={path='../gate'}\narrays={path='../arrays'}\n",
    );
    let gate_src = r#"#[requires(a < 1000)]
#[requires(b < 1000)]
#[ensures(|r| r == a + b && r == b + a)]
pub fn add_bounded(a: u32, b: u32) -> u32 { a + b }

#[ensures(|r| (a < 1000 && b < 1000 && r == a + b) || ((a >= 1000 || b >= 1000) && r == 0))]
pub fn api_sum(a: u32, b: u32) -> u32 {
    if a < 1000 && b < 1000 { add_bounded(a, b) } else { 0 }
}

#[ensures(|r| r == a)]
pub fn xor_roundtrip(a: u32, b: u32) -> u32 { (a ^ b) ^ b }

#[requires(x >= -100 && x <= 100)]
#[ensures(|r| r == x / 2)]
pub fn half_signed(x: i8) -> i8 { x / 2 }

#[ensures(|r| (x >= -100 && x <= 100 && r == x / 2) || ((x < -100 || x > 100) && r == 0))]
pub fn api_half(x: i8) -> i8 {
    if x >= -100 && x <= 100 { half_signed(x) } else { 0 }
}

#[requires(x < 100)]
#[ensures(|r| r == x + x)]
pub fn double_small(x: u8) -> u8 { x + x }

#[requires(x < 50)]
#[ensures(|r| r == x + x + x + x)]
pub fn quad_small(x: u8) -> u8 { double_small(double_small(x)) }

#[ensures(|r| (x < 50 && r == x + x + x + x) || (x >= 50 && r == 0))]
pub fn api_quad(x: u8) -> u8 {
    if x < 50 { quad_small(x) } else { 0 }
}

pub struct Gauge { pub value: u8 }
impl Gauge {
    #[requires(self.value < 200)]
    #[ensures(|r| r == self.value + 1)]
    pub fn next(&self) -> u8 { self.value + 1 }
}

#[ensures(|r| (v < 200 && r == v + 1) || (v >= 200 && r == v))]
pub fn api_gauge_next(v: u8) -> u8 {
    if v < 200 {
        let g = Gauge { value: v };
        g.next()
    } else {
        v
    }
}
"#;
    let arrays_src = r#"#[requires(i < 4)]
#[ensures(|r| r == val)]
pub fn put_fixed(mut buf: [u8; 4], i: usize, val: u8) -> u8 {
    buf[i] = val;
    buf[i]
}

#[ensures(|r| (i < 4 && r == val) || (i >= 4 && r == 0))]
pub fn api_put_fixed(buf: [u8; 4], i: usize, val: u8) -> u8 {
    if i < 4 { put_fixed(buf, i, val) } else { 0 }
}

#[requires(i < 32)]
#[ensures(|r| r == val)]
pub fn put_large(mut buf: [u8; 32], i: usize, val: u8) -> u8 {
    buf[i] = val;
    buf[i]
}

#[ensures(|r| (i < 32 && r == val) || (i >= 32 && r == 0))]
pub fn api_put_large(buf: [u8; 32], i: usize, val: u8) -> u8 {
    if i < 32 { put_large(buf, i, val) } else { 0 }
}

#[requires(xs.len() > 2)]
#[ensures(|r| r == xs[2])]
pub fn read_slice(xs: &[u8]) -> u8 { xs[2] }

#[ensures(|r| (xs.len() > 2 && r == xs[2]) || (xs.len() <= 2 && r == 0))]
pub fn api_read_slice(xs: &[u8]) -> u8 {
    if xs.len() > 2 { read_slice(xs) } else { 0 }
}
"#;
    let client_src = r#"fn main() {
    let sum = gate::api_sum(10, 20);
    let x = gate::xor_roundtrip(7, 19);
    let h = gate::api_half(-9);
    let q = gate::api_quad(5);
    let g = gate::api_gauge_next(41);
    let a = arrays::api_put_fixed([0; 4], 2, 9);
    let b = arrays::api_put_large([0; 32], 17, 12);
    let c = arrays::api_read_slice(&[1, 2, 3, 4]);
    println!("{sum} {x} {h} {q} {g} {a} {b} {c}");
}
"#;
    write("gate/src/lib.rs", gate_src);
    write("arrays/src/lib.rs", arrays_src);
    write("client/src/main.rs", client_src);

    let invoke_no_z3 = |args: &[&str]| {
        start::danger()
            .current_dir(&root)
            .args(args)
            .output()
            .unwrap()
    };
    let invoke_with_z3 = |args: &[&str]| {
        start::danger()
            .current_dir(&root)
            .args(args)
            .output()
            .unwrap()
    };

    // Export gate via `danger prove --certificate` (and verify `--check --certificate`).
    let out = invoke_with_z3(&["prove", "gate/src/lib.rs", "--certificate"]);
    assert!(out.status.success(), "prove --certificate failed:\nstdout: {}\nstderr: {}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let out = invoke_with_z3(&["prove", "gate/src/lib.rs", "--check", "--certificate"]);
    assert!(out.status.success(), "prove --check --certificate failed:\nstdout: {}\nstderr: {}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));

    // Export arrays directly with `--export own` and zero external solver.
    let out = invoke_no_z3(&["certificate", "arrays/src/lib.rs", "--export", "own", "--receipt", "arrays.receipt.json"]);
    assert!(out.status.success(), "certificate --export own failed:\nstdout: {}\nstderr: {}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let out = invoke_no_z3(&["verify-receipt", "arrays.receipt.json"]);
    assert!(out.status.success(), "verify-receipt failed:\nstdout: {}\nstderr: {}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));

    let gate_cert = std::fs::read_to_string(root.join("gate/src/lib.rs.alethe")).unwrap();
    let arrays_cert = std::fs::read_to_string(root.join("arrays/src/lib.rs.alethe")).unwrap();

    // Embed certificates into danger.lock.json, delete sidecars, verify and build with zero SMT solver!
    let out = invoke_no_z3(&["lock", ".", "--embed"]);
    assert!(out.status.success(), "lock --embed failed:\nstdout: {}\nstderr: {}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let portable = std::fs::read_to_string(root.join("danger.lock.json")).unwrap();
    assert!(portable.contains("danger RUP certificate checker"), "{portable}");
    assert!(portable.contains(r#""alethe":"#), "{portable}");

    std::fs::remove_file(root.join("gate/src/lib.rs.alethe")).unwrap();
    std::fs::remove_file(root.join("arrays/src/lib.rs.alethe")).unwrap();

    let out = invoke_no_z3(&["lock", ".", "--check"]);
    assert!(out.status.success(), "lock --check failed:\nstdout: {}\nstderr: {}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let build = invoke_no_z3(&["build", "--release", "--contracts", "--certified"]);
    assert!(build.status.success(), "certified build failed:\nstdout: {}\nstderr: {}", String::from_utf8_lossy(&build.stdout), String::from_utf8_lossy(&build.stderr));
    let stderr = String::from_utf8_lossy(&build.stderr);
    assert!(stderr.contains("Proved 16 function contracts"), "{stderr}");
    let built_dir = stderr.rsplit_once("Built in ").unwrap().1.trim();
    let exe = Path::new(built_dir).join(format!("client{}", std::env::consts::EXE_SUFFIX));
    let run_out = std::process::Command::new(&exe).output().unwrap();
    assert!(run_out.status.success());
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "30 7 -4 20 42 9 12 3");

    // Negative 1: mutate gate source (wrong postcondition / overflow).
    write("gate/src/lib.rs", &gate_src.replace("x + x", "x + x + 1"));
    assert!(!invoke_no_z3(&["lock", ".", "--check"]).status.success());
    assert!(!invoke_no_z3(&["build", "--release", "--contracts", "--certified"]).status.success());
    write("gate/src/lib.rs", gate_src);

    // Negative 2: mutate arrays source (wrong index/bounds).
    write("arrays/src/lib.rs", &arrays_src.replace("buf[i] = val;\n    buf[i]", "buf[i] = val;\n    buf[0]"));
    assert!(!invoke_no_z3(&["verify-receipt", "arrays.receipt.json"]).status.success());
    assert!(!invoke_no_z3(&["lock", ".", "--check"]).status.success());
    assert!(!invoke_no_z3(&["build", "--release", "--contracts", "--certified"]).status.success());
    write("arrays/src/lib.rs", arrays_src);

    // Negative 3: delete a RUP proof clause from an obligation that actually learned clauses.
    let gate_lines: Vec<&str> = gate_cert.lines().collect();
    assert!(gate_lines.len() >= 2);
    let idx_with_proof = gate_lines
        .iter()
        .position(|l| !l.ends_with(":proof (())") && !l.ends_with(":proof ())"))
        .expect("expected at least one obligation with a non-empty RUP proof");
    let line = gate_lines[idx_with_proof];
    let prefix_end = line.find(":proof ((").expect("expected clause list") + ":proof (".len();
    let first_clause_end = line[prefix_end..].find(')').unwrap() + prefix_end + 1;
    let mut dropped_step_lines = gate_lines.clone();
    let modified = format!("{}{}", &line[..prefix_end], line[first_clause_end..].trim_start());
    dropped_step_lines[idx_with_proof] = &modified;
    write("gate/src/lib.rs.alethe", &format!("{}\n", dropped_step_lines.join("\n")));
    assert!(!invoke_no_z3(&["certificate", "gate/src/lib.rs"]).status.success());

    // Negative 4: insert an unsupported rule/field.
    write("gate/src/lib.rs.alethe", &gate_cert.replace(":proof (", ":rule hole :proof ("));
    assert!(!invoke_no_z3(&["certificate", "gate/src/lib.rs"]).status.success());

    // Negative 5: drop an obligation.
    write("gate/src/lib.rs.alethe", &format!("{}\n", gate_lines[..gate_lines.len() - 1].join("\n")));
    assert!(!invoke_no_z3(&["certificate", "gate/src/lib.rs"]).status.success());

    // Negative 6: swap two obligations.
    let mut swapped = gate_lines.clone();
    swapped.swap(0, 1);
    write("gate/src/lib.rs.alethe", &format!("{}\n", swapped.join("\n")));
    assert!(!invoke_no_z3(&["certificate", "gate/src/lib.rs"]).status.success());

    // Negative 7: embedded lock tampered with unsupported rule fails lock --check and certified build.
    std::fs::remove_file(root.join("gate/src/lib.rs.alethe")).unwrap();
    write("danger.lock.json", &portable.replace(":proof (", ":rule hole :proof ("));
    assert!(!invoke_no_z3(&["lock", ".", "--check"]).status.success());
    assert!(!invoke_no_z3(&["build", "--release", "--contracts", "--certified"]).status.success());
    let _ = arrays_cert;

    // Negative 8: exporting a broken BV contract fails and writes no sidecar.
    let broken = root.join("broken.rs");
    std::fs::write(&broken, "#[ensures(|r| r == x + 1)] pub fn bad(x: u8) -> u8 { x + 2 }\n").unwrap();
    let bad_out = invoke_no_z3(&["certificate", "broken.rs", "--export", "own"]);
    assert!(!bad_out.status.success());
    assert!(!root.join("broken.rs.alethe").exists());

    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn release_cache_keeps_identical_inputs_and_isolates_changed_binaries() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("contract-binary");
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::write(root.join("Cargo.toml"),"[package]\nname='checked-example'\nversion='0.1.0'\nedition='2021'\n[workspace]\n").unwrap();
    let build = |value| {
        std::fs::write(root.join("src/main.rs"),format!(r#"
            #[ensures(|r| r == {value})] fn value() -> u8 {{ {value} }}
            fn main() {{ println!("{{}}", value()); }}"#)).unwrap();
        let (code, out, err) = run(&["build", root.to_str().unwrap(), "--release", "--contracts"]);
        assert_eq!(code,0,"{out} {err}");
        let dir = err.rsplit_once("Built in ").unwrap().1.trim();
        let exe = Path::new(dir).join(format!("checked-example{}", std::env::consts::EXE_SUFFIX));
        let output = std::process::Command::new(&exe).output().unwrap();
        assert!(output.status.success());
        assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), format!("{value}"));
        (exe.clone(),std::fs::metadata(exe).unwrap().modified().unwrap())
    };
    let original = build(1);
    assert_eq!(original,build(1));
    assert_ne!(original.0,build(2).0);
    assert_eq!(original,build(1));
}

#[test]
fn proved_output_uses_the_checked_source_and_cannot_truncate_it() {
    let text = "#[ensures(|r| r == x)] pub fn identity(x: u8) -> u8 { x }";
    let input = write_temp("emit-source.rs", text);
    let out = input.with_file_name(format!("proved-{}.rs",std::process::id()));
    let emit = |path:&Path| run(&["check",input.to_str().unwrap(),"--prove","--output",path.to_str().unwrap()]);
    let (code, stdout, err) = emit(&out);
    assert_eq!(code,0,"{stdout} {err}");
    let built=std::fs::read_to_string(&out).unwrap();
    assert!(built.contains("pub fn identity") && !built.contains("ensures"));
    assert_ne!(emit(&input).0,0);
    let facts = out.with_added_extension("pfacts");
    assert!(std::fs::read_to_string(&facts).unwrap().starts_with("format 1\n"));
    std::fs::remove_file(&out).unwrap();
    std::fs::remove_file(&facts).unwrap();
    std::fs::hard_link(&input, &facts).unwrap();
    assert_ne!(emit(&out).0, 0);
    assert!(!out.exists());
    assert_eq!(std::fs::read_to_string(&input).unwrap(), text);
    std::fs::remove_file(facts).unwrap();
}

#[test]
fn affine_offsets_replay_but_never_authorize_a_changed_counter() {
    let path = write_temp(
        "odd.rs",
        r#"
#[requires(n <= u64::MAX / 2)]
#[ensures(|result| result == 2 * n + 1)]
fn odd(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut j: u64 = 1;
    while i < n { i += 1; j += 2; }
    j
}
"#,
    );
    let p = path.to_str().unwrap();
    let proof = path.with_added_extension("proof");
    let (code, out, err) = run(&["prove", p, "--json"]);
    assert_eq!(code, 0, "{out}\n{err}");
    let saved = std::fs::read_to_string(&proof).unwrap();
    assert!(saved.contains("fact i <= 9223372036854775807 && j == i * 2 + 1;"), "{saved}");
    let mut check = vec!["prove", p, "--check", "--json"];
    if Path::new("/tmp/cvc5").exists() {
        check.extend(["--solver", "/tmp/cvc5"]);
    }
    let (code, out, err) = run(&check);
    assert_eq!(code, 0, "{out}\n{err}");
    std::fs::write(&proof, saved.replace("+ 1;", "+ 3;")).unwrap();
    assert_eq!(run(&check).0, 2);
    std::fs::write(&proof, &saved).unwrap();
    let source = std::fs::read_to_string(&path).unwrap();
    std::fs::write(&path, source.replace("j: u64 = 1", "j: u64 = 0")).unwrap();
    assert_ne!(run(&check).0, 0, "a valid old proof cannot certify a changed loop");
    assert_eq!(std::fs::read_to_string(&proof).unwrap(), saved);
}

#[test]
fn cargo_contracts_selected_features_preserve_identities_and_gate_code() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("contracts-features");
    let _ = std::fs::remove_dir_all(&root);
    let write = |name: &str, text: &str| {
        let file = root.join(name);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("Cargo.toml", "[workspace]\nmembers=['base','extra','app']\nresolver='2'\n");
    write(
        "base/Cargo.toml",
        "[package]\nname='base'\nversion='0.1.0'\nedition='2021'\n[features]\ndefault=[]\nwide=[]\n",
    );
    write(
        "base/src/lib.rs",
        "#[cfg(feature = \"wide\")]\n#[requires(x < 254)]\n#[ensures(|r| r == x + 2)]\npub fn step(x: u8) -> u8 { x + 2 }\n\
         #[cfg(not(feature = \"wide\"))]\n#[requires(x < 255)]\n#[ensures(|r| r == x + 1)]\npub fn step(x: u8) -> u8 { x + 1 }\n",
    );
    write(
        "extra/Cargo.toml",
        "[package]\nname='extra'\nversion='0.1.0'\nedition='2021'\n",
    );
    write(
        "extra/src/lib.rs",
        "#[requires(x < 100)]\n#[ensures(|r| r == x * 2)]\npub fn double(x: u8) -> u8 { x * 2 }\n",
    );
    write(
        "app/Cargo.toml",
        "[package]\nname='app'\nversion='0.1.0'\nedition='2021'\n\
         [features]\ndefault=[]\nwith_extra=['dep:extra','base/wide']\n\
         [dependencies]\nbase={path='../base'}\nextra={path='../extra',optional=true}\n",
    );
    write(
        "app/src/lib.rs",
        "#[cfg(feature = \"with_extra\")]\nuse extra::double;\n\
         #[cfg(not(feature = \"with_extra\"))]\n#[requires(x < 255)]\n#[ensures(|r| r == x + 1)]\npub fn base_step(x: u8) -> u8 { base::step(x) }\n\
         #[cfg(feature = \"with_extra\")]\n#[requires(x < 254)]\n#[ensures(|r| r == x + 2)]\npub fn base_step(x: u8) -> u8 { base::step(x) }\n\
         #[cfg(feature = \"with_extra\")]\n#[requires(x < 100)]\n#[ensures(|r| r == x * 2)]\npub fn gated(x: u8) -> u8 { double(x) }\n",
    );
    let path = root.to_str().unwrap();

    let (code, out_off, err) = run(&["check", path, "--prove", "--json"]);
    assert_eq!(code, 0, "{out_off}\n{err}");
    assert!(out_off.contains("\"id\":\"contract::base::step\""), "{out_off}");
    assert!(out_off.contains("\"id\":\"contract::app::base_step\""), "{out_off}");
    assert!(!out_off.contains("contract::app::gated"), "{out_off}");
    assert!(!out_off.contains("__dg_contract_"), "{out_off}");

    let (code, out_on, err) = run(&["check", path, "--prove", "--features", "with_extra", "--json"]);
    assert_eq!(code, 0, "{out_on}\n{err}");
    assert!(out_on.contains("\"id\":\"contract::base::step\""), "{out_on}");
    assert!(out_on.contains("\"id\":\"contract::app::base_step\""), "{out_on}");
    assert!(out_on.contains("\"id\":\"contract::extra::double\""), "{out_on}");
    assert!(out_on.contains("\"id\":\"contract::app::gated\""), "{out_on}");
    assert!(!out_on.contains("__dg_contract_"), "{out_on}");

    let (code, out_b1, err_b1) = run(&["build", path, "--release", "--contracts", "--no-default-features"]);
    assert_eq!(code, 0, "{out_b1}\n{err_b1}");
    let (code, out_b2, err_b2) = run(&["build", path, "--release", "--contracts", "--features", "with_extra"]);
    assert_eq!(code, 0, "{out_b2}\n{err_b2}");
    let dir1 = err_b1.rsplit_once("Built in ").unwrap().1.trim();
    let dir2 = err_b2.rsplit_once("Built in ").unwrap().1.trim();
    assert_ne!(dir1, dir2, "distinct feature sets must produce isolated release cache dirs");

    write(
        "extra/src/lib.rs",
        "#[requires(x < 50)]\n#[ensures(|r| r == x * 2)]\npub fn double(x: u8) -> u8 { x * 2 }\n",
    );
    let (code, out_bad, err) = run(&["check", path, "--prove", "--features", "with_extra", "--json"]);
    assert_eq!(code, 1, "{out_bad}\n{err}");
    assert!(out_bad.contains("contract::app::gated"), "{out_bad}");
    let (code, out_still_ok, err) = run(&["check", path, "--prove", "--no-default-features", "--json"]);
    assert_eq!(code, 0, "{out_still_ok}\n{err}");
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn cargo_contracts_support_receivers_and_traits_across_crates() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("contracts-traits");
    let _ = std::fs::remove_dir_all(&root);
    let write = |name: &str, text: &str| {
        let file = root.join(name);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("Cargo.toml", "[workspace]\nmembers=['api','impls','app']\nresolver='2'\n");
    write("api/Cargo.toml", "[package]\nname='api'\nversion='0.1.0'\nedition='2021'\n");
    write("impls/Cargo.toml", "[package]\nname='impls'\nversion='0.1.0'\nedition='2021'\n[dependencies]\napi={path='../api'}\n");
    write("app/Cargo.toml", "[package]\nname='app'\nversion='0.1.0'\nedition='2021'\n[dependencies]\napi={path='../api'}\nimpls={path='../impls'}\n");
    write(
        "api/src/lib.rs",
        "pub trait Tick {\n\
             #[requires(self.count < 100)]\n\
             #[ensures(|r| self.count == old(self.count) + 1 && r == self.count)]\n\
             fn tick(&mut self) -> u8;\n\
             #[requires(self.count < 99)]\n\
             #[ensures(|r| self.count == old(self.count) + 2 && r == self.count)]\n\
             fn tick_twice(&mut self) -> u8 {\n\
                 self.tick();\n\
                 self.tick()\n\
             }\n\
         }\n\
         pub trait Limit {\n\
             #[requires(x <= 100)]\n\
             #[ensures(|r| r >= x)]\n\
             fn apply(x: u8) -> u8;\n\
         }\n",
    );
    write(
        "impls/src/lib.rs",
        "use api::{Limit, Tick};\n\
         pub struct Clock { pub count: u8 }\n\
         impl Clock {\n\
             #[ensures(|r| r.count == v)]\n\
             pub fn new(v: u8) -> Self { Clock { count: v } }\n\
             #[ensures(|r| r == self.count)]\n\
             pub fn read(&self) -> u8 { self.count }\n\
         }\n\
         impl Tick for Clock {\n\
             #[requires(self.count < 255)]\n\
             #[ensures(|r| r == old(self.count) + 1 && self.count == r)]\n\
             fn tick(&mut self) -> u8 { self.count += 1; self.count }\n\
         }\n\
         pub struct Fast;\n\
         impl Limit for Fast {\n\
             #[ensures(|r| r == x)]\n\
             fn apply(x: u8) -> u8 { x }\n\
         }\n",
    );
    write(
        "app/src/lib.rs",
        "use api::{Limit, Tick};\n\
         use impls::{Clock, Fast};\n\
         #[requires(c.count < 99)]\n\
         #[ensures(|r| c.count == old(c.count) + 2 && r == c.count)]\n\
         pub fn advance<T: Tick>(c: &mut T) -> u8 { c.tick_twice() }\n\
         #[requires(x <= 100)]\n\
         #[ensures(|r| r >= x)]\n\
         pub fn call_fast(x: u8) -> u8 { Fast::apply(x) }\n\
         #[ensures(|r| r == x)]\n\
         pub fn make_and_read(x: u8) -> u8 { let c = Clock::new(x); c.read() }\n",
    );
    let path = root.to_str().unwrap();
    let (code, out, err) = run(&["check", path, "--prove", "--json"]);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(out.contains("\"id\":\"contract::<impls::Clock as api::Tick>::tick\""), "{out}");
    assert!(out.contains("\"id\":\"contract::<impls::Clock as api::Tick>::tick_twice\""), "{out}");
    assert!(out.contains("\"id\":\"contract::impls::Clock::new\""), "{out}");
    assert!(out.contains("\"id\":\"contract::impls::Clock::read\""), "{out}");
    assert!(out.contains("\"id\":\"contract::app::advance\""), "{out}");
    assert!(out.contains("\"id\":\"contract::app::call_fast\""), "{out}");
    assert!(out.contains("\"id\":\"contract::app::make_and_read\""), "{out}");
    assert!(!out.contains("__dg_contract_"), "{out}");

    let (code, audit_out, err) = run(&["audit", path, "--json"]);
    assert!(matches!(code, 0..=2), "{code}\n{audit_out}\n{err}");
    assert!(audit_out.contains("app::advance") && !audit_out.contains("__dg_contract_"), "{audit_out}");

    let (code, build_out, build_err) = run(&["build", path, "--release", "--contracts"]);
    assert_eq!(code, 0, "{build_out}\n{build_err}");

    let orig_impl = std::fs::read_to_string(root.join("impls/src/lib.rs")).unwrap();
    write("impls/src/lib.rs", &orig_impl.replace(" && self.count == r", ""));
    let (code, bad_out, err) = run(&["check", path, "--prove", "--json"]);
    assert_eq!(code, 1, "{bad_out}\n{err}");
    assert!(bad_out.contains("contract::<impls::Clock as api::Tick>::tick"), "{bad_out}");
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn cargo_contracts_work_in_mixed_rust_and_model_packages() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("contracts-mixed");
    let _ = std::fs::remove_dir_all(&root);
    let write = |name: &str, text: &str| {
        let file = root.join(name);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("Cargo.toml", "[package]\nname='mixed_pkg'\nversion='0.1.0'\nedition='2021'\n[workspace]\n");
    write(
        "src/handoff.dg",
        "shared flag: u64 = 0;\nproc p { store flag = 1; }\ninvariant bounded: flag <= 1;\n",
    );
    write(
        "src/lib.rs",
        "#[requires(x < 255)]\n#[ensures(|r| r == x + 1)]\npub fn inc(x: u8) -> u8 { x + 1 }\n",
    );
    let path = root.to_str().unwrap();
    let (code, out, err) = run(&["check", path, "--prove", "--json"]);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(out.contains("contract::mixed_pkg::inc"), "{out}");
    assert!(out.contains("bounded"), "{out}");
    assert!(!out.contains("__dg_contract_"), "{out}");

    let (code, audit_out, err) = run(&["audit", path, "--json"]);
    assert!(matches!(code, 0..=2), "{code}\n{audit_out}\n{err}");
    assert!(audit_out.contains("mixed_pkg::inc") && !audit_out.contains("__dg_contract_"), "{audit_out}");

    write(
        "src/lib.rs",
        "#[requires(x <= 255)]\n#[ensures(|r| r == x + 1)]\npub fn inc(x: u8) -> u8 { x + 1 }\n",
    );
    let (code, bad_out, err) = run(&["check", path, "--prove", "--json"]);
    assert_eq!(code, 1, "{bad_out}\n{err}");
    assert!(bad_out.contains("contract::mixed_pkg::inc"), "{bad_out}");

    write("src/lib.rs", "pub fn greet() { println!(\"hi\"); }\n");
    let (code, plain_out, err) = run(&["check", path, "--prove", "--json"]);
    assert_eq!(code, 0, "{plain_out}\n{err}");
    assert!(!plain_out.contains("contract::"), "{plain_out}");
    let _ = std::fs::remove_dir_all(&root);
}

// A spec that calls contracted functions is not a contracts-only file: `prove --spec` proves the contracts, then
// the spec's claims with the proved `#[ensures]` as summaries, and a variant the contract names still breaks them.
#[test]
fn a_spec_calling_contracted_functions_proves_its_claims_too() {
    let path = write_temp(
        "spec_calls.dg",
        r#"
variant early;
fn ready(c: u64, lo: u64) -> bool { (c < lo || early) && c != 0 }
#[ensures(|r| r == ((c < lo || early) && c != 0))]
fn decide(c: u64, lo: u64) -> bool { ready(c, lo) }

spec Gate {
    var c: u64 = 1;
    var lo: u64 = 0;
    var freed: bool = false;
    var held: bool = true;
    action raise() when lo < 1000 { lo += 1; }
    action release() { held = false; }
    action free() when freed == false && decide(c, if held { 0 } else { lo }) { freed = true; }
    invariant safe: freed == false || held == false;
}
"#,
    );
    let p = path.to_str().unwrap();
    let (code, out, err) = run(&["prove", p, "--spec", "Gate"]);
    assert_eq!(code, 0, "prove failed:\nstdout:\n{out}\nstderr:\n{err}");
    assert!(out.contains("contract `decide`: proved"), "the contract is proved first:\n{out}");
    assert!(out.contains("invariant `safe`: proved"), "then the spec's claim:\n{out}");
    let (code, out, err) = run(&["prove", p, "--spec", "Gate", "--variant", "early"]);
    assert_ne!(code, 0, "the variant must break `safe`:\nstdout:\n{out}\nstderr:\n{err}");
    assert!(!out.contains("invariant `safe`: proved"), "{out}");
}

// Each action of a spec takes and releases the spec's lock in one step. The stuck-state search once chose states where
// the lock was held and every action waited for it, so `deadlock` stayed unproved for a spec this size (the
// production IncLife, 2027-01-01). With coarse steps a lock that no process holds where it pauses is free.
#[test]
fn a_spec_whose_actions_wait_only_for_its_lock_cannot_deadlock() {
    let path = write_temp(
        "spec_lock_free.dg",
        r#"
variant alloc_resets_state;
variant join_resets_counter;
param NMAX: u64 = 3;
const NCAP: u64 = 1048576;
fn ia_alloc(v: u64, n: u64) -> [u64; 5] {
    [1, v, n + 1, 1, n]
}
fn jl_set(k: u64, v: u64, n: u64) -> [u64; 3] {
    [1, n, if k == 0 { 1 } else { 2 }]
}
spec Inc {
    var next: u64 = 0;
    var jst: u64 = 1;
    var ver: u64 = 0;
    var made: u64 = 0;
    var dup: bool = false;
    var skip: bool = false;
    var moved: bool = false;
    var cur: u64 = 0;
    var rn: u64 = 0;
    var rv: u64 = 0;
    var phase: u64 = 0;
    var pend: bool = false;
    var pn: u64 = 0;
    var pv: u64 = 0;
    var plive: bool = false;
    var mphase: u64 = 0;
    var mk: u64 = 0;
    var mv: u64 = 0;
    var mn: u64 = 0;
    var mpend: bool = false;
    var mpk: u64 = 0;
    var mpv: u64 = 0;
    var mpn: u64 = 0;
    action read() when phase == 0 && jst == 1 { rn = next; rv = ver; phase = 1; }
    action commit() when phase == 1 && next < NMAX && ver < NMAX && rn < NCAP {
        let o: [u64; 5] = ia_alloc(rv, rn);
        if o[0] == 0 || ver == o[1] {
            if o[4] < made { dup = true; }
            if o[4] != rn { skip = true; }
            if o[3] != jst { moved = true; }
            next = o[2];
            jst = o[3];
            ver += 1;
            if o[4] + 1 > made { made = o[4] + 1; }
            cur = o[4] + 1;
        }
        phase = 0;
    }
    action land() when pend && plive && next < NMAX && ver < NMAX && pn < NCAP {
        let o: [u64; 5] = ia_alloc(pv, pn);
        if o[0] == 0 || ver == o[1] {
            if o[4] < made { dup = true; }
            if o[4] != pn { skip = true; }
            if o[3] != jst { moved = true; }
            next = o[2];
            jst = o[3];
            ver += 1;
            if o[4] + 1 > made { made = o[4] + 1; }
        }
        pend = false;
    }
    action mread(k in 0..2u64) when mphase == 0 && jst == (if k == 0 { 2 } else { 1 }) { mk = k; mv = ver; mn = next; mphase = 1; }
    action mset() when mphase == 1 && ver < NMAX && mn < NCAP {
        let o: [u64; 3] = jl_set(mk, mv, mn);
        if o[0] == 0 || ver == mv { ver += 1; next = o[1]; jst = o[2]; }
        mphase = 0;
    }
    action mexpire() { mpend = false; }
    invariant consecutive: dup == false && skip == false && made == next;
    invariant monotone: cur <= next;
    invariant state_kept: moved == false;
    lemma basics: (pend == false || (pv <= ver && pn <= next && (pv != ver || pn == next)))
        && (phase != 1 || (rv <= ver && rn <= next && (rv != ver || rn == next))) && next == made
        && (mphase != 1 || (mv <= ver && mn <= next && (mv != ver || mn == next)))
        && (mpend == false || (mpv <= ver && mpn <= next && (mpv != ver || mpn == next)))
        && (jst == 1 || jst == 2) && mk < 2 && mpk < 2
        && (phase != 1 || rv != ver || jst == 1) && (pend == false || pv != ver || jst == 1) && (moved == false || alloc_resets_state);
    lemma bounded: next <= NCAP && made <= NCAP && ver <= NMAX;
}
"#,
    );
    let p = path.to_str().unwrap();
    let (code, out, err) = run(&["prove", p, "--spec", "Inc"]);
    assert_eq!(code, 0, "prove failed:\nstdout:\n{out}\nstderr:\n{err}");
    assert!(out.contains("`deadlock`: proved"), "deadlock is proved:\n{out}");
    assert!(out.contains("every claim is proved"), "{out}");
}

/// A built program checks each `ensures NAME on return` that reads only what its process holds: a
/// build with debug assertions panics at the return that breaks it, naming it, and a release build
/// says so on stderr and goes on. One that reads `shared` state is judged by the checker alone.
#[test]
fn a_built_program_checks_a_contract_on_return_of_its_locals() {
    let source = "variant short;\nshared x: u64 = 0;\nproc p ensures three on return { n == 3 } ensures wrote on return { x >= 1 } {\n    let mut n: u64 = 1;\n    n = if short { 2 } else { 3 };\n    store x = n;\n}\ninvariant small: x <= 3;\nexpect [] => pass;\nexpect [short] => violates three;\n";
    let file = write_temp("returns.dg", source);
    let dir = file.parent().unwrap();
    let path = file.to_str().unwrap();
    let said = |bin: &Path| {
        let out = std::process::Command::new(bin).output().unwrap();
        (out.status.success(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    let kept = dir.join("returns_kept");
    let (code, out, err) = run(&["build", path, "-o", kept.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}\n{err}");
    let (ok, err) = said(&kept);
    assert!(ok && !err.contains("ensures"), "{err}");
    let debug = dir.join("returns_debug");
    let (code, out, err) = run(&["build", path, "--variant", "short", "-o", debug.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}\n{err}");
    let (ok, err) = said(&debug);
    assert!(!ok && err.contains("danger: `ensures three on return` of `p` is broken at a return"), "{err}");
    let release = dir.join("returns_release");
    let (code, out, err) = run(&["build", path, "--release", "--variant", "short", "-o", release.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}\n{err}");
    let (ok, err) = said(&release);
    assert!(ok && err.contains("danger: `ensures three on return` of `p` is broken at a return") && !err.contains("`wrote`"), "{err}");
}
