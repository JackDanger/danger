//! End-to-end verification of Danger's pure-Danger (`.dg`) Z3 SMT solver (`danger z3` and `DANGER_Z3=builtin`).
//! Tests both:
//! 1. Every `.dg` solver module passes `danger test` (its embedded `spec` + `invariant` + `expect`).
//! 2. Full Z3 SMT-LIB2 feature coverage (SAT, RUP proofs, UNSAT cores, push/pop, BV, Arrays,
//!    EUF, LIA, LRA, ADTs, Strings/RegLan, Quantifiers, Tactics, Simplify/Eval, Models).
//! 3. `DANGER_Z3=builtin danger prove` proves real `.dg` examples without any external Z3 binary.

use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn danger_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_danger"))
}

fn run_z3_dg(script: &str) -> String {
    let mut child = Command::new(danger_bin())
        .args(["z3", "-smt2", "-in"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn danger z3");
    child.stdin.as_mut().unwrap().write_all(script.as_bytes()).expect("write smt2");
    drop(child.stdin.take());
    let out = child.wait_with_output().expect("wait danger z3");
    assert!(
        out.status.success(),
        "danger z3 failed: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
}

#[test]
fn danger_z3_reports_pinned_version() {
    let out = Command::new(danger_bin()).args(["z3", "--version"]).output().expect("danger z3 --version");
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("Z3 version 5.5.0"), "unexpected version: {text}");
}

#[test]
fn every_z3_dg_module_spec_passes_danger_test() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/formal/control/solver/z3_dg");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .expect("read z3_dg dir")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("dg"))
        .collect();
    files.sort();
    assert!(files.len() >= 13, "expected >= 13 pure-.dg Z3 modules, found {}", files.len());

    let tmp_dir = std::env::temp_dir().join(format!("danger-z3dg-specs-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&tmp_dir);
    for file in files {
        let src = std::fs::read_to_string(&file).expect("read .dg module");
        assert!(src.contains("spec "), "{} must contain a Danger spec", file.display());
        assert!(src.contains("expect "), "{} must contain a Danger expect", file.display());
        // Extract the embedded Danger spec + expect section (before crate-internal `use super::...` / Rust impls)
        // so `danger test` can model-check every module's formal spec in isolation.
        let mut spec_src = String::new();
        for line in src.lines() {
            spec_src.push_str(line);
            spec_src.push('\n');
            if line.trim_start().starts_with("expect ") && line.trim_end().ends_with(';') {
                break;
            }
        }
        let stem = file.file_stem().unwrap().to_str().unwrap();
        let tmp_file = tmp_dir.join(format!("{stem}_spec.dg"));
        std::fs::write(&tmp_file, &spec_src).expect("write extracted spec .dg");

        let out = Command::new(danger_bin())
            .args(["test", tmp_file.to_str().unwrap()])
            .output()
            .expect("run danger test on .dg solver module spec");
        assert!(
            out.status.success(),
            "danger test failed on {}:\nstdout:\n{}\nstderr:\n{}",
            file.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn sat_rup_proofs_cores_and_incremental_push_pop() {
    let script = r#"
(set-option :produce-unsat-cores true)
(set-option :produce-proofs true)
(declare-const p Bool)
(declare-const q Bool)
(assert (or p q))
(push 1)
(assert (! (not p) :named h1))
(assert (! (not q) :named h2))
(check-sat)
(get-unsat-core)
(pop 1)
(check-sat)
(check-sat-assuming ((not p) (not q)))
(get-unsat-assumptions)
(reset-assertions)
(assert p)
(assert (not p))
(check-sat)
(get-proof)
(exit)
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "unsat", "full:\n{out}");
    assert!(lines[1].contains("h1") && lines[1].contains("h2"), "core: {}", lines[1]);
    assert_eq!(lines[2], "sat", "after pop:\n{out}");
    assert_eq!(lines[3], "unsat", "assuming:\n{out}");
    assert!(lines[4].contains("(not p)") || lines[4].contains("(not q)"), "assumptions: {}", lines[4]);
    assert_eq!(lines[5], "unsat", "after reset:\n{out}");
    assert!(out.contains("(proof"), "expected RUP proof certificate:\n{out}");
}

#[test]
fn bitvectors_and_arrays_full_ops() {
    let script = r#"
(set-logic QF_ABV)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(declare-const a (Array (_ BitVec 4) (_ BitVec 8)))
(declare-const b (Array (_ BitVec 4) Bool))
(assert (= x #x06))
(assert (= y (bvshl x (_ bv1 8))))
(assert (= (bvudiv y (_ bv3 8)) (_ bv4 8)))
(assert (= (bvsdiv (_ bv250 8) (_ bv2 8)) (_ bv253 8)))
(assert (= ((_ rotate_left 2) #x01) #x04))
(assert (= ((_ repeat 2) #x3) #x33))
(assert (= (select (store a #x5 y) #x5) #x0c))
(assert (select (store ((as const (Array (_ BitVec 4) Bool)) false) #x2 true) #x2))
(check-sat)
(get-value (y))
(push 1)
(assert (= ((_ sign_extend 8) #x80) #x0080))
(check-sat)
(pop 1)
(assert (= (store a #x1 #xaa) (store a #x1 #xaa)))
(check-sat)
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "sat", "{out}");
    assert_eq!(lines[1], "((y #x0c))", "{out}");
    assert_eq!(lines[2], "unsat", "sign_extend of 0x80 must be 0xff80, not 0x0080:\n{out}");
    assert_eq!(lines[3], "sat", "array equality:\n{out}");
}

#[test]
fn euf_congruence_closure_and_distinct() {
    let script = r#"
(set-logic QF_UF)
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(declare-const c U)
(declare-fun f (U) U)
(declare-fun g (U U) U)
(assert (= a b))
(assert (= b c))
(push 1)
(assert (distinct (f (g a b)) (f (g c a))))
(check-sat)
(pop 1)
(assert (= (f a) (f c)))
(check-sat)
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines, vec!["unsat", "sat"], "{out}");
}

#[test]
fn lia_and_lra_simplex_gcd_and_branch_and_bound() {
    // 2*x = 1 is UNSAT over Int (GCD test) and SAT (x = 1/2) over Real.
    let script = r#"
(declare-const x Int)
(declare-const y Int)
(push 1)
(assert (= (* 2 x) 1))
(check-sat)
(pop 1)
(push 1)
(assert (>= (+ x y) 10))
(assert (<= x 4))
(assert (<= y 5))
(check-sat)
(pop 1)
(assert (>= (+ x y) 10))
(assert (<= x 4))
(assert (<= y 6))
(check-sat)
(get-value (x y))
(reset)
(declare-const r Real)
(assert (= (* 2 r) 1))
(assert (> r 0.0))
(assert (< r 1.0))
(check-sat)
(get-value (r))
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "unsat", "2x=1 in Int:\n{out}");
    assert_eq!(lines[1], "unsat", "x<=4, y<=5, x+y>=10:\n{out}");
    assert_eq!(lines[2], "sat", "x<=4, y<=6, x+y>=10:\n{out}");
    assert_eq!(lines[3], "((x 4) (y 6))", "unique Int model:\n{out}");
    assert_eq!(lines[4], "sat", "2r=1 in Real:\n{out}");
    assert!(lines[5].contains("(/ 1.0 2.0)"), "Real value: {}", lines[5]);
}

#[test]
fn datatypes_strings_regex_quantifiers_and_tactics() {
    let script = r#"
(declare-datatype Option ((None) (Some (val Int))))
(declare-const o Option)
(assert (= (val (Some 42)) 42))
(assert ((_ is Some) (Some 7)))
(assert (not ((_ is None) (Some 7))))
(assert (= (str.len (str.++ "dan" "ger")) 6))
(assert (str.contains "danger-z3" "z3"))
(assert (str.in_re "aaab" (re.++ (re.+ (str.to_re "a")) (str.to_re "b"))))
(assert (not (str.in_re "b" (re.++ (re.+ (str.to_re "a")) (str.to_re "b")))))
(assert (forall ((b Bool)) (or b (not b))))
(assert (exists ((w (_ BitVec 4))) (= (bvadd w #x3) #x7)))
(check-sat-using (then simplify propagate-values solve-eqs smt))
(simplify (bvadd #x05 #x03))
(simplify (match (Some 9) ((None 0) ((Some v) (+ v 1)))))
(echo "ok")
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "sat", "{out}");
    assert_eq!(lines[1], "#x08", "{out}");
    assert_eq!(lines[2], "10", "{out}");
    assert_eq!(lines[3], "ok", "{out}");
}

#[test]
fn lia_ite_lifting_and_dag_define_fun() {
    let script = r#"
(declare-const x Int)
(declare-const y Int)
(define-fun clamped ((v Int)) Int (ite (< v 0) 0 (ite (> v 10) 10 v)))
(define-fun sum () Int (+ (clamped x) (clamped y)))
(assert (= x 15))
(assert (= y (- 3)))
(assert (distinct sum 10))
(check-sat)
(reset)
(declare-const a Int)
(declare-const b Int)
(assert (distinct a b))
(assert (>= a 0))
(assert (<= a 1))
(assert (>= b 0))
(assert (<= b 1))
(assert (= (+ a b) 1))
(check-sat)
(get-value (a b))
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "unsat", "clamped(15)+clamped(-3) must equal 10:\n{out}");
    assert_eq!(lines[1], "sat", "a,b in {{0,1}}, distinct, a+b=1:\n{out}");
    assert!(
        lines[2] == "((a 0) (b 1))" || lines[2] == "((a 1) (b 0))",
        "unexpected model: {}",
        lines[2]
    );
}

#[test]
fn qf_auflia_int_arrays_and_div_mod_abs() {
    let script = r#"
(declare-const a (Array Int Int))
(declare-const i Int)
(declare-const j Int)
(assert (= (select (store (store a i 10) j 20) i) 15))
(check-sat)
(reset)
(declare-const x Int)
(assert (= (div x 5) 3))
(assert (= (mod x 5) 2))
(assert (distinct x 17))
(check-sat)
(reset)
(declare-const z Int)
(assert (= (abs z) 7))
(assert (< z 0))
(check-sat)
(get-value (z))
(reset)
(declare-const c (Array Int Int))
(assert (= (select ((as const (Array Int Int)) 42) 99) 42))
(check-sat)
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "unsat", "read-over-write cannot yield 15:\n{out}");
    assert_eq!(lines[1], "unsat", "x div 5 = 3 and x mod 5 = 2 implies x = 17:\n{out}");
    assert_eq!(lines[2], "sat", "abs(z) = 7 and z < 0:\n{out}");
    assert_eq!(lines[3], "((z (- 7)))", "z must be -7:\n{out}");
    assert_eq!(lines[4], "sat", "const array select:\n{out}");
}

#[test]
fn symbolic_strings_qf_slia() {
    let script = r#"
(declare-const a String)
(declare-const b String)
(assert (= (str.len (str.++ a b)) 5))
(assert (> (str.len a) 5))
(check-sat)
(reset)
(declare-const p String)
(declare-const s String)
(assert (str.prefixof p s))
(assert (> (str.len p) (str.len s)))
(check-sat)
(reset)
(declare-const u String)
(assert (= (str.len u) 0))
(assert (distinct u ""))
(check-sat)
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "unsat", "len(a++b)=5 and len(a)>5:\n{out}");
    assert_eq!(lines[1], "unsat", "prefixof(p,s) and len(p)>len(s):\n{out}");
    assert_eq!(lines[2], "unsat", "len(u)=0 and u != empty:\n{out}");
}

#[test]
fn z3_opt_maximize_minimize_and_get_objectives() {
    let script = r#"
(declare-const x Int)
(declare-const y Int)
(assert (>= x 0))
(assert (>= y 0))
(assert (<= (+ x y) 10))
(assert (<= x 6))
(maximize (+ (* 2 x) (* 3 y)))
(check-sat)
(get-objectives)
(reset)
(declare-const w (_ BitVec 8))
(assert (bvuge w #x0a))
(assert (bvule w #x20))
(minimize w)
(check-sat)
(get-objectives)
"#;
    let out = run_z3_dg(script);
    assert!(out.contains("sat"), "{out}");
    assert!(out.contains("(+ (* 2 x) (* 3 y)) 30"), "expected exact Int optimum 30:\n{out}");
    assert!(out.contains("(w #x0a)"), "expected exact BV optimum #x0a:\n{out}");
}

#[test]
fn sound_mbqi_quantifier_counterexample_loop() {
    let script = r#"
(declare-const c Int)
(assert (forall ((x Int)) (or (< x 0) (>= (+ x c) 5))))
(assert (< c 5))
(check-sat)
(reset)
(declare-const c Int)
(assert (forall ((x Int)) (or (< x 0) (>= (+ x c) 5))))
(assert (>= c 5))
(check-sat)
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "unsat", "MBQI must discover counterexample x=0:\n{out}");
    assert_eq!(lines[1], "sat", "MBQI must verify c>=5 satisfies forall x>=0: x+c>=5:\n{out}");
}

#[test]
fn incremental_push_pop_bv_cache_and_scoped_define_fun() {
    let script = r#"
(declare-const x (_ BitVec 8))
(assert (bvuge x #x10))
(assert (bvule x #x20))
(push 1)
(define-fun target () (_ BitVec 8) #x15)
(assert (= x target))
(check-sat)
(get-value (x))
(pop 1)
(push 1)
(define-fun target () (_ BitVec 8) #x25)
(assert (= x target))
(check-sat)
(pop 1)
(push 1)
(assert (= x #x1f))
(check-sat)
(pop 1)
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "sat", "{out}");
    assert_eq!(lines[1], "((x #x15))", "{out}");
    assert_eq!(lines[2], "unsat", "scoped define-fun target=#x25 out of range:\n{out}");
    assert_eq!(lines[3], "sat", "reused BV cache after pop:\n{out}");
}

#[test]
fn ieee754_floating_point_qf_fp() {
    let script = r#"
(declare-const x Float32)
(assert (fp.isNaN x))
(assert (fp.eq x x))
(check-sat)
(reset)
(assert (fp.eq (_ +zero 8 24) (_ -zero 8 24)))
(check-sat)
(reset)
(declare-const a Float32)
(declare-const b Float32)
(assert (fp.lt a b))
(assert (fp.lt b a))
(check-sat)
(reset)
(simplify (fp.eq (fp.add RNE ((_ to_fp 11 53) RNE 1.5) ((_ to_fp 11 53) RNE 2.5)) ((_ to_fp 11 53) RNE 4.0)))
(simplify (fp.isInfinite (fp.div RNE ((_ to_fp 11 53) RNE 1.0) (_ +zero 11 53))))
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "unsat", "NaN cannot fp.eq itself:\n{out}");
    assert_eq!(lines[1], "sat", "+0.0 == -0.0 in IEEE-754:\n{out}");
    assert_eq!(lines[2], "unsat", "fp.lt is asymmetric:\n{out}");
    assert_eq!(lines[3], "true", "1.5 + 2.5 == 4.0:\n{out}");
    assert_eq!(lines[4], "true", "1.0 / +0.0 is +oo:\n{out}");
}

#[test]
fn nonlinear_arithmetic_qf_nia_and_qf_nra() {
    let script = r#"
(declare-const x Int)
(assert (= (* x x) 2))
(check-sat)
(reset)
(declare-const r Real)
(assert (< (* r r) 0.0))
(check-sat)
(reset)
(declare-const a Int)
(declare-const b Int)
(assert (= (* a b) 12))
(assert (= (+ a b) 7))
(assert (> a 0))
(assert (> b 0))
(check-sat)
(get-value ((* a b) (+ a b)))
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "unsat", "x*x = 2 has no integer solution:\n{out}");
    assert_eq!(lines[1], "unsat", "r*r < 0 has no real solution:\n{out}");
    assert_eq!(lines[2], "sat", "a*b=12 and a+b=7 has solution (3,4):\n{out}");
    assert_eq!(lines[3], "(((* a b) 12) ((+ a b) 7))", "model must satisfy a*b=12, a+b=7:\n{out}");
}

#[test]
fn symbolic_word_equations_regex_extensionality_and_maxsmt() {
    let script = r#"
(declare-const x String)
(assert (= (str.++ "dan" x) "danger"))
(assert (distinct x "ger"))
(check-sat)
(reset)
(declare-const s String)
(assert (str.in_re s (re.union (str.to_re "a") (str.to_re "bb"))))
(assert (= (str.len s) 3))
(check-sat)
(reset)
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(assert (= b (store a 5 (select a 5))))
(assert (not (= a b)))
(check-sat)
(reset)
(declare-const v Int)
(assert (or (= v 1) (= v 2)))
(assert-soft (= v 1) :weight 10)
(assert-soft (= v 2) :weight 3)
(check-sat)
(get-value (v))
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "unsat", "Levi prefix stripping:\n{out}");
    assert_eq!(lines[1], "unsat", "symbolic regex length bound:\n{out}");
    assert_eq!(lines[2], "unsat", "array extensionality store(a,5,a[5]) == a:\n{out}");
    assert_eq!(lines[3], "sat", "weighted MaxSMT:\n{out}");
    assert_eq!(lines[4], "((v 1))", "weighted MaxSMT must satisfy weight-10 soft constraint:\n{out}");
}

#[test]
fn quantifier_pattern_triggers() {
    let script = r#"
(declare-fun f (Int) Int)
(declare-const a Int)
(assert (forall ((x Int)) (! (=> (> (f x) 0) (> x 0)) :pattern ((f x)))))
(assert (> (f a) 0))
(assert (<= a 0))
(check-sat)
"#;
    let out = run_z3_dg(script);
    assert_eq!(out, "unsat", "pattern-triggered E-matching must instantiate x:=a:\n{out}");
}

#[test]
fn builtin_z3_dg_proves_real_examples_without_external_z3() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let cases: &[(&str, &[&str])] = &[
        ("examples/peterson.dg", &[]),
        ("examples/two_phase_commit.dg", &[]),
        ("examples/crash_epochs.dg", &["--spec", "Journal"]),
        ("examples/gzippy_ring.dg", &[]),
    ];
    for &(example, extra) in cases {
        let shared = std::env::temp_dir().join(format!(
            "danger-z3dg-shared-{}-{}",
            std::process::id(),
            example.replace('/', "_")
        ));
        let _ = std::fs::remove_dir_all(&shared);
        let mut args = vec!["prove", example];
        args.extend_from_slice(extra);
        args.extend_from_slice(&["--check", "--brief"]);
        let out = Command::new(danger_bin())
            .current_dir(&root)
            .env("DANGER_Z3", "builtin")
            .env("DANGER_PROVE_ANSWERS", "off")
            .env("DANGER_SHARED_DIR", &shared)
            .args(&args)
            .output()
            .expect("run danger prove with DANGER_Z3=builtin");
        let _ = std::fs::remove_dir_all(&shared);
        assert!(
            out.status.success(),
            "DANGER_Z3=builtin danger prove {example} --check failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}
