//! End-to-end verification of Danger's pure-Danger (`.dg`) built-in Z3 SMT solver (`danger z3`).
//! Tests both:
//! 1. Every `.dg` solver module passes `danger test` (its embedded `spec` + `invariant` + `expect`).
//! 2. Full Z3 SMT-LIB2 feature coverage (SAT, RUP proofs, UNSAT cores, push/pop, BV, Arrays,
//!    EUF, LIA, LRA, ADTs, Strings/RegLan, Quantifiers, Tactics, Simplify/Eval, Models).
//! 3. `danger prove` proves real `.dg` examples without any external Z3 binary.

use std::collections::{BTreeMap, BTreeSet};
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
            .env("DANGER_PROVE_ANSWERS", "off")
            .env("DANGER_SHARED_DIR", &shared)
            .args(&args)
            .output()
            .expect("run danger prove with built-in z3_dg");
        let _ = std::fs::remove_dir_all(&shared);
        assert!(
            out.status.success(),
            "danger prove {example} --check failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn numbers_that_happen_to_be_equal_in_a_model_need_not_be() {
    let head = "(declare-fun f (Int) Int)\n(declare-fun p (Int) Bool)\n(declare-const x Int)\n(declare-const y Int)\n";
    let ask = |asserts: &str| run_z3_dg(&format!("{head}{asserts}(check-sat)\n"));
    assert_eq!(ask("(assert (and (<= 0 x) (<= x 5) (<= 0 y) (<= y 5)))\n(assert (not (= (f x) (f y))))\n"), "sat");
    assert_eq!(ask("(assert (and (<= 0 x) (<= x 0) (<= 0 y) (<= y 0)))\n(assert (not (= (f x) (f y))))\n"), "unsat");
    assert_eq!(ask("(assert (= y (+ x 1)))\n(assert (< (f y) (f (+ 1 x))))\n"), "unsat");
    assert_eq!(ask("(assert (= y (+ x 1)))\n(assert (p y))\n(assert (not (p (+ 1 x))))\n"), "unsat");
}

#[test]
fn a_core_names_what_the_answer_rests_on_beside_what_is_always_true() {
    let script = "(set-option :produce-unsat-cores true)\n(declare-const x Int)\n(declare-const y Int)\n(assert (! (= 1 1) :named h0))\n\
        (assert (! (<= y 3) :named h1))\n(assert (! (<= 7 x) :named h2))\n(assert (! (<= x 5) :named h3))\n(check-sat)\n(get-unsat-core)\n";
    assert_eq!(run_z3_dg(script), "unsat\n(h2 h3)");
    assert_eq!(run_z3_dg("(set-option :produce-unsat-cores true)\n(declare-const x Int)\n(assert (! (<= x 5) :named h0))\n(assert (! (= 1 2) :named h1))\n(check-sat)\n(get-unsat-core)\n"), "unsat\n(h1)");
}

/// Random questions about numbers, an array and a function.
struct Asked(u64);

impl Asked {
    fn roll(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) % n
    }

    fn number(&mut self, deep: u32) -> String {
        let kind = self.roll(if deep > 0 { 9 } else { 3 });
        let mut one = || self.number(deep.saturating_sub(1));
        match kind {
            0 | 1 => ["x", "y", "z", "w"][self.roll(4) as usize].to_owned(),
            2 => self.roll(4).to_string(),
            3 => format!("(+ {} {})", one(), one()),
            4 => format!("(- {} {})", one(), one()),
            5 => format!("(f {})", one()),
            6 => format!("(select a {})", one()),
            7 => format!("(select (store a {} {}) {})", one(), one(), one()),
            _ => format!("(ite {} {} {})", self.truth(0), self.number(deep - 1), self.number(deep - 1)),
        }
    }

    fn truth(&mut self, deep: u32) -> String {
        match self.roll(if deep > 0 { 8 } else { 5 }) {
            order @ 0..=4 => format!("({} {} {})", ["<=", "<", "=", ">=", "="][order as usize], self.number(deep.min(1) + 1), self.number(1)),
            5 => format!("(not {})", self.truth(deep - 1)),
            joined => format!("({} {} {})", if joined == 6 { "and" } else { "or" }, self.truth(deep - 1), self.truth(deep - 1)),
        }
    }
}

/// The two solvers agree, and what the built-in one says an answer rests on is enough for z3.
#[test]
fn the_built_in_solver_agrees_with_z3_on_random_questions() {
    let z3 = |script: &str| {
        let mut child = Command::new("z3").args(["-smt2", "-in"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().ok()?;
        child.stdin.take()?.write_all(script.as_bytes()).ok()?;
        Some(String::from_utf8(child.wait_with_output().ok()?.stdout).unwrap())
    };
    if z3("(check-sat)").is_none() {
        return;
    }
    let mut dice = Asked(0x9e37_79b9_7f4a_7c15);
    let asked: Vec<(String, Vec<String>)> = (0..400)
        .map(|_| {
            let mut head = String::from("(declare-fun f (Int) Int)\n(declare-const a (Array Int Int))\n");
            for name in ["x", "y", "z", "w"] {
                head += &format!("(declare-const {name} Int)\n");
                if dice.roll(5) > 0 {
                    head += &format!("(assert (and (<= 0 {name}) (<= {name} {})))\n", 1 + dice.roll(5));
                }
            }
            (head, (0..2 + dice.roll(5)).map(|_| dice.truth(2)).collect())
        })
        .collect();
    let script: String = asked
        .iter()
        .map(|(head, all)| {
            let named: String = all.iter().enumerate().map(|(n, t)| format!("(assert (! {t} :named h{n}))\n")).collect();
            format!("(reset)\n(set-option :produce-unsat-cores true)\n{head}{named}(check-sat)\n(get-unsat-core)\n")
        })
        .collect();
    let verdicts = |out: &str| -> Vec<String> { out.lines().filter(|l| ["sat", "unsat", "unknown"].contains(l)).map(str::to_owned).collect() };
    let (ours, theirs) = (run_z3_dg(&script), z3(&script).unwrap());
    let (said, expected) = (verdicts(&ours), verdicts(&theirs));
    assert_eq!((said.len(), expected.len()), (asked.len(), asked.len()), "{ours}");
    for (n, (head, all)) in asked.iter().enumerate() {
        assert_eq!(said[n], expected[n], "question {n}:\n{head}{}", all.join("\n"));
    }
    let cores = ours.lines().zip(ours.lines().skip(1)).filter(|(verdict, _)| *verdict == "unsat").map(|(_, core)| core);
    let refuted = asked.iter().zip(&said).filter(|(_, verdict)| *verdict == "unsat").map(|(question, _)| question);
    let mut rests = String::new();
    let mut count = 0;
    for ((head, all), core) in refuted.zip(cores) {
        let few: String = core.trim_matches(['(', ')']).split_whitespace().map(|h| format!("(assert {})\n", all[h[1..].parse::<usize>().unwrap()])).collect();
        rests += &format!("(reset)\n{head}{few}(check-sat)\n");
        count += 1;
    }
    assert!(count > 40, "{count}");
    assert_eq!(verdicts(&z3(&rests).unwrap()), vec!["unsat"; count]);
}

#[test]
fn lia_reuses_tableau_across_dpll_rounds() {
    let z3 = |script: &str| {
        let mut child = Command::new("z3").args(["-smt2", "-in"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().ok()?;
        child.stdin.take()?.write_all(script.as_bytes()).ok()?;
        Some(String::from_utf8(child.wait_with_output().ok()?.stdout).unwrap())
    };
    if z3("(check-sat)").is_none() {
        return;
    }
    let script = r#"
(reset)
(set-option :produce-unsat-cores true)
(declare-const a Int)
(declare-const b Int)
(declare-const c Int)
(declare-const d Int)
(assert (! (<= 0 a) :named h0))
(assert (! (<= 0 b) :named h1))
(assert (! (<= 0 c) :named h2))
(assert (! (<= 0 d) :named h3))
(assert (! (or (= (+ a b) 5) (= (+ a b) 7) (= (+ a b) 9)) :named h4))
(assert (! (or (= (+ b c) 4) (= (+ b c) 6) (= (+ b c) 8)) :named h5))
(assert (! (or (= (+ c d) 3) (= (+ c d) 5) (= (+ c d) 7)) :named h6))
(assert (! (or (= (* 2 a) 3) (= (* 2 b) 5) (= (+ a b c d) 1)) :named h7))
(check-sat)
(get-unsat-core)
(reset)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (and (<= 0 x) (<= 0 y) (<= 0 z)))
(assert (or (= (* 2 x) 3) (= (+ x y) 6)))
(assert (or (= (* 2 y) 5) (= (+ y z) 5)))
(assert (= (+ x z) 7))
(check-sat)
"#;
    let verdicts = |out: &str| -> Vec<String> { out.lines().filter(|l| ["sat", "unsat", "unknown"].contains(l)).map(str::to_owned).collect() };
    let ours = run_z3_dg(script);
    let theirs = z3(script).unwrap();
    let said = verdicts(&ours);
    let expected = verdicts(&theirs);
    assert_eq!(said, vec!["unsat", "sat"], "ours:\n{ours}");
    assert_eq!(said, expected, "ours:\n{ours}\ntheirs:\n{theirs}");
    let core_line = ours.lines().nth(1).unwrap_or("");
    let hyps = [
        "(<= 0 a)",
        "(<= 0 b)",
        "(<= 0 c)",
        "(<= 0 d)",
        "(or (= (+ a b) 5) (= (+ a b) 7) (= (+ a b) 9))",
        "(or (= (+ b c) 4) (= (+ b c) 6) (= (+ b c) 8))",
        "(or (= (+ c d) 3) (= (+ c d) 5) (= (+ c d) 7))",
        "(or (= (* 2 a) 3) (= (* 2 b) 5) (= (+ a b c d) 1))",
    ];
    let core_asserts: String = core_line
        .trim_matches(['(', ')'])
        .split_whitespace()
        .map(|h| format!("(assert {})\n", hyps[h[1..].parse::<usize>().unwrap()]))
        .collect();
    let check_core = format!("(reset)\n(declare-const a Int)\n(declare-const b Int)\n(declare-const c Int)\n(declare-const d Int)\n{core_asserts}(check-sat)\n");
    assert_eq!(verdicts(&z3(&check_core).unwrap()), vec!["unsat"], "invalid core {core_line}");
}

#[test]
fn euf_persists_nodes_across_dpll_rounds() {
    let z3 = |script: &str| {
        let mut child = Command::new("z3").args(["-smt2", "-in"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().ok()?;
        child.stdin.take()?.write_all(script.as_bytes()).ok()?;
        Some(String::from_utf8(child.wait_with_output().ok()?.stdout).unwrap())
    };
    if z3("(check-sat)").is_none() {
        return;
    }
    let script = r#"
(reset)
(declare-fun f (Int) Int)
(declare-const a Int)
(declare-const b Int)
(declare-const c Int)
(assert (or (= a b) (= b c)))
(assert (or (= a c) (= b c)))
(assert (= (f a) 1))
(assert (or (= (f b) 2) (= (f c) 2)))
(assert (not (= (f b) (f c))))
(assert (or (not (= a b)) (not (= (f a) (f b)))))
(assert (or (not (= b c)) (not (= (f b) (f c)))))
(check-sat)
(reset)
(declare-fun f (Int) Int)
(declare-const a Int)
(declare-const b Int)
(declare-const c Int)
(assert (or (= a b) (= b c)))
(assert (= (f a) 1))
(assert (or (= (f b) 1) (= (f c) 2)))
(assert (= (+ a b) 4))
(assert (not (= a 0)))
(assert (= (+ b c) 6))
(check-sat)
"#;
    let verdicts = |out: &str| -> Vec<String> { out.lines().filter(|l| ["sat", "unsat", "unknown"].contains(l)).map(str::to_owned).collect() };
    let ours = run_z3_dg(script);
    let theirs = z3(script).unwrap();
    let said = verdicts(&ours);
    let expected = verdicts(&theirs);
    assert_eq!(said, vec!["unsat", "sat"], "ours:\n{ours}");
    assert_eq!(said, expected, "ours:\n{ours}\ntheirs:\n{theirs}");
}

#[test]
fn cdcl_t_incremental_push_pop_and_zero_dep_prover() {
    // 1. Incremental CdclTCache across multiple push/pop frames in QF_LIA + EUF.
    let script = r#"
(declare-const x Int)
(declare-const y Int)
(declare-fun f (Int) Int)
(assert (>= x 0))
(assert (>= y 0))
(assert (<= y 10))
(assert (= (+ x y) 10))
(push 1)
(assert (> x 11))
(check-sat)
(pop 1)
(push 1)
(assert (= x 4))
(assert (= (f x) 99))
(assert (not (= (f 4) 99)))
(check-sat)
(pop 1)
(push 1)
(assert (= x 4))
(assert (= (f x) 99))
(check-sat)
(get-value (x y))
(pop 1)
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "unsat", "push 1:\n{out}");
    assert_eq!(lines[1], "unsat", "push 2:\n{out}");
    assert_eq!(lines[2], "sat", "push 3:\n{out}");
    assert!(lines[3].contains("(x 4)") && lines[3].contains("(y 6)"), "model:\n{out}");

    // 2. Zero-dependency prover: `danger prove` with an empty `PATH`
    // settles `examples/crash_epochs.dg --spec Journal`.
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let shared = std::env::temp_dir().join(format!("danger-z3dg-default-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&shared);
    let res = Command::new(danger_bin())
        .current_dir(&root)
        .env("PATH", "")
        .env("DANGER_PROVE_ANSWERS", "off")
        .env("DANGER_SHARED_DIR", &shared)
        .args(["prove", "examples/crash_epochs.dg", "--spec", "Journal", "--check", "--brief"])
        .output()
        .expect("run danger prove with the built-in solver");
    let _ = std::fs::remove_dir_all(&shared);
    assert!(
        res.status.success(),
        "zero-dep danger prove failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&res.stdout),
        String::from_utf8_lossy(&res.stderr)
    );
}

#[test]
fn z3_dg_native_rup_certificate_cli_roundtrip() {
    let dir = std::env::temp_dir().join(format!("danger-z3dg-cert-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let smt = dir.join("prop.smt2");
    std::fs::write(
        &smt,
        "(set-logic QF_ABV)\n(declare-const x (_ BitVec 16))\n(declare-const y (_ BitVec 16))\n\
         (assert (not (= (bvadd x y) (bvadd y x))))\n(check-sat)\n",
    )
    .unwrap();
    let exp = Command::new(danger_bin())
        .args(["certificate", smt.to_str().unwrap(), "--export", "z3-dg"])
        .output()
        .expect("run danger certificate --export z3-dg");
    assert!(
        exp.status.success(),
        "certificate export failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&exp.stdout),
        String::from_utf8_lossy(&exp.stderr)
    );
    let cert_path = smt.with_added_extension("alethe");
    let cert = std::fs::read_to_string(&cert_path).unwrap();
    assert!(cert.starts_with("(danger-rup-z3dg-v1 "), "unexpected cert:\n{cert}");
    // Independently replay the certificate with ZERO solver flags.
    let chk = Command::new(danger_bin())
        .args(["certificate", smt.to_str().unwrap()])
        .output()
        .expect("run danger certificate replay");
    assert!(
        chk.status.success(),
        "certificate replay failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn live_rup_farkas_and_model_self_verification_and_symbolic_fp_min_max() {
    // 1. Verify `:all-statistics` reports non-zero `:verified-unsats` and `:verified-sats`
    // across BV, incremental BV push/pop, LIA Simplex, and AUFLIA!
    let script = r#"
(declare-const a (_ BitVec 16))
(declare-const b (_ BitVec 16))
(push 1)
(assert (not (= (bvadd a b) (bvadd b a))))
(check-sat)
(pop 1)
(push 1)
(assert (= (bvadd a b) #x002a))
(assert (= a #x0010))
(check-sat)
(pop 1)
(reset)
(declare-const x Int)
(declare-const y Int)
(assert (<= (+ x y) 5))
(assert (>= x 3))
(assert (>= y 3))
(check-sat)
(reset)
(declare-const x Int)
(declare-const y Int)
(assert (<= (+ x y) 10))
(assert (>= x 4))
(assert (>= y 6))
(check-sat)
(get-info :all-statistics)
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "unsat", "{out}");
    assert_eq!(lines[1], "sat", "{out}");
    assert_eq!(lines[2], "unsat", "{out}");
    assert_eq!(lines[3], "sat", "{out}");
    assert!(
        lines[4].contains(":verified-sats 1"),
        "expected verified-sats counter in statistics:\n{out}"
    );

    // 2. Symbolic IEEE-754 `fp.min`, `fp.max`, and 1-arg `(_ to_fp eb sb) bv` bit-level laws:
    // For any non-NaN Float32 `x`, `fp.min(x, NaN) == x`, `fp.max(x, x) == x`, and
    // `fp.min(+0.0, -0.0)` is `-0.0` (sign bit 1) while `fp.max(+0.0, -0.0)` is `+0.0`.
    let fp_script = r#"
(declare-const x Float32)
(declare-const y Float32)
(push 1)
(assert (not (fp.isNaN x)))
(assert (not (fp.eq (fp.min x (_ NaN 8 24)) x)))
(check-sat)
(pop 1)
(push 1)
(assert (not (fp.isNaN x)))
(assert (not (fp.isNaN y)))
(assert (fp.lt x y))
(assert (not (fp.eq (fp.min x y) x)))
(check-sat)
(pop 1)
(push 1)
(assert (not (fp.isNaN x)))
(assert (not (fp.isNaN y)))
(assert (fp.lt x y))
(assert (not (fp.eq (fp.max x y) y)))
(check-sat)
(pop 1)
(push 1)
(assert (not (= ((_ to_fp 8 24) #x3f800000) (fp #b0 #x7f #b00000000000000000000000))))
(check-sat)
(pop 1)
(get-info :all-statistics)
"#;
    let fp_out = run_z3_dg(fp_script);
    let fp_lines: Vec<&str> = fp_out.lines().collect();
    assert_eq!(&fp_lines[..4], &["unsat", "unsat", "unsat", "unsat"], "symbolic FP laws:\n{fp_out}");
    assert!(
        fp_lines[4].contains(":verified-unsats 4"),
        "expected all 4 FP UNSAT verdicts to be live RUP-verified:\n{fp_out}"
    );
}

/// Multi-theory differential fuzzer: compares pure-.dg `z3_dg` against external `z3` across
/// randomly generated QF_BV, QF_ABV, and QF_FP (IEEE-754) queries.
#[test]
fn differential_fuzz_bv_abv_and_fp_against_z3() {
    let z3 = |script: &str| {
        let mut child = Command::new("z3")
            .args(["-smt2", "-in"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .ok()?;
        child.stdin.take()?.write_all(script.as_bytes()).ok()?;
        Some(String::from_utf8(child.wait_with_output().ok()?.stdout).unwrap())
    };
    if z3("(check-sat)\n").is_none() {
        return;
    }
    let mut rng = Asked(0x5eed_cafe_1234_5678);
    let mut script = String::new();
    // 40 randomized QF_ABV queries (bitwise, arithmetic, shifts, array store/select).
    for _ in 0..40 {
        script.push_str("(reset)\n(declare-const a (_ BitVec 8))\n(declare-const b (_ BitVec 8))\n(declare-const m (Array (_ BitVec 8) (_ BitVec 8)))\n");
        for _ in 0..4 {
            let op = match rng.roll(7) {
                0 => "bvadd",
                1 => "bvsub",
                2 => "bvxor",
                3 => "bvand",
                4 => "bvor",
                5 => "bvult",
                _ => "bvslt",
            };
            let c1 = rng.roll(16);
            let c2 = rng.roll(16);
            if op == "bvult" || op == "bvslt" {
                script.push_str(&format!("(assert ({op} (bvadd a (_ bv{c1} 8)) (bvadd b (_ bv{c2} 8))))\n"));
            } else {
                script.push_str(&format!("(assert (= ({op} a (_ bv{c1} 8)) (select (store m b (_ bv{c2} 8)) a)))\n"));
            }
        }
        script.push_str("(check-sat)\n");
    }
    // 20 randomized QF_FP Float32 ordering/class/min/max queries.
    for _ in 0..20 {
        script.push_str("(reset)\n(declare-const x Float32)\n(declare-const y Float32)\n");
        for _ in 0..3 {
            let clause = match rng.roll(8) {
                0 => "(not (fp.isNaN x))",
                1 => "(not (fp.isNaN y))",
                2 => "(fp.lt x y)",
                3 => "(fp.leq y (fp.abs x))",
                4 => "(fp.eq (fp.min x y) x)",
                5 => "(fp.eq (fp.max x y) y)",
                6 => "(fp.isNegative (fp.neg x))",
                _ => "(not (fp.isInfinite x))",
            };
            script.push_str(&format!("(assert {clause})\n"));
        }
        script.push_str("(check-sat)\n");
    }
    let verdicts = |out: &str| -> Vec<String> {
        out.lines()
            .filter(|l| ["sat", "unsat", "unknown"].contains(l))
            .map(str::to_owned)
            .collect()
    };
    let ours = verdicts(&run_z3_dg(&script));
    let theirs = verdicts(&z3(&script).unwrap());
    assert_eq!(ours.len(), 60, "expected 60 verdicts, got {}", ours.len());
    assert_eq!(ours, theirs, "BV/ABV/FP differential fuzz mismatch!");
}

/// Proves symbolic IEEE-754 `fp.add`, `fp.sub`, `fp.mul` laws across rounding modes
/// (commutativity, signed-zero cancellation, NaN propagation, subnormal rounding, overflow),
/// differentially fuzzes symbolic IEEE-754 arithmetic against stock Z3, and round-trips a
/// proof-carrying `QF_FP` `(danger-rup-z3dg-v1 ...)` certificate through `danger certificate`.
#[test]
fn symbolic_ieee754_arithmetic_differential_fuzz_and_certificate() {
    // 1. Symbolic IEEE-754 theorems on Float16 (`(_ FloatingPoint 5 11)`) and small FP (`(_ FloatingPoint 3 4)`).
    let theorems = r#"
(declare-const a (_ FloatingPoint 3 4))
(declare-const b (_ FloatingPoint 3 4))
; Commutativity of fp.add in RNE (for all non-NaN values):
(push 1)
(assert (not (fp.isNaN a)))
(assert (not (fp.isNaN b)))
(assert (not (fp.isNaN (fp.add RNE a b))))
(assert (not (= (fp.add RNE a b) (fp.add RNE b a))))
(check-sat)
(pop 1)
; Exact cancellation x - x: +0.0 in RNE, -0.0 in RTN (for finite x):
(push 1)
(assert (not (fp.isNaN a)))
(assert (not (fp.isInfinite a)))
(assert (not (= (fp.sub RNE a a) (_ +zero 3 4))))
(check-sat)
(pop 1)
(push 1)
(assert (not (fp.isNaN a)))
(assert (not (fp.isInfinite a)))
(assert (not (= (fp.sub RTN a a) (_ -zero 3 4))))
(check-sat)
(pop 1)
; Commutativity of fp.mul in RTZ:
(push 1)
(assert (not (fp.isNaN a)))
(assert (not (fp.isNaN b)))
(assert (not (fp.isNaN (fp.mul RTZ a b))))
(assert (not (= (fp.mul RTZ a b) (fp.mul RTZ b a))))
(check-sat)
(pop 1)
; Distributivity fails in IEEE-754 Float16 (SAT counterexample exists!):
(push 1)
(declare-const x Float16)
(declare-const y Float16)
(assert (not (fp.isNaN x)))
(assert (not (fp.isNaN y)))
(assert (not (fp.isInfinite x)))
(assert (not (fp.isInfinite y)))
(assert (fp.isPositive x))
(assert (fp.isPositive y))
(assert (fp.lt (fp.add RTZ x y) (fp.add RTP x y)))
(check-sat)
(pop 1)
(get-info :all-statistics)
"#;
    let out = run_z3_dg(theorems);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(
        &lines[..5],
        &["unsat", "unsat", "unsat", "unsat", "sat"],
        "symbolic IEEE-754 theorems:\n{out}"
    );
    assert!(
        lines[5].contains(":verified-unsats 4") && lines[5].contains(":verified-sats 1"),
        "expected live RUP + model self-verification on all FP arithmetic verdicts:\n{out}"
    );

    // 2. Proof-carrying QF_FP RUP certificate export + zero-search replay via `danger certificate`.
    let dir = std::env::temp_dir().join(format!("danger-fp-cert-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let smt_path = dir.join("ieee754_cancel.smt2");
    std::fs::write(
        &smt_path,
        "(declare-const a (_ FloatingPoint 3 4))\n\
         (assert (not (fp.isNaN a)))\n\
         (assert (not (fp.isInfinite a)))\n\
         (assert (not (= (fp.sub RTN a a) (_ -zero 3 4))))\n\
         (check-sat)\n",
    )
    .unwrap();
    let exp = Command::new(env!("CARGO_BIN_EXE_danger"))
        .args(["certificate", smt_path.to_str().unwrap(), "--export", "z3-dg"])
        .output()
        .expect("danger certificate --export z3-dg");
    assert!(
        exp.status.success(),
        "QF_FP certificate export failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&exp.stdout),
        String::from_utf8_lossy(&exp.stderr)
    );
    let ver = Command::new(env!("CARGO_BIN_EXE_danger"))
        .args(["certificate", smt_path.to_str().unwrap()])
        .output()
        .expect("danger certificate verify");
    assert!(
        ver.status.success(),
        "QF_FP certificate replay failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&ver.stdout),
        String::from_utf8_lossy(&ver.stderr)
    );
    let _ = std::fs::remove_dir_all(&dir);

    // 3. Differential fuzzing of symbolic fp.add / fp.sub / fp.mul across all 5 rounding modes vs stock Z3.
    let z3 = |script: &str| {
        let mut child = Command::new("z3")
            .args(["-smt2", "-in"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .ok()?;
        child.stdin.take()?.write_all(script.as_bytes()).ok()?;
        Some(String::from_utf8(child.wait_with_output().ok()?.stdout).unwrap())
    };
    if z3("(check-sat)\n").is_none() {
        return;
    }
    let rms = ["RNE", "RNA", "RTP", "RTN", "RTZ"];
    let mut rng = Asked(0x754_1eee_5eed_0001);
    let mut fuzz = String::new();
    for _ in 0..40 {
        let rm = rms[rng.roll(rms.len() as u64) as usize];
        let op = match rng.roll(3) {
            0 => "fp.add",
            1 => "fp.sub",
            _ => "fp.mul",
        };
        let a_bits = rng.roll(128);
        let b_bits = rng.roll(128);
        let c_bits = rng.roll(128);
        let mk_fp = |bits: u64| {
            let s = (bits >> 6) & 1;
            let e = (bits >> 3) & 7;
            let m = bits & 7;
            format!("(fp #b{s} #b{e:03b} #b{m:03b})")
        };
        fuzz.push_str("(reset)\n(declare-const x (_ FloatingPoint 3 4))\n(declare-const y (_ FloatingPoint 3 4))\n");
        if rng.roll(2) == 0 {
            // Concrete-operand exact bit-level equality check against Z3.
            fuzz.push_str(&format!(
                "(assert (= x {}))\n(assert (= y {}))\n(assert (= ({op} {rm} x y) {}))\n(check-sat)\n",
                mk_fp(a_bits),
                mk_fp(b_bits),
                mk_fp(c_bits)
            ));
        } else {
            // Fully symbolic rounding-mode & ordering constraint check against Z3.
            let rm2 = rms[rng.roll(rms.len() as u64) as usize];
            fuzz.push_str(&format!(
                "(assert (fp.leq x {}))\n(assert (fp.geq y {}))\n(assert (fp.lt ({op} {rm} x y) ({op} {rm2} x y)))\n(check-sat)\n",
                mk_fp(a_bits),
                mk_fp(b_bits)
            ));
        }
    }
    let verdicts = |out: &str| -> Vec<String> {
        out.lines()
            .filter(|l| ["sat", "unsat", "unknown"].contains(l))
            .map(str::to_owned)
            .collect()
    };
    let ours = verdicts(&run_z3_dg(&fuzz));
    let theirs = verdicts(&z3(&fuzz).unwrap());
    assert_eq!(ours.len(), 40, "expected 40 FP arithmetic verdicts, got {}", ours.len());
    assert_eq!(ours, theirs, "symbolic IEEE-754 arithmetic differential fuzz mismatch!");

    // 4. Cross-process determinism gate: running the exact same mixed QF_ABV + QF_AUFLIA + QF_FP
    // script across separate `danger z3` processes must return byte-identical verdicts and `:rlimit`!
    let det_script = r#"
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))
(declare-const m1 (Array (_ BitVec 8) (_ BitVec 8)))
(declare-const m2 (Array (_ BitVec 8) (_ BitVec 8)))
(assert (= (select (store m1 a b) a) b))
(assert (= (select (store m2 b a) b) a))
(assert (not (= (bvadd a b) (bvadd b a))))
(check-sat)
(get-info :rlimit)
(reset)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(declare-const arr (Array Int Int))
(push 1)
(assert (<= x y))
(assert (<= y z))
(assert (< z x))
(assert (= (select arr x) (select arr z)))
(check-sat)
(get-info :rlimit)
(pop 1)
"#;
    let r1 = run_z3_dg(det_script);
    let r2 = run_z3_dg(det_script);
    assert_eq!(r1, r2, "z3_dg must be bit-for-bit deterministic across separate processes");
}

/// The solver keeps its bits from one question of a conversation to the next.
#[test]
fn a_kept_solver_takes_each_name_for_what_it_means_now() {
    let script = "
(declare-const x (_ BitVec 8))
(declare-const unused (_ BitVec 8))
(define-fun low () Bool (bvult x #x10))
(assert low)
(push)
(define-fun d () (_ BitVec 8) (bvadd x #x01))
(assert (= d #x05))
(check-sat)
(get-value (x d unused))
(pop)
(push)
(define-fun d () (_ BitVec 8) (bvadd x #x02))
(assert (= x #x07))
(check-sat)
(get-value (d))
(pop)
(push)
(define-fun d () (_ BitVec 8) (bvadd x #x02))
(assert (= d #x05))
(check-sat)
(get-value (x d))
(pop)
(push)
(declare-const d (_ BitVec 8))
(assert (= d #xff))
(check-sat)
(pop)
(assert (bvugt x #x03))
(push)
(assert (= x #x03))
(check-sat)
(pop)
(push)
(assert (= x #x04))
(check-sat)
(pop)
(push)
(assert (bvugt x #x20))
(check-sat)
(pop)
";
    let said = run_z3_dg(script);
    let said: Vec<&str> = said.lines().map(str::trim).collect();
    assert_eq!(
        said,
        [
            "sat",
            "((x #x04) (d #x05) (unused #x00))",
            "sat",
            "((d #x09))",
            "sat",
            "((x #x03) (d #x05))",
            "sat",
            "unsat",
            "sat",
            "unsat",
        ]
    );
}

#[test]
fn in_place_branch_and_bound_handles_backtracking_and_unsat() {
    let script = r#"
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (>= x 0))
(assert (<= x 2))
(assert (>= y 0))
(assert (<= y 2))
(assert (>= z 0))
(assert (<= z 2))
(push 1)
(assert (>= (+ (* 2 x) (* 3 y)) 7))
(assert (<= (+ x y) 3))
(check-sat)
(get-value (x y))
(pop 1)
(push 1)
(assert (>= (+ (* 2 x) (* 2 y)) 5))
(assert (<= (+ (* 2 x) (* 2 y)) 5))
(check-sat)
(pop 1)
(push 1)
(assert (>= (+ (* 2 x) y) 4))
(assert (>= (+ x (* 2 y)) 4))
(assert (<= (+ x y) 2))
(check-sat)
(pop 1)
(push 1)
(assert (= (+ (* 3 x) (* 3 y) (* 2 z)) 7))
(assert (= (+ x y) 1))
(assert (= z 2))
(check-sat)
(get-value (x y z))
(pop 1)
(push 1)
(assert (>= (+ (* 2 x) (* 2 y) (* 2 z)) 7))
(assert (<= (+ (* 2 x) (* 2 y) (* 2 z)) 7))
(check-sat)
(pop 1)
"#;
    let out = run_z3_dg(script);
    let lines: Vec<&str> = out.lines().map(str::trim).collect();
    assert_eq!(lines[0], "sat", "{out}");
    assert!(lines[1] == "((x 1) (y 2))" || lines[1] == "((x 2) (y 1))", "{out}");
    assert_eq!(lines[2], "unsat", "{out}");
    assert_eq!(lines[3], "unsat", "{out}");
    assert_eq!(lines[4], "sat", "{out}");
    assert_eq!(lines[6], "unsat", "{out}");
}

#[test]
fn lia_query_respects_rlimit_budget() {
    let mut script = String::from("(set-option :rlimit 5000)\n");
    for i in 0..16 {
        script.push_str(&format!("(declare-const x{i} Int)\n"));
        script.push_str(&format!("(declare-const q{i} Int)\n"));
        script.push_str(&format!("(declare-const r{i} Int)\n"));
        script.push_str(&format!("(assert (<= 0 x{i}))\n"));
        script.push_str(&format!("(assert (<= 0 r{i}))\n"));
        script.push_str(&format!("(assert (< r{i} 18446744073709551616))\n"));
        script.push_str(&format!("(assert (= x{i} (+ r{i} (* 18446744073709551616 q{i}))))\n"));
    }
    for i in 0..15 {
        script.push_str(&format!(
            "(assert (or (= (+ r{i} 1) r{}) (and (= r{i} 18446744073709551615) (= r{} 0))))\n",
            i + 1,
            i + 1
        ));
    }
    script.push_str("(assert (= r0 0))\n(assert (= r15 1000))\n(check-sat)\n(get-info :reason-unknown)\n");
    let out = run_z3_dg(&script);
    let lines: Vec<&str> = out.lines().map(str::trim).collect();
    assert!(
        matches!(lines.first().copied(), Some("unknown" | "unsat")),
        "unexpected verdict:\n{out}"
    );
    if lines.first() == Some(&"unknown") {
        let reason = lines.get(1).copied().unwrap_or("");
        assert!(
            reason.contains("resource limit") || reason.contains("lia solver budget"),
            "unexpected reason:\n{out}"
        );
    }
}

#[test]
fn a_comparison_of_three_says_it_of_each_two() {
    let out = run_z3_dg(
        "(declare-const a Int)\n(declare-const b Int)\n(declare-const c Int)
(push)\n(assert (<= 0 a 3))\n(assert (= a 5))\n(check-sat)\n(pop)
(push)\n(assert (< 3 a 2))\n(check-sat)\n(pop)
(push)\n(assert (> 3 a 1))\n(check-sat)\n(get-value (a))\n(pop)
(push)\n(assert (= a b c))\n(assert (distinct a c))\n(check-sat)\n(pop)
(push)\n(assert (not (<= a b c)))\n(assert (<= a b))\n(assert (<= b c))\n(check-sat)\n(pop)\n",
    );
    assert_eq!(out.lines().collect::<Vec<_>>(), ["unsat", "unsat", "sat", "((a 2))", "unsat", "unsat"]);
}

/// A sum of some of four numbers, and what it is compared with.
struct Compared {
    sum: Vec<(usize, i64)>,
    by: &'static str,
    with: i64,
}

impl Compared {
    fn random(rng: &mut Asked, most: i64) -> Compared {
        let (mut sum, mut middle) = (Vec::new(), 0);
        for v in 0..4 {
            if rng.roll(3) > 0 {
                let by = [-7, -5, -4, -3, -2, 2, 3, 4, 5, 6, 7, 9][rng.roll(12) as usize];
                sum.push((v, by));
                middle += by * rng.roll(most as u64 + 1) as i64;
            }
        }
        Compared { sum, by: ["<=", ">=", "="][rng.roll(3) as usize], with: middle + rng.roll(7) as i64 - 3 }
    }

    fn holds(&self, of: &[i64; 4]) -> bool {
        let sum: i64 = self.sum.iter().map(|(v, by)| by * of[*v]).sum();
        match self.by {
            "<=" => sum <= self.with,
            ">=" => sum >= self.with,
            _ => sum == self.with,
        }
    }

    fn text(&self) -> String {
        let number = |n: i64| if n < 0 { format!("(- {})", -n) } else { n.to_string() };
        let sum: String = self.sum.iter().map(|(v, by)| format!(" (* {} v{v})", number(*by))).collect();
        format!("({} (+ 0{sum}) {})", self.by, number(self.with))
    }
}

/// Small integer questions, where trying every value tells the answer. Most need several branches.
#[test]
fn integers_are_what_trying_them_all_says() {
    let setting = |name: &str, default: u64| std::env::var(name).map_or(default, |v| v.parse().unwrap());
    let (count, seed) = (setting("DANGER_SOUNDNESS_INTEGERS", 600), setting("DANGER_SOUNDNESS_SEED", 4000));
    let mut rng = Asked((seed << 20) | 0x5eed);
    let mut script: String = (0..4).map(|v| format!("(declare-const v{v} Int)\n")).collect();
    let (mut expected, mut questions) = (Vec::new(), Vec::new());
    for _ in 0..count {
        let most = [3, 5, 7][rng.roll(3) as usize];
        let clauses: Vec<Vec<Compared>> = (0..2 + rng.roll(5))
            .map(|_| (0..[1, 1, 1, 2, 3][rng.roll(5) as usize]).map(|_| Compared::random(&mut rng, most)).collect())
            .collect();
        let side = most + 1;
        let holds = (0..side.pow(4)).any(|n| {
            let of = [n % side, n / side % side, n / side.pow(2) % side, n / side.pow(3)];
            clauses.iter().all(|any| any.iter().any(|one| one.holds(&of)))
        });
        let mut text = String::from("(push)\n");
        for v in 0..4 {
            text += &format!("(assert (<= 0 v{v} {most}))\n");
        }
        for any in &clauses {
            text += &format!("(assert (or false{}))\n", any.iter().map(|one| format!(" {}", one.text())).collect::<String>());
        }
        text += "(check-sat)\n(pop)\n";
        script += &text;
        expected.push(if holds { "sat" } else { "unsat" });
        questions.push(text);
    }
    let out = run_z3_dg(&script);
    let said: Vec<&str> = out.lines().collect();
    assert_eq!(said.len(), expected.len(), "{out}");
    let wrong: Vec<usize> = (0..said.len()).filter(|k| said[*k] != expected[*k] && said[*k] != "unknown").collect();
    assert!(wrong.is_empty(), "{} of {count} are wrong, and the first is `{}`:\n{}", wrong.len(), said[wrong[0]], questions[wrong[0]]);
    let (sat, unknown) = (expected.iter().filter(|e| **e == "sat").count(), said.iter().filter(|s| **s == "unknown").count());
    assert!(sat * 5 > said.len() && sat * 5 < said.len() * 4 && unknown * 20 < said.len(), "too few to mean anything: {sat} sat, {unknown} unknown of {count}");
}

#[test]
fn tactics_solve_eqs_handles_chains_and_dag_def_cycles() {
    // 1. Chained equalities `(P a) /\ a = b /\ b = c /\ not (P c)` must stay unsat under `solve-eqs`.
    // 2. A `define-fun` DAG node `d1 = v + 1` equated with `v` (`v = d1`) must stay unsat and never cycle.
    // 3. Modified `define-fun` Array bodies must still register as BV DAG definitions without falling back.
    let out = run_z3_dg(
        "(push)
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))
(declare-const c (_ BitVec 8))
(assert (bvult a #x10))
(assert (= a b))
(assert (= b c))
(assert (not (bvult c #x10)))
(check-sat-using (then simplify propagate-values solve-eqs elim-uncnstr bit-blast sat))
(pop)
(push)
(declare-const v (_ BitVec 8))
(define-fun d1 () (_ BitVec 8) (bvadd v #x01))
(assert (= v d1))
(check-sat-using (then simplify propagate-values solve-eqs elim-uncnstr bit-blast sat))
(pop)
(push)
(declare-const k (_ BitVec 8))
(declare-const arr (Array (_ BitVec 8) (_ BitVec 8)))
(define-fun arr2 () (Array (_ BitVec 8) (_ BitVec 8)) (store arr k #x2a))
(assert (= k #x03))
(assert (= (select arr2 #x03) #x2a))
(check-sat-using (then simplify propagate-values solve-eqs elim-uncnstr bit-blast sat))
(get-value (k))
(pop)
",
    );
    assert_eq!(out.lines().collect::<Vec<_>>(), ["unsat", "unsat", "sat", "((k #x03))"], "{out}");
}

/// A question about words of two to four bits and an array of four, which has few enough values to try them all.
#[derive(Clone)]
enum Word {
    Var(usize),
    Lit(u64, u32),
    Of(&'static str, Vec<Word>, u32),
    Extract(u32, u32, Box<Word>),
    Extend(&'static str, u32, Box<Word>),
    Read(Box<Array>, Box<Word>),
    If(Box<Truth>, Box<Word>, Box<Word>),
    Named(usize, Box<Word>),
}

#[derive(Clone)]
enum Array {
    Var,
    Store(Box<Array>, Box<Word>, Box<Word>),
    If(Box<Truth>, Box<Array>, Box<Array>),
    Named(usize, Box<Array>),
}

#[derive(Clone)]
enum Truth {
    Of(&'static str, Word, Word),
    Same(Array, Array),
    Join(&'static str, Vec<Truth>),
    Every(bool, Box<Truth>),
    Named(usize, Box<Truth>),
}

/// What a question may say by name, as the terms of a proof that occur more than once.
#[derive(Clone)]
enum Shared {
    Word(Word),
    Array(Array),
    Truth(Truth),
}

struct Asking {
    dice: Asked,
    shared: Vec<Shared>,
}

impl Asking {
    fn roll(&mut self, n: u64) -> u64 {
        self.dice.roll(n)
    }

    /// One of the shared terms for which `of` gives something, at times.
    fn named<T>(&mut self, of: impl Fn(usize, &Shared) -> Option<T>) -> Option<T> {
        let mut all: Vec<T> = self.shared.iter().enumerate().filter_map(|(n, s)| of(n, s)).collect();
        (!all.is_empty() && self.roll(4) == 0).then(|| all.swap_remove(self.roll(all.len() as u64) as usize))
    }

    /// Shares another term, and says how the question defines it.
    fn share(&mut self) -> String {
        let name = self.shared.len();
        let (sort, text, one) = match self.roll(5) {
            0 => {
                let of = Array::random(self, 2, false);
                ("(Array (_ BitVec 2) (_ BitVec 2))".to_owned(), of.text(), Shared::Array(of))
            }
            1 => {
                let of = Truth::random(self, 2, false);
                ("Bool".to_owned(), of.text(), Shared::Truth(of))
            }
            width => {
                let of = Word::random(self, width as u32, 2, false);
                (format!("(_ BitVec {width})"), of.text(), Shared::Word(of))
            }
        };
        self.shared.push(one);
        format!("(define-fun d{name} () {sort} {text})\n")
    }
}

const WIDTHS: [u32; 4] = [2, 3, 4, 2];
/// The place of the word that a quantifier binds, beside those of [`WIDTHS`].
const BOUND: usize = 4;
const ORDERS: [&str; 10] = ["=", "distinct", "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge"];
const SUMS: [&str; 13] = ["bvadd", "bvsub", "bvmul", "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvand", "bvor", "bvxor", "bvshl", "bvlshr", "bvashr"];

/// What each name stands for: the words, then the array in two bits for each place.
struct Values([u64; 5], u64);

const fn mask(width: u32) -> u64 {
    (1 << width) - 1
}

const fn signed(value: u64, width: u32) -> i64 {
    ((value << (64 - width)) as i64) >> (64 - width)
}

impl Word {
    /// A word of `width` bits. Half of the constants are the least or the greatest, which most rules are about.
    fn random(dice: &mut Asking, width: u32, deep: u32, bound: bool) -> Word {
        let vars: Vec<usize> = (0..WIDTHS.len()).filter(|v| WIDTHS[*v] == width).chain((bound && width == 2).then_some(BOUND)).collect();
        let next = deep.saturating_sub(1);
        let named = |n: usize, s: &Shared| match s {
            Shared::Word(w) if w.width() == width => Some(Word::Named(n, Box::new(w.clone()))),
            _ => None,
        };
        if let Some(word) = dice.named(named) {
            return word;
        }
        match dice.roll(if deep > 0 { 17 } else { 3 }) {
            0 | 1 if !vars.is_empty() => Word::Var(vars[dice.roll(vars.len() as u64) as usize]),
            0..=2 => Word::Lit(if dice.roll(2) == 0 { mask(width) * dice.roll(2) } else { dice.roll(1 << width) }, width),
            3 => Word::Of(["bvnot", "bvneg"][dice.roll(2) as usize], vec![Word::random(dice, width, next, bound)], width),
            4 if width == 4 => Word::Of("concat", vec![Word::random(dice, 2, next, bound), Word::random(dice, 2, next, bound)], 4),
            4 | 5 if width < 4 => {
                let low = dice.roll(u64::from(5 - width)) as u32;
                Word::Extract(low + width - 1, low, Box::new(Word::random(dice, 4, next, bound)))
            }
            4..=6 if width > 2 => Word::Extend(["zero_extend", "sign_extend"][dice.roll(2) as usize], width - 2, Box::new(Word::random(dice, 2, next, bound))),
            6 | 7 | 14..=16 if width == 2 => Word::Read(Box::new(Array::random(dice, next, bound)), Box::new(Word::random(dice, 2, next, bound))),
            8 | 9 => Word::If(Box::new(Truth::random(dice, next, bound)), Box::new(Word::random(dice, width, next, bound)), Box::new(Word::random(dice, width, next, bound))),
            _ => Word::Of(SUMS[dice.roll(SUMS.len() as u64) as usize], vec![Word::random(dice, width, next, bound), Word::random(dice, width, next, bound)], width),
        }
    }

    fn text(&self) -> String {
        match self {
            Word::Var(BOUND) => "q".to_owned(),
            Word::Var(v) => format!("v{v}"),
            Word::Lit(n, width) => format!("(_ bv{n} {width})"),
            Word::Of(op, of, _) => format!("({op} {})", of.iter().map(Word::text).collect::<Vec<_>>().join(" ")),
            Word::Extract(high, low, of) => format!("((_ extract {high} {low}) {})", of.text()),
            Word::Extend(op, by, of) => format!("((_ {op} {by}) {})", of.text()),
            Word::Read(array, at) => format!("(select {} {})", array.text(), at.text()),
            Word::Named(n, _) => format!("d{n}"),
            Word::If(c, a, b) => format!("(ite {} {} {})", c.text(), a.text(), b.text()),
        }
    }

    fn width(&self) -> u32 {
        match self {
            Word::Var(BOUND) | Word::Read(..) => 2,
            Word::Var(v) => WIDTHS[*v],
            Word::Lit(_, width) | Word::Of(_, _, width) => *width,
            Word::Extract(high, low, _) => high - low + 1,
            Word::Extend(_, by, of) => by + of.width(),
            Word::If(_, of, _) | Word::Named(_, of) => of.width(),
        }
    }

    fn value(&self, env: &mut Values) -> u64 {
        let width = self.width();
        let value = match self {
            Word::Var(v) => env.0[*v],
            Word::Lit(n, _) => *n,
            Word::Of(op, of, _) => {
                let all: Vec<u64> = of.iter().map(|w| w.value(env)).collect();
                let (a, b) = (all[0], *all.last().unwrap());
                let (x, y) = (signed(a, width), signed(b, width));
                match *op {
                    "bvnot" => !a,
                    "bvneg" => a.wrapping_neg(),
                    "concat" => a << 2 | b,
                    "bvadd" => a + b,
                    "bvsub" => a.wrapping_sub(b),
                    "bvmul" => a * b,
                    "bvudiv" => a.checked_div(b).unwrap_or(u64::MAX),
                    "bvurem" => a.checked_rem(b).unwrap_or(a),
                    "bvsdiv" => x.checked_div(y).unwrap_or(if x < 0 { 1 } else { -1 }) as u64,
                    "bvsrem" => x.checked_rem(y).unwrap_or(x) as u64,
                    "bvand" => a & b,
                    "bvor" => a | b,
                    "bvxor" => a ^ b,
                    "bvshl" => a << b,
                    "bvlshr" => a >> b,
                    "bvashr" => (x >> b) as u64,
                    op => unreachable!("{op}"),
                }
            }
            Word::Extract(_, low, of) => of.value(env) >> low,
            Word::Extend("sign_extend", _, of) => signed(of.value(env), of.width()) as u64,
            Word::Extend(_, _, of) => of.value(env),
            Word::Read(array, at) => array.value(env) >> (2 * at.value(env)),
            Word::Named(_, of) => of.value(env),
            Word::If(c, a, b) => if c.value(env) { a.value(env) } else { b.value(env) },
        };
        value & mask(width)
    }
}

impl Array {
    fn random(dice: &mut Asking, deep: u32, bound: bool) -> Array {
        let next = deep.saturating_sub(1);
        if let Some(array) = dice.named(|n, s| if let Shared::Array(a) = s { Some(Array::Named(n, Box::new(a.clone()))) } else { None }) {
            return array;
        }
        match dice.roll(if deep > 0 { 5 } else { 1 }) {
            0 | 1 => Array::Var,
            2 => Array::If(Box::new(Truth::random(dice, next, bound)), Box::new(Array::random(dice, next, bound)), Box::new(Array::random(dice, next, bound))),
            _ => Array::Store(Box::new(Array::random(dice, next, bound)), Box::new(Word::random(dice, 2, next, bound)), Box::new(Word::random(dice, 2, next, bound))),
        }
    }

    fn text(&self) -> String {
        match self {
            Array::Var => "a".to_owned(),
            Array::Store(of, at, to) => format!("(store {} {} {})", of.text(), at.text(), to.text()),
            Array::Named(n, _) => format!("d{n}"),
            Array::If(c, a, b) => format!("(ite {} {} {})", c.text(), a.text(), b.text()),
        }
    }

    fn value(&self, env: &mut Values) -> u64 {
        match self {
            Array::Var => env.1,
            Array::Store(of, at, to) => {
                let (all, place, new) = (of.value(env), 2 * at.value(env), to.value(env));
                all & !(3 << place) | new << place
            }
            Array::Named(_, of) => of.value(env),
            Array::If(c, a, b) => if c.value(env) { a.value(env) } else { b.value(env) },
        }
    }
}

impl Truth {
    fn random(dice: &mut Asking, deep: u32, bound: bool) -> Truth {
        let next = deep.saturating_sub(1);
        if let Some(truth) = dice.named(|n, s| if let Shared::Truth(t) = s { Some(Truth::Named(n, Box::new(t.clone()))) } else { None }) {
            return truth;
        }
        match dice.roll(if deep > 0 { 12 } else { 6 }) {
            0..=5 => {
                let width = 2 + dice.roll(3) as u32;
                let deep = deep * u32::from(dice.roll(3) > 0);
                Truth::Of(ORDERS[dice.roll(10) as usize], Word::random(dice, width, deep, bound), Word::random(dice, width, deep, bound))
            }
            6 => Truth::Same(Array::random(dice, deep, bound), Array::random(dice, deep, bound)),
            7 => Truth::Join("not", vec![Truth::random(dice, next, bound)]),
            8 if !bound && dice.roll(4) == 0 => Truth::Every(dice.roll(2) == 0, Box::new(Truth::random(dice, next, true))),
            n => Truth::Join(["and", "or", "=>", "xor"][n as usize % 4], vec![Truth::random(dice, next, bound), Truth::random(dice, next, bound)]),
        }
    }

    fn text(&self) -> String {
        match self {
            Truth::Of(op, a, b) => format!("({op} {} {})", a.text(), b.text()),
            Truth::Same(a, b) => format!("(= {} {})", a.text(), b.text()),
            Truth::Join(op, of) => format!("({op} {})", of.iter().map(Truth::text).collect::<Vec<_>>().join(" ")),
            Truth::Named(n, _) => format!("d{n}"),
            Truth::Every(all, of) => format!("({} ((q (_ BitVec 2))) {})", if *all { "forall" } else { "exists" }, of.text()),
        }
    }

    fn value(&self, env: &mut Values) -> bool {
        match self {
            Truth::Of(op, a, b) => {
                let width = a.width();
                let (a, b) = (a.value(env), b.value(env));
                let (x, y) = (signed(a, width), signed(b, width));
                match *op {
                    "=" => a == b,
                    "distinct" => a != b,
                    "bvult" => a < b,
                    "bvule" => a <= b,
                    "bvugt" => a > b,
                    "bvuge" => a >= b,
                    "bvslt" => x < y,
                    "bvsle" => x <= y,
                    "bvsgt" => x > y,
                    "bvsge" => x >= y,
                    op => unreachable!("{op}"),
                }
            }
            Truth::Same(a, b) => a.value(env) == b.value(env),
            Truth::Join(op, of) => {
                let (a, b) = (of[0].value(env), of[of.len() - 1].value(env));
                match *op {
                    "not" => !a,
                    "and" => a && b,
                    "or" => a || b,
                    "=>" => !a || b,
                    _ => a != b,
                }
            }
            Truth::Named(_, of) => of.value(env),
            Truth::Every(all, of) => (0..4).all(|q| {
                env.0[BOUND] = q;
                of.value(env) == *all
            }) == *all,
        }
    }
}

/// Whether some values satisfy `all`, of which `text` says each name that they use.
fn some_values_satisfy(all: &[&Truth], text: &str) -> bool {
    let used = WIDTHS.iter().enumerate().map(|(v, w)| if text.contains(&format!("v{v}")) { *w } else { 0 }).collect::<Vec<_>>();
    let places = if text.contains(" a ") || text.contains(" a)") { 8 } else { 0 };
    (0..1u64 << (used.iter().sum::<u32>() + places)).any(|mut n| {
        let mut env = Values([0; 5], n & mask(places));
        n >>= places;
        for (v, width) in used.iter().enumerate() {
            env.0[v] = n & mask(*width);
            n >>= width;
        }
        all.iter().all(|t| t.value(&mut env))
    })
}

/// The ways in which a proof puts a question.
const WAYS: [&str; 9] = [
    "(check-sat)",
    "(check-sat-using smt)",
    "(check-sat-using (then simplify propagate-values solve-eqs smt))",
    "(check-sat-using (then simplify propagate-values solve-eqs elim-uncnstr simplify smt))",
    "(check-sat-using (then simplify propagate-values solve-eqs (repeat (then split-clause simplify propagate-values solve-eqs) 4) smt))",
    "(check-sat-using (then (using-params simplify :expand_select_store true :expand_select_ite true) smt))",
    "(check-sat-using (then (using-params simplify :expand_select_store true :expand_select_ite true) propagate-values solve-eqs (using-params simplify :expand_select_store true :expand_select_ite true) bit-blast sat))",
    "(check-sat-using (then simplify propagate-values bit-blast sat))",
    "(check-sat-using (then simplify propagate-values solve-eqs elim-uncnstr simplify bit-blast sat))",
];

/// Whether the hypotheses have names, which keeps them apart, and whether some are said in a scope.
const MANNERS: [[bool; 2]; 4] = [[true, false], [true, true], [false, false], [false, true]];

/// What the solver says of words and arrays, however it is asked, is what trying every value says, and so is that an
/// `unsat` follows from the hypotheses that it names.
#[test]
fn words_are_what_trying_them_all_says() {
    let setting = |name: &str, default: u64| std::env::var(name).map_or(default, |v| v.parse().unwrap());
    let (count, seed) = (setting("DANGER_SOUNDNESS_BITS", 1200), setting("DANGER_SOUNDNESS_SEED", 4000));
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get() as u64).min(4);
    let tallies: Vec<[usize; 3]> = std::thread::scope(|scope| {
        let all: Vec<_> = (0..workers)
            .map(|w| scope.spawn(move || {
                let mut tally = [0; 3];
                for n in (w..count).step_by(workers as usize) {
                    words_agree(seed + n, &mut tally);
                }
                tally
            }))
            .collect();
        all.into_iter().map(|t| t.join().unwrap()).collect()
    });
    let [sat, unsat, unknown] = [0, 1, 2].map(|k| tallies.iter().map(|t| t[k]).sum::<usize>());
    assert!(sat * 5 > unsat && unsat * 5 > sat && unknown * 5 < sat + unsat, "too few to mean anything: {sat} sat, {unsat} unsat, {unknown} unknown");
}

/// A quantifier has a side in each: below a name, `=`, `xor`, `distinct` or `ite` it counts both as it is and negated.
#[test]
fn a_quantifier_counts_below_every_connective() {
    let never = "(forall ((q Bool)) q)";
    let always = "(exists ((q Int)) (= q 3))";
    for (text, says) in [
        (format!("(define-fun d () Bool {never})(assert d)"), "unsat"),
        (format!("(define-fun d () Bool {never})(define-fun e () Bool (not d))(assert (not e))"), "unsat"),
        (format!("(define-fun d () Bool {never})(assert (not d))"), "sat"),
        (format!("(assert (= p {never}))(assert p)"), "unsat"),
        (format!("(assert (= p r {always}))(assert (not r))"), "unsat"),
        (format!("(assert (xor p {never}))(assert (not p))"), "unsat"),
        (format!("(assert (distinct p {always}))(assert p)"), "unsat"),
        (format!("(assert (distinct p r {always}))"), "unsat"),
        (format!("(assert (ite {never} p (not p)))(assert p)"), "unsat"),
        (format!("(assert (ite {always} p r))(assert p)"), "sat"),
        ("(assert (= p (forall ((q Int)) (= (f q) 1))))(assert p)(assert (= (f 3) 2))".to_owned(), "unsat"),
    ] {
        let out = run_z3_dg(&format!("(declare-const p Bool)(declare-const r Bool)(declare-fun f (Int) Int){text}(check-sat)"));
        assert_eq!(out.trim(), says, "{text}");
    }
    // Inside of a value it is a case too.
    for (wants, says) in [(1, "unsat"), (2, "sat")] {
        let inside = format!("(declare-const x Int)(assert (= x (ite {never} 1 2)))(assert (= x {wants}))(check-sat)");
        assert_eq!(run_z3_dg(&inside).trim(), says, "{wants}");
    }
    // Where the solver cannot look at a quantifier, it may not know, and may not say `sat`.
    let hidden = "(declare-const x Int)(assert (= x (ite (forall ((q Int)) (= q 3)) 1 2)))(assert (= x 1))(check-sat)";
    assert_ne!(run_z3_dg(hidden).trim(), "sat");
}

/// Asks one question in every way. Most are small, where a fault in one rule shows, and the others large, where many
/// rules meet.
fn words_agree(seed: u64, tally: &mut [usize; 3]) {
    let mut dice = Asking { dice: Asked((seed << 20) | 0xb175), shared: Vec::new() };
    for _ in 0..8 {
        dice.roll(2);
    }
    let shared: String = (0..dice.roll(5)).map(|_| dice.share()).collect();
    let (most, deep) = if seed.is_multiple_of(8) { (9, 3) } else { (4, 1 + dice.roll(2) as u32) };
    let all: Vec<Truth> = (0..2 + dice.roll(most - 1)).map(|_| Truth::random(&mut dice, deep, false)).collect();
    let text = all.iter().map(Truth::text).chain([shared.clone()]).collect::<String>();
    let holds = some_values_satisfy(&all.iter().collect::<Vec<_>>(), &text);
    let names: String = WIDTHS.iter().enumerate().map(|(v, w)| format!("(declare-const v{v} (_ BitVec {w}))\n")).collect::<String>() + "(declare-const a (Array (_ BitVec 2) (_ BitVec 2)))\n" + &shared;
    let named: Vec<String> = all.iter().enumerate().map(|(n, t)| format!("(assert (! {} :named h{n}))\n", t.text())).collect();
    let plain: Vec<String> = all.iter().map(|t| format!("(assert {})\n", t.text())).collect();
    let early = dice.roll(named.len() as u64 + 1) as usize;
    let mut script = String::new();
    for [names_them, scoped] in MANNERS {
        for way in WAYS {
            let (before, after) = if names_them { &named } else { &plain }.split_at(if scoped { early } else { 0 });
            let [push, pop] = if scoped { ["(push)\n", "(pop)\n"] } else { ["", ""] };
            let [option, core] = if names_them { ["(set-option :produce-unsat-cores true)\n", "(get-unsat-core)\n"] } else { ["", ""] };
            script += &format!("(reset)\n{option}{names}{}{push}{}(echo \"?\")\n{way}\n{core}{pop}", before.concat(), after.concat());
        }
    }
    let out = run_z3_dg(&script);
    let said: Vec<&str> = out.split('?').skip(1).collect();
    assert_eq!(said.len(), MANNERS.len() * WAYS.len(), "{out}");
    let mut cores = BTreeMap::new();
    for (n, said) in said.iter().enumerate() {
        let [names_them, scoped] = MANNERS[n / WAYS.len()];
        let question = || format!("question {seed}, {}{}:\n{names}{}", WAYS[n % WAYS.len()], if scoped { " in a scope" } else { "" }, if names_them { &named } else { &plain }.concat());
        match said.trim_matches(['"', '\n']).lines().next().unwrap_or_default() {
            "sat" => {
                assert!(holds, "`sat`, yet no values do for {}", question());
                tally[0] += 1;
            }
            "unsat" => {
                assert!(!holds, "`unsat`, yet some values do for {}", question());
                tally[1] += 1;
                if !names_them {
                    continue;
                }
                let core = said.lines().find(|l| l.starts_with('(')).unwrap_or_else(|| panic!("no core for {}", question()));
                let few: BTreeSet<usize> = core.trim_matches(['(', ')']).split_whitespace().map(|h| h[1..].parse().unwrap()).collect();
                let enough = *cores.entry(few).or_insert_with_key(|few| !some_values_satisfy(&few.iter().map(|n| &all[*n]).collect::<Vec<_>>(), &text));
                assert!(enough, "{core} is not enough for {}", question());
            }
            "unknown" => tally[2] += 1,
            other => panic!("`{other}` for {}", question()),
        }
    }
}

#[test]
fn bnb_handles_user_vars_named_double_underscore_s() {
    let unsat_q = "(set-logic QF_LIA)\n\
(declare-const __s Int)\n\
(declare-const y Int)\n\
(assert (>= (+ (* 3 __s) (* 2 y)) 1))\n\
(assert (<= (+ (* 3 __s) (* 2 y)) 2))\n\
(assert (>= (- (* 3 __s) (* 2 y)) 1))\n\
(assert (<= (- (* 3 __s) (* 2 y)) 2))\n\
(check-sat)\n";
    let out = run_z3_dg(unsat_q);
    assert_eq!(out.trim(), "unsat", "{out}");

    let sat_q = "(set-logic QF_LIA)\n\
(declare-const __s Int)\n\
(declare-const y Int)\n\
(assert (>= (+ (* 3 __s) (* 2 y)) 3))\n\
(assert (<= (+ (* 3 __s) (* 2 y)) 4))\n\
(assert (>= (- (* 3 __s) (* 2 y)) 2))\n\
(assert (<= (- (* 3 __s) (* 2 y)) 3))\n\
(assert (= __s 1))\n\
(check-sat)\n";
    let out = run_z3_dg(sat_q);
    assert_eq!(out.trim(), "sat", "{out}");
}

#[test]
fn gomory_cut_disjunctive_sat_keeps_original_bound_reasons() {
    let mut s = String::from("(set-logic QF_LIA)\n(declare-const g Bool)\n");
    for i in 0..8 {
        s.push_str(&format!("(declare-const x{i} Int)\n"));
        s.push_str(&format!("(assert (=> (not g) (and (>= x{i} 0) (<= x{i} 1))))\n"));
    }
    s.push_str("(declare-const a Int)\n(declare-const b Int)\n");
    s.push_str("(assert (=> (not g) (and (>= (+ (* 3 a) (* 2 b)) 1) (<= (+ (* 3 a) (* 2 b)) 2) (>= (- (* 3 a) (* 2 b)) 1) (<= (- (* 3 a) (* 2 b)) 2) ");
    for i in 0..8 {
        s.push_str(&format!("(>= (+ (* 2 x{i}) a) 1) "));
    }
    s.push_str(")))\n");
    s.push_str("(assert (=> g (and (= a 5) (= b 0))))\n(check-sat)\n");
    let out = run_z3_dg(&s);
    assert_eq!(out.trim(), "sat", "{out}");
}
