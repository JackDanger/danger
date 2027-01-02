use std::path::Path;

use crate::ast::{Only, Verdict};
use crate::backend::{verdict_by_default, Backend, Build, Explore, Explorer, Machine, Target};
use crate::{lexer, model, native, parser, sema};

fn compile(source: &str) -> Result<(String, String), String> {
    compile_with(source, |_| crate::facts::Facts::default())
}

fn compile_with(source: &str, facts: fn(&crate::ast::Program) -> crate::facts::Facts) -> Result<(String, String), String> {
    let tokens = lexer::lex(source).map_err(|e| e.to_string())?;
    let program = parser::parse(tokens).map_err(|e| e.to_string())?;
    program.check_inlined().map_err(|e| e.to_string())?;
    let native_program = program.for_build(Only::Native);
    let (native_symbols, _) = sema::analyze(&native_program).map_err(|e| e.to_string())?;
    let mut model_program = program.for_build(Only::Model);
    let constraints = model_program.apply_model(None).map_err(|e| e.to_string())?;
    let (symbols, infos) = sema::analyze(&model_program).map_err(|e| e.to_string())?;
    let model_rs = model::generate(&model_program, &symbols, &infos, &constraints, "test").map_err(|e| e.to_string())?;
    Ok((native::standalone(&native_program, &native_symbols, &facts(&native_program), "test", false), model_rs))
}

fn compiles(source: &str) -> (String, String) {
    compile(source).unwrap_or_else(|e| panic!("the program should compile: {e}"))
}

fn rejected(source: &str) -> String {
    compile(source).expect_err("the program should be rejected")
}

fn rejected_with(source: &str, message: &str) {
    let error = rejected(source);
    assert!(error.contains(message), "expected `{message}` in: {error}");
}

#[test]
fn the_native_program_is_one_file_that_rustc_builds_with_no_crate_and_its_variants_as_features() {
    let (native_rs, _) = compiles(
        "variant loud;\nshared n: u64 = 0;\nproc p[i in 0..2] { let r: u64 = choose(0..u128::MAX) as u64; fetch n += 1 + r - r; }\n\
         proc q { let v = load n until |v| v == 2; if loud { log!(\"loud {v}\"); } else { log!(\"quiet {v}\"); } }",
    );
    let dir = std::env::temp_dir().join(format!("dangerc-standalone-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("test.rs");
    std::fs::write(&source, &native_rs).unwrap();
    for (variants, expected) in [(vec![], "quiet 2\n"), (vec!["loud".to_string()], "loud 2\n")] {
        let output = dir.join(format!("test{}", variants.len()));
        Build { source: &source, project_root: None, crate_name: "test", variants: &variants, backend: Backend::Rustc, target: Target::host(), release: false, draft: false, rustc: Path::new("rustc"), target_cpu: None, verdict: false, machine: Machine::AcquireRelease, auto_proof_facts: None, output: &output }
            .run()
            .unwrap();
        let run = std::process::Command::new(&output).output().unwrap();
        assert!(run.status.success());
        assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    }
}

#[test]
fn aarch64_rattle_supports_unproved_and_verdict() {
    let source = std::path::Path::new("unused.rs");
    for backend in [Backend::Rattle, Backend::RattleO3] {
        let unproved = Build { source, project_root: None, crate_name: "unused", variants: &[], backend, target: Target::Aarch64, release: false, draft: false, rustc: Path::new("rustc"), target_cpu: None, verdict: false, machine: Machine::AcquireRelease, auto_proof_facts: None, output: source };
        assert!(unproved.validate().is_ok());
        let proved = Build { source, project_root: None, crate_name: "unused", variants: &[], backend, target: Target::Aarch64, release: true, draft: false, rustc: Path::new("rustc"), target_cpu: None, verdict: true, machine: Machine::AcquireRelease, auto_proof_facts: None, output: source };
        assert!(proved.validate().is_ok());
    }
    let foreign = if Target::host() == Target::X86_64 { Target::Aarch64 } else { Target::X86_64 };
    let rustc = Build { source, project_root: None, crate_name: "unused", variants: &[], backend: Backend::Rustc, target: foreign, release: false, draft: false, rustc: Path::new("rustc"), target_cpu: None, verdict: false, machine: Machine::AcquireRelease, auto_proof_facts: None, output: source };
    assert!(rustc.run().unwrap_err().contains("builds for this machine only"));
    assert_eq!(Backend::parse("rattle-o3"), Ok(Backend::RattleO3));
    assert!(Backend::parse("gcc").is_err());
}

#[test]
fn a_release_build_for_x86_64_with_a_rattle_or_llvm_back_end_carries_a_verdict_and_rustc_gives_none() {
    for backend in [Backend::Rattle, Backend::RattleO3, Backend::Llvm] {
        assert!(verdict_by_default(backend, Target::X86_64, true));
        assert!(!verdict_by_default(backend, Target::X86_64, false));
    }
    assert!(!verdict_by_default(Backend::Llvm, Target::Aarch64, true));
    assert!(!verdict_by_default(Backend::Rustc, Target::X86_64, true));
    let source = std::path::Path::new("unused.rs");
    let rustc = Build { source, project_root: None, crate_name: "unused", variants: &[], backend: Backend::Rustc, target: Target::host(), release: true, draft: false, rustc: Path::new("rustc"), target_cpu: None, verdict: true, machine: Machine::AcquireRelease, auto_proof_facts: None, output: source };
    assert!(rustc.run().unwrap_err().contains("rustc gives no verdict"));
}

#[test]
fn verdict_weak_machine_cli_provenance_and_cache_isolation_on_aarch64() {
    let dir = tempfile_dir("verdict-weak-aarch64");
    let src = dir.join("relaxed.rs");
    std::fs::write(&src, "fn main() {}\n").unwrap();
    let out = dir.join("relaxed");

    // Both `--machine weak` and `--memory-model weak` parse into `Machine::Weak`.
    for flag in ["--machine", "--memory-model"] {
        let inv = crate::parse_args_from(
            [
                "build",
                &src.display().to_string(),
                "--backend",
                "llvm",
                "--target",
                "aarch64",
                "--verdict",
                flag,
                "weak",
            ]
            .into_iter()
            .map(String::from),
        )
        .unwrap();
        assert_eq!(inv.verdict, Some(true));
        assert_eq!(inv.target, Some(Target::Aarch64));
        assert_eq!(inv.machine, Some(Machine::Weak));
    }

    // Weak requires LLVM; non-LLVM backends reject it.
    for bad in [Backend::Rattle, Backend::RattleO3, Backend::Rustc] {
        let b = Build {
            source: &src,
            project_root: None,
            crate_name: "relaxed",
            variants: &[],
            backend: bad,
            target: Target::host(),
            release: false,
            draft: false,
            rustc: Path::new("rustc"),
            target_cpu: None,
            verdict: false,
            machine: Machine::Weak,
            auto_proof_facts: None,
            output: &out,
        };
        assert!(b.validate().unwrap_err().contains("--machine weak requires --backend llvm"));
    }

    // Build script forwards `--machine weak`, records `machine=weak` in provenance,
    // and separates weak and acquire-release verdict cache keys/dirs.
    let weak_build = Build {
        source: &src,
        project_root: None,
        crate_name: "relaxed",
        variants: &[],
        backend: Backend::Llvm,
        target: Target::Aarch64,
        release: true,
        draft: false,
        rustc: Path::new("rustc"),
        target_cpu: None,
        verdict: true,
        machine: Machine::Weak,
        auto_proof_facts: None,
        output: &out,
    };
    let acqrel_build = Build {
        machine: Machine::AcquireRelease,
        ..weak_build
    };
    let weak_script = weak_build.remote_script_for_test("2021", false).unwrap();
    let acqrel_script = acqrel_build.remote_script_for_test("2021", false).unwrap();

    let weak_cmd = weak_script.lines().last().unwrap();
    let acqrel_cmd = acqrel_script.lines().last().unwrap();
    assert!(
        weak_cmd.contains("rattle-verdict.sh\" --crate-name relaxed --llvm --target aarch64 --machine weak --release"),
        "expected weak verdict invocation, got:\n{weak_cmd}"
    );
    assert!(
        !acqrel_cmd.contains("--machine weak"),
        "acquire-release build must not pass --machine weak, got:\n{acqrel_cmd}"
    );
    assert!(weak_script.contains("relaxed-llvm-aarch64-release-weak-verdict"));
    assert!(acqrel_script.contains("relaxed-llvm-aarch64-release-verdict"));
    assert!(weak_script.contains("echo \"machine=$machine\""));
    assert!(weak_script.contains("[ \"$machine\" = acquire-release ] || record=$record-$machine"));
    assert!(weak_script.contains("[ \"$machine\" = acquire-release ] || machine_args=(--machine \"$machine\")"));

    // Distinct provenance tags & cache suffixes; AArch64 post-link contract for weak allows
    // acquire-only RMWs while keeping W^X/trap/sysreg invariants.
    assert_eq!(Machine::Weak.provenance_tag(), "machine=weak");
    assert_eq!(Machine::AcquireRelease.provenance_tag(), "machine=acquire-release");
    assert_ne!(Machine::Weak.cache_suffix(), Machine::AcquireRelease.cache_suffix());
    let weak_contract = crate::arm64_validate::OrderingContract::verified_weak();
    let default_contract = crate::arm64_validate::OrderingContract::verified_default();
    assert!(!weak_contract.forbid_relaxed_rmw);
    assert!(default_contract.forbid_relaxed_rmw);
    assert!(weak_contract.forbid_wx_segments && weak_contract.forbid_traps && weak_contract.forbid_privileged_sysregs);

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn rattle_files_and_crate_dirs_are_accepted_and_reject_rustc() {
    let dir = tempfile_dir("rattle-cli");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("src").join("main.rt"), "fn main() {}\n").unwrap();

    // Directory with src/main.rt is detected as a Rattle crate.
    let inv_dir = crate::parse_args_from(["build", &dir.display().to_string()].into_iter().map(String::from)).unwrap();
    let direct_dir = crate::direct_source_of(&inv_dir.file).unwrap();
    assert!(direct_dir.is_rattle);
    assert!(direct_dir.project_root.is_some());
    assert!(direct_dir.source.ends_with("src/main.rt"));

    // Direct .rt file under src/ detects the crate root and rejects --backend rustc.
    let main_rt = dir.join("src").join("main.rt");
    let inv_rustc = crate::parse_args_from(
        ["build", &main_rt.display().to_string(), "--backend", "rustc"].into_iter().map(String::from),
    )
    .unwrap();
    let direct_file = crate::direct_source_of(&inv_rustc.file).unwrap();
    let err = crate::drive_direct_source(&inv_rustc, direct_file).unwrap_err();
    assert!(err.contains("rustc cannot compile Rattle (.rt)"), "got: {err}");

    // Standalone .rs file is accepted by danger build.
    let hello_rs = dir.join("hello.rs");
    std::fs::write(&hello_rs, "fn main() {}\n").unwrap();
    let inv_rs = crate::parse_args_from(["build", &hello_rs.display().to_string()].into_iter().map(String::from)).unwrap();
    let direct_rs = crate::direct_source_of(&inv_rs.file).unwrap();
    assert!(!direct_rs.is_rattle);
    assert!(direct_rs.project_root.is_none());
    assert_eq!(direct_rs.crate_name, "hello");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn cargo_verdict_and_trust_deps_flags_are_validated() {
    let dir = tempfile_dir("cargo-verdict-flags");
    std::fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname = \"dummy\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    let manifest = dir.join("Cargo.toml");
    let inv = crate::parse_args_from(
        ["build", &manifest.display().to_string(), "--backend", "llvm", "--verdict", "--trust-deps"]
            .into_iter()
            .map(String::from),
    )
    .unwrap();
    assert_eq!(inv.verdict, Some(true));
    assert!(inv.trust_deps);

    let inv_only_trust = crate::parse_args_from(
        ["build", &manifest.display().to_string(), "--backend", "llvm", "--trust-deps"]
            .into_iter()
            .map(String::from),
    )
    .unwrap();
    let err = crate::drive_cargo(&inv_only_trust, manifest.clone()).unwrap_err();
    assert!(err.contains("--trust-deps applies only with --verdict"), "got: {err}");

    let inv_rustc_verdict = crate::parse_args_from(
        ["build", &manifest.display().to_string(), "--backend", "rustc", "--verdict"]
            .into_iter()
            .map(String::from),
    )
    .unwrap();
    let err = crate::drive_cargo(&inv_rustc_verdict, manifest).unwrap_err();
    assert!(err.contains("rustc gives no verdict"), "got: {err}");
    let _ = std::fs::remove_dir_all(&dir);
}

fn tempfile_dir(prefix: &str) -> std::path::PathBuf {
    let p = std::env::temp_dir().join(format!("danger-test-{prefix}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).unwrap();
    p
}

const MESSAGES: &str = "#[derive(Clone, Copy)]\nenum Msg { Ping, Pong }\n";
const LINEAR: &str = "enum Job { Run { id: u64 }, Stop }\n";

#[test]
fn a_shared_atomic_read_outside_an_atomic_operation_is_rejected() {
    rejected_with("shared x: u64 = 0;\nproc p { let y: u64 = x + 1; }", "shared `x` is used outside an atomic operation");
}

#[test]
fn shared_state_that_is_neither_atomic_nor_locked_is_rejected() {
    rejected_with("shared v: Vec<u64> = Vec::new();\nproc p { }", "shared state must be an atomic");
}

#[test]
fn mutex_data_is_only_reachable_through_a_named_guard() {
    rejected_with("shared m: Mutex<u64> = 0;\nproc p { let y: u64 = *m; }", "protected by its lock");
    rejected_with("shared m: Mutex<u64> = 0;\nproc p { lock m { } }", "v3 names the guard");
    compiles("shared m: Mutex<u64> = 0;\nproc p { lock g = m { *g += 1; } }");
}

#[test]
fn aux_state_may_not_flow_into_real_code() {
    rejected_with("aux g: u64 = 0;\nproc p { let y: u64 = g; }", "aux `g` is used by real code");
}

#[test]
fn aux_code_may_not_assign_real_variables() {
    rejected_with("shared x: u64 = 0;\nproc p { let mut y = load x; aux { y = 3; } }", "aux code assigns real variable `y`");
}

#[test]
fn a_local_living_across_an_interleaving_point_needs_a_type_only_when_it_cannot_be_inferred() {
    rejected_with("shared x: u64 = 0;\nproc p { let y = 1; store x = y; }", "`let y` needs a type");
    compiles("shared x: u64 = 0;\nproc p { let y = load x; store x = y + 1; }");
    compiles("shared x: u64 = 0;\nproc p { let r = cas x: 0 => 1; store x = 2; if r.is_ok() { } }");
}

#[test]
fn leaving_a_lock_block_early_unlocks_it() {
    let (native_rs, model_rs) = compiles("shared m: Mutex<u64> = 0;\nproc p { loop { lock g = m { if *g > 0 { break; } *g += 1; } } }");
    assert_eq!(model_rs.matches("danger_rt::Pending::Unlock(0)").count(), 2, "the break and the block's end both unlock:\n{model_rs}");
    assert!(native_rs.contains("__g.m.lock().unwrap()"));
    assert!(!native_rs.contains("m__released"));
}

#[test]
fn one_nested_wait_keeps_notifications_on_every_writer_of_its_mutex() {
    let (rs, _) = compiles(
        "shared m: Mutex<u64> = 0; shared other: Mutex<u64> = 0;
         proc writer { lock g = m { *g += 1; } lock h = other { *h += 1; } }
         proc reader { if true { lock x = m until *x > 0 { } } }",
    );
    assert_eq!(rs.matches("native::lock(&__g.m, &__g.m__released").count(), 2);
    assert!(!rs.contains("other__released"));
}

#[test]
fn a_property_quantifier_over_a_param_bounded_proc_set_compiles() {
    // The loop variable indexes the set's locals Vec, so the range ends must cast to
    // usize even when they are params of another integer type (`0..BACKENDS, u64`).
    let (_, model_rs) = compiles(
        "param N: u64 = 2;\n shared flag: bool = false;\n proc w[i in 0..N] { label a; store flag = true; label b; }\n property leaves for i in 0..N: w[i].at(a) leads_to w[i].at(b);",
    );
    assert!(
        model_rs.contains("for i in (0) as usize..(N) as usize {"),
        "the property loop keeps the param range by casting both ends:\n{model_rs}"
    );
    #[allow(clippy::let_and_return)]
    let _ = model_rs;
}

#[test]
fn without_defer_take_the_head_before_testing_guards() {
    let (rs, _) = compiles(&format!(
        "{MESSAGES}proc p mailbox<Msg> {{ receive {{ Msg::Ping if false => {{ }} _ => {{ }} }} }}"
    ));
    assert!(rs.contains("receive(__me, |_| true, None)"));
    assert!(!rs.contains("peek(__m).clone()"));
}

#[test]
fn an_aux_array_starts_from_a_function_of_the_index_like_a_shared_one() {
    let (_, model_rs) = compiles("shared x: u64 = 0;\naux home: [u64; 3] = |k| k as u64;\nproc p { store x = 1; aux { home[0] = 7; } }");
    assert!(model_rs.contains("home: std::array::from_fn(|__k| (| k | k as u64)(__k))"), "{model_rs}");
}

#[test]
fn aux_code_is_erased_from_the_native_build_and_kept_in_the_model() {
    let (native_rs, model_rs) =
        compiles("shared x: u64 = 0;\naux seen: u64 = 0;\nproc p { store x = 1; aux { seen += 1; } aux let before = seen; }");
    assert!(!native_rs.contains("seen") && !native_rs.contains("before"), "native build mentions aux state:\n{native_rs}");
    assert!(model_rs.contains("seen") && model_rs.contains("before"), "model build lost aux state");
}

#[test]
fn every_atomic_operation_begins_a_step_and_local_code_joins_it() {
    let (_, model_rs) = compiles("shared x: u64 = 0;\nproc p { let a = load x; let b = a + 1; store x = b; }");
    let boundaries = model_rs.matches("if !__first { break 'run __Status::Ran; }").count();
    assert_eq!(boundaries, 3, "entry, load and store should each start a step:\n{model_rs}");
}

#[test]
fn operations_are_expressions_on_any_place() {
    let (native_rs, model_rs) = compiles("shared x: [u64; 2] = [0, 0];\nproc p { if load x[0] + load x[1] == 0 { store x[1] = load x[0] + 1; } }");
    assert!(native_rs.contains("__g.x[(0) as usize].load(std::sync::atomic::Ordering::SeqCst)"), "{native_rs}");
    assert_eq!(model_rs.matches("if !__first { break 'run __Status::Ran; }").count(), 5, "{model_rs}");
}

#[test]
fn an_operation_after_a_short_circuit_runs_only_when_the_left_allows_it() {
    let program = |body: &str| format!("shared x: u64 = 0;\nproc p {{ let b = true;\n{body}\n}}");
    let (native_rs, _) = compiles(&program("if b && load x == 0 { }"));
    let guard = native_rs.find("if __dg_sc_1 {").expect("the left side guards the load");
    assert!(native_rs[guard..].contains("__g.x.load(") && !native_rs[..guard].contains("let __dg_op"), "{native_rs}");
    let (native_rs, _) = compiles(&program("let c = b || load x == 0;"));
    assert!(native_rs.contains("if ! __dg_sc_1 {"), "{native_rs}");
    let (native_rs, _) = compiles(&program("let c = matches!(load x, 1 | 2) && b;"));
    assert!(!native_rs.contains("__dg_sc"), "an operation on the left needs no guard:\n{native_rs}");
}

#[test]
fn an_operation_a_closure_or_a_block_might_skip_is_refused_at_its_line() {
    let program = |body: &str| format!("shared x: u64 = 0;\nproc p {{ let b = true;\n{body}\n}}");
    rejected_with(&program("let v: Option<u64> = b.then(|| load x);"), "line 3: `load` sits inside a closure");
    rejected_with(&program("let v: u64 = if b { load x } else { 0 };"), "line 3: `load` sits inside braces");
    rejected_with(&program("let v: u64 = if b { 1 } else if load x == 1 { 2 } else { 3 };"), "line 3: `load` sits inside braces");
}

#[test]
fn model_only_and_native_only_items_go_to_their_own_build() {
    let (native_rs, model_rs) = compiles("#[model] const N: usize = 2;\n#[native] const N: usize = 64;\nproc p { }");
    assert!(native_rs.contains("const N : usize = 64"), "{native_rs}");
    assert!(model_rs.contains("const N : usize = 2"), "{model_rs}");
}

#[test]
fn a_model_block_sets_params_in_the_model_build_only() {
    let (native_rs, model_rs) = compiles("param N: usize = 64;\nmodel { N = 2; }\nproc p { }");
    assert!(native_rs.contains("pub const N: usize = 64;"), "{native_rs}");
    assert!(model_rs.contains("pub const N: usize = 2;"), "{model_rs}");
}

#[test]
fn a_model_constraint_reaches_the_checker() {
    let (_, model_rs) = compiles("shared x: u64 = 0;\nmodel { constraint x < 3; }\nproc p { loop { fetch x += 1; } }");
    assert!(model_rs.contains("constraint 0") && model_rs.contains("x < 3"), "{model_rs}");
}

#[test]
fn a_param_may_not_reach_a_const_or_a_type() {
    rejected_with("param N: usize = 4;\nconst M: usize = N * 2;\nproc p { }", "differs between builds");
    rejected_with("param N: usize = 4;\nfn f() -> [u64; N] { [0; N] }\nproc p { }", "is an array length in a type");
    rejected_with("param N: usize = 4;\nparam M: usize = N;\nproc p { }", "reads another param");
    compiles("param N: usize = 4;\nshared xs: [u64; N] = |k| k as u64;\nproc p { store xs[0] = 1; }");
}

#[test]
fn a_variant_is_a_bool_selected_per_build() {
    let (native_rs, model_rs) = compiles("variant fast;\nshared x: u64 = 0;\nproc p { if fast { store x = 1; } }\nexpect [fast] => pass;");
    assert!(native_rs.contains("pub const fast: bool = cfg!(feature = \"fast\");"), "{native_rs}");
    assert!(model_rs.contains("pub const fast: bool = cfg!(feature = \"fast\");"), "{model_rs}");
    rejected_with("proc p { }\nexpect [slowly] => pass;", "which is not a `variant`");
}

#[test]
fn v2_forms_are_rejected_with_their_v3_spelling() {
    rejected_with("shared x: u64 = 0;\nproc p { if cfg!(feature = \"bug\") { } }", "is a variant in v3");
    rejected_with("ghost g: u64 = 0;\nproc p { }", "`aux NAME: T = ..;`");
    rejected_with("shared x: u64 = 0;\nproc p { ghost { } }", "is `aux {` in v3");
    rejected_with(&format!("{MESSAGES}proc p mailbox<Msg> {{ send Msg::Ping to p; }}"), "is `send to TARGET: MESSAGE;` in v3");
    rejected_with("shared x: u64 = 0;\nproc p { let v = fetch_add x, 1; }", "fetch S +=");
    rejected_with("shared x: u64 = 0;\nproc p { }\nproperty q: x == 0 ~> x == 1;", "leads_to");
    rejected_with("proc p mailbox(lossy) { }", "names its message type");
}

#[test]
fn names_starting_with_two_underscores_are_reserved() {
    rejected_with("proc p { let __x = 1; }", "reserved for the compiler");
}

#[test]
fn cas_returns_a_result_and_emits_both_orderings() {
    let (native_rs, model_rs) = compiles(
        "shared x: u64 = 0;\nproc p { let a = cas@acqrel x: 0 => 1; let b = cas_weak@release/relaxed x: 1 => 2; aux { assert!(a.is_ok() || b.is_err()); } }",
    );
    assert!(
        native_rs.contains("compare_exchange(0, 1, std::sync::atomic::Ordering::AcqRel, std::sync::atomic::Ordering::Acquire)"),
        "one ordering implies the strongest failure ordering:\n{native_rs}"
    );
    assert!(native_rs.contains("compare_exchange_weak(1, 2, std::sync::atomic::Ordering::Release, std::sync::atomic::Ordering::Relaxed)"), "{native_rs}");
    assert!(model_rs.contains("Ok(__old)") && model_rs.contains("Err(__seen)"), "{model_rs}");
    assert!(model_rs.contains("__o.spurious = true"), "cas_weak may fail spuriously:\n{model_rs}");
}

#[test]
fn every_ordering_is_emitted_exactly() {
    let (native_rs, _) = compiles(
        "shared x: u64 = 0;\nproc p { store@relaxed x = 1; store@release x = 2; let a = load@acquire x; let b = swap@acqrel x = a; let c = load@seqcst x; store x = b + c; }",
    );
    for ordering in ["Relaxed", "Release", "Acquire", "AcqRel", "SeqCst"] {
        assert!(native_rs.contains(&format!("std::sync::atomic::Ordering::{ordering})")), "{ordering} missing:\n{native_rs}");
    }
}

#[test]
fn an_ordering_an_operation_cannot_have_is_rejected() {
    rejected_with("shared x: u64 = 0;\nproc p { let a = load@release x; }", "a load cannot be `@release`");
    rejected_with("shared x: u64 = 0;\nproc p { store@acquire x = 1; }", "a store cannot be `@acquire`");
    rejected_with("shared x: u64 = 0;\nproc p { let a = cas@seqcst/release x: 0 => 1; }", "a `cas` cannot fail with `@release`");
    rejected_with("shared x: u64 = 0;\nproc p { store@consume x = 1; }", "is not an ordering");
    rejected_with("shared x: u64 = 0;\nproc p { store@relaxed/relaxed x = 1; }", "only `cas` takes two orderings");
}

#[test]
fn fetch_add_and_sub_are_checked_for_overflow() {
    let (native_rs, model_rs) = compiles("shared x: u64 = 0;\nproc p { let a = fetch x += 1; let b = fetch x -= 1; let c = fetch x |= 4; aux { assert!(a + b + c > 0); } }");
    assert!(native_rs.contains("checked_add") && native_rs.contains("checked_sub"), "{native_rs}");
    assert!(native_rs.contains("fetch_or(4"), "{native_rs}");
    assert!(model_rs.contains("checked_add"), "{model_rs}");
}

#[test]
fn a_weak_ordering_turns_on_the_robustness_test_unless_the_location_is_havoc() {
    let (_, model_rs) = compiles("shared x: u64 = 0;\nproc p { store@relaxed x = 1; }");
    assert!(model_rs.contains("__hb.access") && model_rs.contains("fn weak_orderings() -> bool { true }"), "{model_rs}");
    let (_, model_rs) = compiles("#[model(havoc)]\nshared x: u64 = 0;\nproc p { store@relaxed x = 1; let v = load x; }");
    assert!(!model_rs.contains("__hb"), "a havoc location is not tracked:\n{model_rs}");
    assert!(model_rs.contains("__written"), "a havoc load returns any value ever written:\n{model_rs}");
    rejected_with("#[model(havoc)]\nshared m: Mutex<u64> = 0;\nproc p { }", "applies to atomics");
}

#[test]
fn a_message_no_arm_handles_is_a_failure_unless_deferred() {
    let source = format!("{MESSAGES}proc p daemon mailbox<Msg> {{ receive {{ Msg::Ping => {{ }} defer Msg::Pong; }} }}");
    let (native_rs, model_rs) = compiles(&source);
    assert!(model_rs.contains("no arm handles"), "{model_rs}");
    assert!(native_rs.contains("Msg :: Pong => false"), "a deferred message must stay queued natively:\n{native_rs}");
}

#[test]
fn sends_are_typed_by_the_receivers_mailbox() {
    let (native_rs, model_rs) = compiles(&format!("{MESSAGES}proc p mailbox<Msg> {{ send to p: Msg::Ping; send to me: Msg::Pong; }}"));
    for rs in [&native_rs, &model_rs] {
        assert!(rs.contains("fn __addressed<M: __Envelope>(to: danger_rt::Pid<M>, message: M)"), "{rs}");
        assert!(rs.contains("pub fn p() -> danger_rt::Pid<Msg>"), "{rs}");
    }
}

#[test]
fn receiving_or_sending_needs_a_mailbox() {
    rejected_with(&format!("{MESSAGES}proc p {{ receive {{ Msg::Ping => {{ }} }} }}"), "needs a mailbox");
    rejected_with(&format!("{MESSAGES}proc p mailbox<Msg> {{ send to q: Msg::Ping; }}\nproc q {{ }}"), "has no mailbox");
}

#[test]
fn a_reply_type_makes_from_a_pid_and_binds_its_senders() {
    let source = format!(
        "{MESSAGES}#[derive(Clone, Copy)]\nenum Ack {{ Done }}\nproc server daemon mailbox<Msg, reply Ack> {{ receive {{ Msg::Ping from c => {{ send to c: Ack::Done; }} Msg::Pong => {{ }} }} }}\nproc client mailbox<Ack> {{ send to server: Msg::Ping; receive {{ Ack::Done => {{ }} }} }}"
    );
    let (_, model_rs) = compiles(&source);
    assert!(model_rs.contains("let c: danger_rt::Pid<Ack> = danger_rt::Pid::new(__from);"), "{model_rs}");
    rejected_with(
        &format!("{MESSAGES}#[derive(Clone, Copy)]\nenum Ack {{ Done }}\nproc server daemon mailbox<Msg, reply Ack> {{ }}\nproc client mailbox<Msg> {{ send to server: Msg::Ping; }}"),
        "whose senders must receive its replies",
    );
}

#[test]
fn the_sender_of_a_message_in_an_unordered_mailbox_is_unknown() {
    rejected_with(&format!("{MESSAGES}proc p mailbox<Msg>(unordered) {{ receive {{ Msg::Ping from s => {{ }} }} }}"), "`from` needs the sender");
}

#[test]
fn a_lossy_mailbox_needs_a_droppable_message() {
    rejected_with(&format!("{LINEAR}proc p daemon mailbox<Job>(lossy) {{ }}"), "is linear: derive `Copy` or implement `Drop`");
    compiles(&format!("{MESSAGES}proc p daemon mailbox<Msg>(lossy) {{ }}"));
}

#[test]
fn an_arm_on_a_linear_message_may_not_discard_fields() {
    rejected_with(&format!("{LINEAR}proc p daemon mailbox<Job> {{ receive {{ Job::Run {{ .. }} => {{ }} Job::Stop => {{ }} }} }}"), "is linear");
    rejected_with(&format!("{LINEAR}proc p daemon mailbox<Job> {{ receive {{ Job::Run {{ id: _ }} => {{ }} Job::Stop => {{ }} }} }}"), "is linear");
    compiles(&format!("{LINEAR}proc p daemon mailbox<Job> {{ receive {{ Job::Run {{ id }} => {{ }} Job::Stop => {{ }} }} }}"));
}

#[test]
fn linear_messages_left_queued_are_reported_as_a_leak() {
    let (_, model_rs) = compiles(&format!("{LINEAR}{MESSAGES}proc p daemon mailbox<Job> {{ }}\nproc q mailbox<Msg> {{ send to p: Job::Stop; }}"));
    assert!(model_rs.contains("__Message::__0(_) => true, __Message::__1(_) => false"), "Job is linear and Msg is not:\n{model_rs}");
    assert!(model_rs.contains("fn leaked(s: &__State)"), "{model_rs}");
}

#[test]
fn nested_locks_must_descend_in_level() {
    let header = "shared a: Mutex<u64> level 2 = 0;\nshared b: Mutex<u64> level 1 = 0;\nshared c: Mutex<u64> = 0;\n";
    compiles(&format!("{header}proc p {{ lock x = a {{ lock y = b {{ *y += *x; }} }} }}"));
    rejected_with(&format!("{header}proc p {{ lock y = b {{ lock x = a {{ *y += *x; }} }} }}"), "a nested lock must have a strictly lower level");
    rejected_with(&format!("{header}proc p {{ lock x = a {{ lock z = c {{ *z += *x; }} }} }}"), "has no level, and is taken while holding");
    rejected_with(&format!("{header}proc p {{ lock x = a {{ lock y = a {{ }} }} }}"), "already locked here");
    rejected_with("shared x: u64 level 1 = 0;\nproc p { }", "only a `Mutex` or a `Semaphore` has a level");
}

#[test]
fn a_leveled_lock_is_not_held_across_a_blocking_step() {
    let header = format!("{MESSAGES}shared a: Mutex<u64> level 1 = 0;\nshared x: u64 = 0;\n");
    rejected_with(&format!("{header}proc p mailbox<Msg> {{ lock g = a {{ receive {{ Msg::Ping => {{ }} Msg::Pong => {{ }} }} }} }}"), "a leveled lock");
    rejected_with(&format!("{header}proc p {{ lock g = a {{ let v = load x until |v| v > 0; }} }}"), "a leveled lock");
}

/// An effect that may block, and the locks of a host: a mutex, an array, a semaphore.
const HOST: &str = "spec S3 { var n: u64 = 0; action put(k: u64 in 0..2u64) { n = n + 1; } action get(k: u64 in 0..2u64) { } }\neffect put(k: u64) by S3.put blocking;\neffect quick(k: u64) by S3.get;\n\
shared parts: [Mutex<u64>; 3] level 5 ascending = [0; 3];\nshared one: [Mutex<u64>; 3] level 6 = [0; 3];\nshared lanes: Semaphore level 3 = 2;\nshared state: Mutex<u64> level 1 = 0;\n";

#[test]
fn a_blocking_effect_is_not_called_under_a_leveled_lock_unless_the_lock_says_so() {
    rejected_with(&format!("{HOST}proc p {{ lock s = state {{ put(1); }} }}"), "the blocking effect `put` is called while holding the leveled lock `state`");
    rejected_with(&format!("{HOST}proc p {{ acquire lanes {{ put(1); }} }}"), "units of the semaphore `lanes`");
    // Through a function the process calls, too.
    rejected_with(&format!("{HOST}fn upload() {{ put(1); }}\nproc p {{ lock a = parts[0] {{ upload(); }} }}"), "while holding the leveled lock `parts`");
    // An effect that is not `blocking` is a step like any other, and no lock without a level is ruled.
    compiles(&format!("{HOST}proc p {{ lock s = state {{ quick(1); }} }}"));
    compiles(&format!("{HOST}shared free: Mutex<u64> = 0;\nproc p {{ lock f = free {{ put(1); }} }}"));
    // The exception names the effect and says why, and only that effect is let through.
    let across = "shared merge: Mutex<u64> level 9 held across put \"a merge uploads under it\" = 0;\n";
    compiles(&format!("{HOST}{across}proc p {{ lock m = merge {{ put(1); }} }}"));
    rejected_with(&format!("{HOST}{across}proc p {{ lock m = merge {{ lock s = state {{ put(1); }} }} }}"), "holding the leveled lock `state`");
    rejected_with(&format!("{HOST}shared m: Mutex<u64> level 9 held across put = 0;\nproc p {{ }}"), "ends with a string that says why");
    rejected_with(&format!("{HOST}shared m: Mutex<u64> level 9 held across nope \"x\" = 0;\nproc p {{ }}"), "no effect of that name");
    rejected_with(&format!("{HOST}shared m: Mutex<u64> level 9 held across quick \"x\" = 0;\nproc p {{ }}"), "which is not `blocking`");
    rejected_with(&format!("{HOST}shared m: Mutex<u64> held across put \"x\" = 0;\nproc p {{ }}"), "`held across` needs a level");
    // A call that waits stays banned under a leveled lock, exception or not: it could deadlock.
    let waits = "spec W { var n: u64 = 0; action go(k: u64 in 0..2u64) when n > 0 { } }\neffect wait_go(k: u64) by W.go waits blocking;\n\
shared m: Mutex<u64> level 9 held across wait_go \"x\" = 0;\n";
    rejected_with(&format!("{waits}proc p {{ lock g = m {{ wait_go(1); }} }}"), "waits while holding `m`");
}

#[test]
fn elements_of_an_ascending_array_nest_in_evidently_rising_index_order() {
    compiles(&format!("{HOST}proc p {{ let i: usize = 0; lock a = parts[i] {{ lock b = parts[i + 1] {{ *a += *b; }} }} }}"));
    compiles(&format!("{HOST}proc p {{ lock a = parts[0] {{ lock b = parts[2] {{ }} }} }}"));
    compiles(&format!("{HOST}proc p[k in 0..2] {{ let j: usize = 2; if k < j {{ lock a = parts[k] {{ lock b = parts[j] {{ }} }} }} }}"));
    compiles(&format!("{HOST}proc p {{ let i: usize = 0; let j: usize = 1; lock a = parts[i] {{ if j > i {{ lock b = parts[j] {{ }} }} }} }}"));
    let unordered = "is not evidently above the one held";
    rejected_with(&format!("{HOST}proc p {{ lock a = parts[2] {{ lock b = parts[1] {{ }} }} }}"), unordered);
    rejected_with(&format!("{HOST}proc p {{ let i: usize = 0; let j: usize = 2; lock a = parts[j] {{ lock b = parts[i] {{ }} }} }}"), unordered);
    // A changed index is no evidence: neither an assignment nor a new binding.
    rejected_with(&format!("{HOST}proc p {{ let mut i: usize = 0; lock a = parts[i] {{ i = 1; lock b = parts[i + 1] {{ }} }} }}"), unordered);
    rejected_with(&format!("{HOST}proc p {{ let i: usize = 0; lock a = parts[i] {{ let i: usize = 2; lock b = parts[i + 1] {{ }} }} }}"), unordered);
    rejected_with(&format!("{HOST}proc p {{ let mut i: usize = 0; let j: usize = 1; if i < j {{ i = 2; lock a = parts[i] {{ lock b = parts[j] {{ }} }} }} }}"), unordered);
    // A leveled array that is not `ascending` is held one element at a time.
    rejected_with(&format!("{HOST}proc p {{ lock a = one[0] {{ lock b = one[1] {{ }} }} }}"), "held one at a time");
    rejected_with("shared m: Mutex<u64> level 1 ascending = 0;\nproc p { }", "only an array of locks is `ascending`");
    rejected_with("shared ms: [Mutex<u64>; 2] ascending = [0; 2];\nproc p { }", "give the array a level first");
}

#[test]
fn a_semaphore_is_acquired_in_level_order_and_holds_its_units_for_the_block() {
    let (native_rs, model_rs) = compiles(&format!("{HOST}proc p {{ lock a = parts[0] {{ acquire lanes {{ lock s = state {{ *s += 1; }} }} }} }}\nproc q {{ acquire lanes(2) {{ }} }}\ninvariant free: *lanes <= 2;"));
    assert!(native_rs.contains("lanes") && model_rs.contains("lanes"), "{model_rs}");
    rejected_with(&format!("{HOST}proc p {{ lock s = state {{ acquire lanes {{ }} }} }}"), "`lanes` (level 3) is taken while holding `state` (level 1)");
    rejected_with(&format!("{HOST}proc p {{ acquire lanes(3) {{ }} }}"), "waits for more units than `lanes` has (2)");
    rejected_with(&format!("{HOST}proc p {{ acquire lanes {{ acquire lanes {{ }} }} }}"), "it would wait for itself");
    rejected_with(&format!("{HOST}proc p {{ lock g = lanes {{ }} }}"), "hold its units with `acquire lanes");
    rejected_with(&format!("{HOST}proc p {{ acquire state {{ }} }}"), "`state` is not a `Semaphore`");
    rejected_with(&format!("{HOST}proc p {{ loop {{ acquire lanes {{ break; }} }} }}"), "leaves the block that holds units of `lanes`");
    rejected_with(&format!("{HOST}proc p mailbox<u64> {{ acquire lanes {{ receive {{ _ => {{ }} }} }} }}"), "a leveled lock");
    rejected_with("shared lanes: [Semaphore; 2] level 1 = [1; 2];\nproc p { }", "");
    rejected_with("shared lanes: Semaphore = 0;\nproc p { }", "can never be acquired");
}

#[test]
fn total_code_takes_only_leveled_locks_and_handles_every_message() {
    let header = format!("{MESSAGES}shared c: Mutex<u64> = 0;\n");
    rejected_with(&format!("{header}#[total]\nproc p {{ lock g = c {{ }} }}"), "which has no level");
    rejected_with(&format!("{header}#[total]\nproc p mailbox<Msg> {{ receive {{ Msg::Ping => {{ }} }} }}"), "Pong");
    compiles(&format!("{header}#[total]\nproc p mailbox<Msg> {{ receive {{ Msg::Ping => {{ }} Msg::Pong => {{ }} }} }}"));
}

#[test]
fn start_wakes_a_dormant_process_once() {
    let (native_rs, model_rs) = compiles("proc w[k in 0..2] dormant { }\nproc boss { start w[1]; }");
    assert!(native_rs.contains("__gates.wait(__me);") && native_rs.contains("__gates.open(pid::w((1) as usize).index(), \"w\");"), "{native_rs}");
    assert!(model_rs.contains("was started twice"), "{model_rs}");
    rejected_with("proc w { }\nproc boss { start w; }", "only a `dormant` process is started");
    rejected_with("proc w[k in 0..2] dormant { }\nproc boss { start w; }", "member");
}

#[test]
fn handler_contracts_and_machine_laws_are_checked_in_the_model() {
    let source = format!(
        "{MESSAGES}machine m daemon mailbox<Msg> {{\n var n: u64 = 0;\n ghost bounded: {{ n ≤ 10 }};\n start state A {{\n  on Msg::Ping requires {{ n < 10 }} ensures grows {{ n.old < n.new }} => {{ n += 1; }}\n  on Msg::Pong => {{ }}\n }}\n}}"
    );
    let (native_rs, model_rs) = compiles(&source);
    assert!(model_rs.contains("grows") && model_rs.contains("bounded") && model_rs.contains("__old_n"), "{model_rs}");
    assert!(model_rs.contains("__old_n = Default::default();"), "a checked snapshot is forgotten, so it does not split states:\n{model_rs}");
    assert!(!native_rs.contains("__old_n"), "contracts are model-only:\n{native_rs}");
    rejected_with(&format!("{MESSAGES}machine m daemon mailbox<Msg> {{ var n: u64 = 0; start state A {{ on Msg::Ping requires {{ n.old < 1 }} => {{ }} }} }}"), "cannot read `.old`");
}

#[test]
fn a_loop_measure_must_decrease() {
    let (_, model_rs) = compiles("shared x: u64 = 0;\nproc p { let mut n: u64 = 3; while n > 0 invariant { n ≤ 3 } measure { n } { store x = n; n -= 1; } }");
    assert!(model_rs.contains("__dg_measure_"), "{model_rs}");
}

#[test]
fn eventually_always_is_a_persistence_property() {
    let (_, model_rs) = compiles("shared x: u64 = 0;\nproc p { store x = 1; }\nproperty settles: eventually always x == 1;");
    assert!(model_rs.contains("fn persistence()") && model_rs.contains("\"settles\""), "{model_rs}");
}

#[test]
fn fairness_items_name_procs() {
    let (_, model_rs) = compiles("shared x: u64 = 0;\nproc p { store x = 1; }\nfair strong p;");
    assert!(model_rs.contains("fn is_strong(pid: usize) -> bool {\n        if pid >= pid::base_p()"), "{model_rs}");
    rejected_with("proc p { }\nfair weak q;", "no proc or machine named `q`");
    rejected_with("#[environment] proc p { }", "an `#[environment]` `proc` is `unfair`");
}

#[test]
fn an_aligned_shared_item_gets_its_own_cache_line_natively() {
    let (native_rs, _) = compiles("#[align(64)]\nshared x: u64 = 0;\nproc p { store x = 1; }");
    assert!(native_rs.contains("#[repr(align(64))]") && native_rs.contains("__g.x.0.store"), "{native_rs}");
    rejected_with("#[align(48)]\nshared x: u64 = 0;\nproc p { }", "power of two");
}

#[test]
fn let_without_mut_is_immutable_natively() {
    let (native_rs, _) = compiles("shared x: u64 = 0;\nproc p { let a = load x; let mut b = a; b += 1; store x = b; }");
    assert!(native_rs.contains("let a = ") && native_rs.contains("let mut b = "), "{native_rs}");
}

#[test]
fn the_race_verdict_needs_unsafe_cells_the_prototype_lacks() {
    rejected_with("proc p { }\nexpect [] => race;", "`race` needs an `unsafe` cell");
}

#[test]
fn a_transition_may_not_read_process_state() {
    rejected_with("shared x: u64 = 0;\nproc p { store x = 1; }\ntransition t: p[0].done();", "may read only shared and aux state");
}

#[test]
fn forall_and_labels_are_sugar_for_iterators_and_label_methods() {
    let tokens = lexer::lex("forall n in node { !n.active } && w[0].at(cs)").unwrap();
    let rewritten = lexer::render(&crate::sugar::quantify(&tokens).unwrap());
    assert_eq!(rewritten, "( node ) . into_iter ( ) . all ( | n | { ! n . active } ) && w [ 0 ] . at_cs ( )");
}

#[test]
fn a_bare_label_reference_reaches_the_single_instance_of_an_unindexed_proc() {
    let source = "shared x: u64 = 0;\n\
        proc p { label started; label wrapped; }\n\
        invariant one_starts: p.at(started) || p.at(wrapped);";
    let (_, model) = compiles(source);
    assert!(
        model.contains("impl p_Labels for Vec<__pLocals>"),
        "the bare proc name must reach its single instance through the procs Vec:\n{model}"
    );
}

#[test]
fn clause_symbols_become_rust_operators() {
    let tokens = lexer::lex("a ≤ b ∧ ¬c ⇒ x.old ≠ x.new").unwrap();
    let mut olds = Vec::new();
    let rewritten = lexer::render(&crate::sugar::clause_expr(&tokens, &mut olds).unwrap());
    assert_eq!(rewritten, "! ( a <= b && ! c ) || ( __old_x != x )");
    assert_eq!(olds, ["x"]);
}

#[test]
fn goto_must_end_its_block() {
    rejected_with(
        &format!("{MESSAGES}machine m daemon mailbox<Msg> {{ start state A {{ on Msg::Ping => {{ goto B; send to m: Msg::Pong; }} }} state B {{ }} }}"),
        "must be the last statement",
    );
}

#[test]
fn a_machine_needs_a_start_state() {
    rejected_with(&format!("{MESSAGES}machine m mailbox<Msg> {{ state A {{ on Msg::Ping => {{ }} }} }}"), "needs a `start state`");
}

#[test]
fn a_refinement_maps_every_spec_variable() {
    rejected_with(
        "aux g: u64 = 0;\nproc p { }\nspec S { var a: u64 = 0; var b: u64 = 0; action go() { a += 1; } }\nrefines S { a: g }",
        "must map `b`",
    );
}

#[test]
fn a_waiting_load_names_its_value() {
    rejected_with("shared x: u64 = 0;\nproc p { load x until x > 0; }", "names the loaded value");
}

#[test]
fn the_panic_setting_opens_the_file_and_may_panic_needs_it() {
    let tokens = crate::lexer::lex("#![panic(unwind)]\n#[may_panic]\nproc p { }\nexpect [] => barrier;").unwrap();
    let program = crate::parser::parse(tokens).unwrap();
    assert!(program.unwinds);
    assert!(program.procs[0].may_panic);
    assert_eq!(program.expectations[0].verdict, crate::ast::Verdict::Barrier);
    rejected_with("#[may_panic]\nproc p { }", "needs `#![panic(unwind)]`");
    rejected_with("#![panic(unwind)]\n#[total]\n#[may_panic]\nproc p { }", "takes no `#[may_panic]`");
    rejected_with("#![panic(sometimes)]\nproc p { }", "the panic setting is");
}

#[test]
fn panicked_reads_as_a_method_of_the_process() {
    let tokens = lexer::lex("panicked(worker[i + 1]) || !panicked(p)").unwrap();
    let rewritten = lexer::render(&crate::sugar::quantify(&tokens).unwrap());
    assert!(rewritten.matches(". panicked ( )").count() == 2 && rewritten.starts_with("( worker ["), "{rewritten}");
}

#[test]
fn native_worker_pairs_have_constant_indices_and_no_unused_runtime_tables() {
    let (pair, _) = compiles("proc worker[i in 0..2] { let x = i; }");
    for k in 0..2 {
        assert!(pair.contains(&format!("(0) as usize + {k}usize)")));
    }
    assert!(!pair.contains("Mailboxes::new("));
    assert!(!pair.contains("Gates::new("));
    let (other, _) = compiles("proc worker[i in 1..3] { let x = i; }");
    assert!(other.contains("for k in 0..pid::count_worker()"));
}

#[test]
fn direct_repeated_payload_requires_only_in_bounds_copies() {
    let source = "enum Packet { Bytes(Vec<u16>) }
        proc p mailbox<Packet> {
            let mut sum: u64 = 0;
            for i in 0u64..2 {
                send to p: Packet::Bytes(vec![i as u16; 1_024]);
                receive { Packet::Bytes(buf) => {
                    aux { assert!(buf[0] == i as u16); }
                    sum += buf[0] as u64;
                    sum ^= buf[1023] as u64;
                } }
            }
        }";
    assert!(compiles(&format!("fn unrelated(x: u8) -> u8 {{ x }} struct Other {{ x: u8 }} {source}")).0.contains("__dg_repeated"));
    for item in ["impl Drop for Packet { fn drop(&mut self) {} }", "struct Vec<T> { x: T }"] {
        assert!(!compile(&format!("{item} {source}")).map(|(rs, _)| rs).unwrap_or_default().contains("__dg_repeated"));
    }
    let (rs, model) = compiles(source);
    assert!(rs.contains("let __dg_repeated: u16 = i as u16;"));
    assert!(rs.contains("sum += __dg_repeated as u64;"));
    assert!(rs.contains("sum ^= __dg_repeated as u64;"));
    assert!(rs.contains("match Some((__me, __pending))"));
    assert!(!model.contains("__dg_repeated"));
    for other in [
        source.replace("1_024", "0"),
        source.replace("1023", "1024"),
        source.replace("1023", "i as usize"),
        source.replace("sum += buf[0] as u64;", "let p = &buf[0];"),
        source.replace("sum ^= buf[1023] as u64;", "drop(buf);"),
        source.replace("buf[0] as u64", "buf.len() as u64"),
        source.replace("Bytes(buf) =>", "Bytes(buf) if true =>"),
        source.replace("vec![i as u16; 1_024]", "vec![0u16, 1u16]"),
        source.replace("i as u16; 1_024", "side_effect(); 1_024"),
        format!("{source} proc q {{ send to p: Packet::Bytes(vec![1; 1024]); }}"),
    ] {
        let (native, _) = compiles(&other);
        assert!(!native.contains("__dg_repeated"), "{other}");
    }
}

#[test]
fn private_inbox_requires_exclusive_sends_and_no_selective_waits() {
    let inbox = "proc p mailbox<Msg> { send to p: Msg::Ping; receive { Msg::Ping => {} } }";
    let (direct, _) = compiles(&format!("{MESSAGES}{inbox}"));
    assert!(direct.contains("match Some((__me, __pending))"));
    assert!(!direct.contains("Mailboxes::new("));
    let (local, _) = compiles(&format!("{MESSAGES}proc p mailbox<Msg> {{
        send to p: Msg::Ping;
        send to p: Msg::Pong;
        receive {{ Msg::Ping => {{}} }}
    }}"));
    assert!(local.contains("__inbox.push_back((__me, __message))"));
    assert!(local.contains("__inbox.pop_front().or_else(|| __mailboxes.receive"));
    for other in [
        "proc q { if true { send to p: Msg::Pong; } }",
        "proc q { let to: Pid<Msg> = pid::p(); send to to: Msg::Ping; }",
    ] {
        let (shared, _) = compiles(&format!("{MESSAGES}{inbox}{other}"));
        assert!(shared.contains("native::Streams::new("));
        assert!(shared.contains("__mailboxes.send_fifo("));
        assert!(shared.contains("__mailboxes.receive_fifo("));
        if other.contains("let to") {
            assert!(shared.contains("__mailboxes.send(__to"));
        }
    }
    let (selective, _) = compiles(&format!("{MESSAGES}proc p mailbox<Msg> {{
        send to p: Msg::Ping;
        receive {{ Msg::Ping => {{}} defer Msg::Pong; }}
    }}"));
    assert!(!selective.contains("__inbox."));
    assert!(!selective.contains("native::Streams::new("));
}

#[test]
fn a_single_selective_or_timed_site_rules_out_batching_for_the_whole_inbox() {
    for fallback in [
        "receive { Msg::Ping => {} defer Msg::Pong; }",
        "receive { Msg::Ping => {} else => {} }",
    ] {
        let (rs, _) = compiles(&format!("{MESSAGES}
            proc source {{ send to p: Msg::Pong; }}
            proc p mailbox<Msg> {{
                receive {{ _ => {{}} }}
                if true {{ {fallback} }}
            }}"));
        assert!(rs.contains("__mailboxes.send("));
        assert!(!rs.contains("__mailboxes.send_fifo("));
        assert!(!rs.contains("__mailboxes.receive_fifo("));
    }
}

#[test]
fn only_single_owner_unconditional_range_locks_can_span_iterations() {
    let body = "for i in 0..COUNT { lock n = count { *n += 1; } }";
    let shared = "param COUNT: u64 = 3; shared count: Mutex<u64> = 0;";
    let (fast, model) = compiles(&format!("{shared} proc p {{ {body} }}"));
    assert!(fast.contains("let mut __held = __g.count.lock().unwrap();"));
    assert!(fast.contains("__scope.as_deref_mut()"));
    assert!(model.contains("danger_rt::Pending::Unlock(0)"));
    for source in [
        format!("{shared} proc p[k in 0..2] {{ {body} }}"),
        format!("{shared} proc p {{ {body} }} proc q {{ if true {{ lock n = count {{ }} }} }}"),
        format!("{shared} proc p {{ {body} lock n = count until *n > 0 {{ }} }}"),
        format!("#![panic(unwind)]\n{shared} proc p {{ {body} }}"),
    ] {
        let (native, _) = compiles(&source);
        assert!(!native.contains("__range"), "{source}");
    }
}

#[test]
fn pause_only_after_all_poll_exits_fail() {
    let probe = |body: &str| {
        let (rs, _) = compiles(&format!("shared a: bool = false; shared b: bool = false;
            proc p {{ loop {{ {body} }} }}"));
        rs.split("fn main()").next().unwrap().to_owned()
    };
    let first = "if load a { break; }";
    let both = format!("{first} if !load b {{ break; }}");
    let rs = probe(&both);
    let (x86, arm) = rs.split_once("#[cfg(target_arch = \"aarch64\")]").unwrap();
    assert_eq!(x86.matches("spin_loop()").count(), 7);
    assert_eq!(arm.matches("spin_loop()").count(), 1);
    assert!(arm.trim_start().starts_with("{ std::hint::spin_loop(); }"));
    assert!(rs.contains("if __dg_retries >= 4"));
    assert!(rs.contains("else { __dg_retries += 1; }"));
    assert!(rs.contains("let mut __dg_retries = 0u8;"));
    assert!(rs.rfind("break;").unwrap() < rs.find("spin_loop()").unwrap());
    assert!(!probe(first).contains("spin_loop()"));
    assert!(!probe(&format!("{both} store a = true;")).contains("spin_loop()"));
}

/// Build the native program with rustc and return what it logs, sorted.
fn native_output(name: &str, source: &str, variants: &[&str], release: bool) -> Vec<String> {
    let dir = tempfile_dir(&format!("{name}-{release}-{}", variants.join("-")));
    let path = dir.join("program.rs");
    std::fs::write(&path, compiles(source).0).unwrap();
    let output = dir.join(format!("program{}", std::env::consts::EXE_SUFFIX));
    let variants: Vec<String> = variants.iter().map(|v| (*v).to_owned()).collect();
    Build { source: &path, project_root: None, crate_name: "program", variants: &variants,
        backend: Backend::Rustc, target: Target::host(), release, draft: false, rustc: Path::new("rustc"), target_cpu: None, verdict: false, machine: Machine::AcquireRelease, auto_proof_facts: None, output: &output }
        .run().unwrap();
    let result = std::process::Command::new(output).output().unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let mut lines: Vec<_> = String::from_utf8_lossy(&result.stdout).lines().map(str::to_owned).collect();
    lines.sort();
    lines
}

const BATCH: &str = "let __dg_trips";

#[test]
fn reduce_only_runs_of_unused_updates_that_no_process_awaits() {
    let source = include_str!("../../../bench/agent/counter/counter.dg");
    let (native, model) = compiles(source);
    assert_eq!(native.matches("if !cfg!(debug_assertions)").count(), 1);
    assert!(native.contains("if !cfg!(debug_assertions) && !racy {"));
    assert!(!model.contains(BATCH));
    let plain = "fetch count += 1;";
    for other in [
        "fetch count += 2;", "fetch@relaxed count += 1;", "let _old = fetch count += 1;",
        "fetch count += ROUNDS;", "fetch count += i as u64 + 1;", "fetch count -= 1;", "fetch count |= 1;",
        "fetch count += 1; fetch count += 5;",
    ] {
        assert!(compiles(&source.replace(plain, other)).0.contains(BATCH), "{other}");
    }
    for other in [
        "fetch count += 1; store count = 3;", "fetch count += n;", "fetch count ^= 1;",
        "let old = fetch count += 1; log!(\"{old}\");", "fetch count += 1; fetch count -= 1;",
        "fetch count += 1; fetch@relaxed count += 1;", "fetch count += 1; log!(\"step\");",
        "fetch count += 1; if n == 3 { break; }",
    ] {
        assert!(!compiles(&source.replace(plain, other)).0.contains(BATCH), "{other}");
    }
    for (from, to) in [
        ("n < ROUNDS", "n <= ROUNDS"), ("n += 1;", "n += 2;"), ("n: u64", "n: i64"),
        ("let observed: u64 = load count;", "let observed: u64 = load count until |v| v == 3;"),
        ("let observed: u64 = load count;", "loop { let observed: u64 = load count; if observed == 3 { break; } }"),
    ] {
        let changed = source.replace(from, to).replace("log!(\"worker {i} observed {observed}\");", "");
        let changed = if to.contains("i64") { changed.replace("ROUNDS: u64", "ROUNDS: i64").replace("== 2 * ROUNDS", ">= 0") } else { changed };
        assert!(!compiles(&changed).0.contains(BATCH), "{to}");
    }
}

#[test]
fn several_counters_reduce_only_when_no_order_between_them_shows() {
    let source = |body: &str, rest: &str| {
        format!("shared a: u64 = 0; shared b: u64 = 0; shared data: u64 = 0;
            proc p[i in 0..2] {{ for k in 0..9u64 {{ {body} }} }} {rest}")
    };
    let both = "fetch a += 1; fetch b += 1;";
    assert!(compiles(&source(both, "")).0.contains(BATCH));
    assert!(compiles(&source(both, "proc q { let x = load a; log!(\"{x}\"); }")).0.contains(BATCH));
    assert!(!compiles(&source(both, "proc q { let x = load b; let y = load a; log!(\"{x}{y}\"); }")).0.contains(BATCH));
    assert!(!compiles(&source(both, "proc q { let x = load b; } proc r { let y = load a; }")).0.contains(BATCH));
    let weak = "proc q { store@relaxed data = 1; let x = load a; }";
    assert!(!compiles(&source(both, weak)).0.contains(BATCH));
    assert!(!compiles(&source("fetch a += 1; fetch@acqrel b += 1;", weak)).0.contains(BATCH));
    assert!(compiles(&source("fetch a += 1; fetch@relaxed b += 1;", weak)).0.contains(BATCH));
}

#[test]
fn reduced_loops_leave_the_same_state_as_the_source_loops() {
    let source = "param N: u64 = 1000; model { N = 2; }
        variant twice;
        shared narrow: u8 = 0; shared wide: u64 = 5; shared down: i32 = 7; shared bits: u32 = 0;
        shared cells: [u16; 3] = [0; 3]; shared start: bool = false;
        proc add[i in 1..4] {
            let mut n: u64 = 990;
            while n < N { if twice { fetch wide += 2 * i as u64; } else { let _old = fetch wide += i as u64; } n += 1; }
            aux { assert!(n >= 1); }
            for j in 2..N { fetch@relaxed down -= 3; }
            for k in 5..5u64 { fetch bits |= 8; }
            for l in 0..i { fetch bits |= 1; fetch bits |= 2; }
            for m in 0..4u32 { fetch cells[i - 1] += 7; }
            for o in 0..85i64 { fetch narrow += 1; }
            log!(\"n {n}\");
            if i == 1 { store start = true; }
        }
        proc last { load start until |v| v; }";
    let probe = "proc add[i in 1..4]";
    let checked = source.replace(probe, "shared done: u64 = 0; proc add[i in 1..4]")
        .replace("if i == 1 { store start = true; }", "let before = fetch done += 1; if before == 2 { store start = true; }")
        .replace("load start until |v| v; }", "load start until |v| v;
            let a = load narrow; let b = load wide; let c = load down; let d = load bits;
            let e = load cells[0]; let f = load cells[1]; let g = load cells[2];
            log!(\"{a} {b} {c} {d} {e} {f} {g}\"); }");
    assert!(compiles(&checked).0.matches(BATCH).count() >= 6);
    for (variants, wide) in [(vec![], 5 + 10 * 6), (vec!["twice"], 5 + 10 * 12)] {
        let fast = native_output("reduced", &checked, &variants, true);
        assert_eq!(fast, native_output("reduced", &checked, &variants, false));
        assert_eq!(fast[0], format!("255 {wide} {} 3 28 28 28", 7 - 3 * 3 * 998));
        assert_eq!(fast[1..], ["n 1000", "n 1000", "n 1000"]);
    }
}

#[test]
fn precompute_closed_integer_folds_only() {
    let src = "param LEN: u64 = 4;
        fn total(base: u64) -> u64 {
            let mut sum = base;
            for pos in 0..LEN { sum = sum + pos; }
            sum
        }
        proc p[k in 2..5] { let value = total(k as u64); }";
    let (rs, model) = compiles(src);
    assert!(rs.contains("2u64 => 8u64, 3u64 => 9u64, 4u64 => 10u64,"));
    assert!(rs.contains("__dg_arg => total(__dg_arg)"));
    assert!(!model.contains("__dg_arg"));
    let empty = compiles(&src.replace("= 4;", "= 0;")).0;
    assert!(empty.contains("2u64 => 2u64,"));
    for expr in ["sum % 0", "sum + 18446744073709551615", "sum.rotate_left(1)", "sum + pos * 2"] {
        assert!(!compiles(&src.replace("sum + pos", expr)).0.contains("__dg_arg"));
    }
    let wrapped = compiles(&src.replace("sum + pos", "sum.wrapping_sub(1)")).0;
    assert!(wrapped.contains("2u64 => 18446744073709551614u64"));
}

#[test]
fn bulk_send_only_for_pure_fifo_producers() {
    let source = include_str!("../../../bench/native/stream.dg");
    let (rs, model) = compiles(source);
    assert!(rs.contains("__mailboxes.send_fifo("));
    assert!(rs.contains("__dg_next(__mailboxes, __me, &mut __inbox)"));
    assert!(!rs.contains("__mailboxes.send_batch("));
    assert!(!model.contains("__dg_next"));
    assert!(!model.contains("send_batch("));
    for change in [
        source.replace("proc producer {", "proc producer[k in 0..2] {"),
        format!("{source}\nproc p {{ if true {{ send to consumer: Item::Value(3); }} }}"),
        format!("{source}\nproc p {{ let to: Pid<Item> = pid::consumer(); send to to: Item::Value(3); }}"),
        source.replace("log!(", "send to consumer: Item::Value(0); log!("),
    ] {
        let native = compiles(&change).0;
        assert!(native.contains("__mailboxes.send_batch("));
        assert!(!native.contains("__dg_next"));
    }
    for change in [source.replace("Value(i)", "Value(i + 1)"),
                   source.replace("proc producer {", "proc producer { let extra: u64 = 1;"),
                   source.replace("mailbox<Item>", "mailbox<Item>(unordered)")] {
        let native = compiles(&change).0;
        assert!(!native.contains("__mailboxes.send_batch("));
        assert!(!native.contains("__dg_next"));
    }
}

#[test]
fn a_range_preserves_the_actual_sender_across_receive_sites() {
    let (source, _) = compiles(r#"
        param first: u64 = 4;
        enum Packet { Seq(u64) }
        proc reader mailbox<Packet> {
            receive { Packet::Seq(x) from who => { log!("start {who:?} {x}"); } }
            for j in 1..first {
                receive { Packet::Seq(x) from who => { log!("more {who:?} {x}"); } }
            }
        }
        proc writer { for value in 0..first { send to reader: Packet::Seq(value); } }
        expect [] => pass;
    "#);
    assert_eq!(source.matches("__dg_next(__mailboxes, __me, &mut __inbox)").count(), 2);
    let dir = tempfile_dir("range");
    let input = dir.join("range.rs");
    let output = dir.join(format!("range{}", std::env::consts::EXE_SUFFIX));
    std::fs::write(&input, source).unwrap();
    Build {
        source: &input, project_root: None, crate_name: "range", variants: &[],
        backend: Backend::Rustc, target: Target::host(), release: true, draft: false, rustc: Path::new("rustc"), target_cpu: None,
        verdict: false, machine: Machine::AcquireRelease, auto_proof_facts: None, output: &output,
    }.run().unwrap();
    let run = std::process::Command::new(&output).output().unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout),
        "start sender 1 0\nmore sender 1 1\nmore sender 1 2\nmore sender 1 3\n");
}

#[test]
fn explorer_flag_parses_and_validates_for_check_and_test() {
    assert_eq!(Explorer::parse("prototype"), Ok(Explorer::Prototype));
    assert_eq!(Explorer::parse("mir"), Ok(Explorer::Mir));
    assert_eq!(Explorer::parse("local").unwrap(), Explorer::Prototype);
    assert!(Explorer::parse("bogus").unwrap_err().contains("use local (prototype) or mir"));

    let inv_default = crate::parse_args_from(["check", "examples/peterson.dg"].into_iter().map(String::from)).unwrap();
    assert_eq!(inv_default.explorer, None);

    let inv_proto = crate::parse_args_from(
        ["check", "examples/peterson.dg", "--explorer", "prototype"].into_iter().map(String::from),
    )
    .unwrap();
    assert_eq!(inv_proto.explorer, Some(Explorer::Prototype));

    let inv_mir = crate::parse_args_from(
        [
            "check",
            "examples/peterson.dg",
            "--explorer",
            "mir",
            "--variant",
            "bug",
            "--model",
            "small",
            "--spec",
            "S",
            "--fine",
            "--",
            "--max-states",
            "5000",
            "--sequential",
            "--no-liveness",
        ]
        .into_iter()
        .map(String::from),
    )
    .unwrap();
    assert_eq!(inv_mir.explorer, Some(Explorer::Mir));
    assert_eq!(inv_mir.variants, vec!["bug"]);
    assert_eq!(inv_mir.model.as_deref(), Some("small"));
    assert_eq!(inv_mir.spec.as_deref(), Some("S"));
    assert!(inv_mir.fine);
    assert_eq!(inv_mir.passthrough, vec!["--max-states", "5000", "--sequential", "--no-liveness"]);

    let inv_test = crate::parse_args_from(
        ["test", "examples/peterson.dg", "--explorer", "mir", "--quick", "--", "--sequential"]
            .into_iter()
            .map(String::from),
    )
    .unwrap();
    assert_eq!(inv_test.explorer, Some(Explorer::Mir));
    assert!(inv_test.quick);
    assert_eq!(inv_test.passthrough, vec!["--sequential"]);

    let err_build = crate::parse_args_from(
        ["build", "examples/peterson.dg", "--explorer", "mir"].into_iter().map(String::from),
    )
    .err()
    .unwrap();
    assert!(err_build.contains("--explorer applies only to"), "got: {err_build}");

    let err_bad = crate::parse_args_from(
        ["check", "examples/peterson.dg", "--explorer", "bogus"].into_iter().map(String::from),
    )
    .err()
    .unwrap();
    assert!(err_bad.contains("no explorer bogus"), "got: {err_bad}");
}

#[test]
fn check_accepts_rattle_files_and_crate_dirs_and_validates_options() {
    let dir = tempfile_dir("rattle-check-cli");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    let main_rt = dir.join("src").join("main.rt");
    std::fs::write(&main_rt, "fn main() {}\n").unwrap();
    let standalone_rt = dir.join("solo.rt");
    std::fs::write(&standalone_rt, "fn main() {}\n").unwrap();
    let standalone_rs = dir.join("solo.rs");
    std::fs::write(&standalone_rs, "fn main() {}\n").unwrap();

    // Directory with src/main.rt is accepted by `danger check`.
    let inv_dir = crate::parse_args_from(
        ["check", &dir.display().to_string(), "--", "--max-states", "1000", "--sequential"]
            .into_iter()
            .map(String::from),
    )
    .unwrap();
    let direct_dir = crate::direct_source_of(&inv_dir.file).unwrap();
    assert!(direct_dir.is_rattle);
    assert!(direct_dir.project_root.is_some());
    assert_eq!(inv_dir.passthrough, vec!["--max-states", "1000", "--sequential"]);

    // Direct .rt file is accepted by `danger check`.
    let inv_rt = crate::parse_args_from(
        ["check", &standalone_rt.display().to_string(), "--fine"].into_iter().map(String::from),
    )
    .unwrap();
    assert!(inv_rt.fine);
    assert!(crate::direct_source_of(&inv_rt.file).unwrap().is_rattle);

    // Passing `--explorer prototype` on a .rt file is rejected cleanly.
    let inv_rt_proto = crate::parse_args_from(
        ["check", &main_rt.display().to_string(), "--explorer", "prototype"]
            .into_iter()
            .map(String::from),
    )
    .unwrap();
    let direct_rt = crate::direct_source_of(&inv_rt_proto.file).unwrap();
    let err = crate::drive_direct_source(&inv_rt_proto, direct_rt).unwrap_err();
    assert!(err.contains("prototype explorer checks .dg files only"), "got: {err}");

    // Passing `--model` on a .rt file is rejected cleanly.
    let inv_rt_model = crate::parse_args_from(
        ["check", &main_rt.display().to_string(), "--model", "small"].into_iter().map(String::from),
    )
    .unwrap();
    let direct_rt = crate::direct_source_of(&inv_rt_model.file).unwrap();
    let err = crate::drive_direct_source(&inv_rt_model, direct_rt).unwrap_err();
    assert!(err.contains("--model and --spec apply only to .dg files"), "got: {err}");

    // Standalone files type-check with rustc unless explicitly explored.
    let inv = crate::parse_args_from(["check", &standalone_rs.display().to_string()].into_iter().map(String::from)).unwrap();
    assert_eq!(inv.explorer, None);
    assert!(!crate::direct_source_of(&inv.file).unwrap().is_rattle);

    // .rt file is rejected by `danger test`.
    let err_test_rt = crate::parse_args_from(["test", &main_rt.display().to_string()].into_iter().map(String::from))
        .err()
        .unwrap();
    assert!(err_test_rt.contains("`danger test` takes a .dg file"), "got: {err_test_rt}");

    // A Rust-only Cargo package has no standalone Danger model to explore.
    let cargo_dir = tempfile_dir("cargo-check-explorer");
    let manifest = cargo_dir.join("Cargo.toml");
    std::fs::write(&manifest, "[package]\nname = \"dummy\"\nversion = \"0.1.0\"\nedition = \"2021\"\n").unwrap();
    let inv_cargo = crate::parse_args_from(
        ["check", &manifest.display().to_string(), "--explorer", "prototype"]
            .into_iter()
            .map(String::from),
    )
    .unwrap();
    let err_cargo = crate::drive_cargo(&inv_cargo, manifest).unwrap_err();
    assert!(err_cargo.contains("No .dg models") && err_cargo.contains("danger check --explorer mir"), "got: {err_cargo}");

    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cargo_dir);
}

#[cfg(unix)]
#[test]
fn mir_startup_requires_model_options_even_when_the_probe_exits_normally() {
    let dir = tempfile_dir("model-options");
    let run = dir.join("run");
    let err = dir.join("err");
    let script = crate::backend::LIBRARY_SCRIPT;
    let start = script.find("danger_model_options() {").unwrap();
    let body = &script[start..script[start..].find("\n}").unwrap() + start + 2];
    let probe = || {
        std::process::Command::new("bash")
            .args(["-c", &format!("set -euo pipefail\n{body}\nopts=$(danger_model_options run err)\necho \"$opts\""), "probe"])
            .current_dir(&dir).output().unwrap()
    };
    std::fs::write(&run, "RESULT: PASS\n").unwrap();
    std::fs::write(&err, "").unwrap();
    let empty = probe();
    assert!(!empty.status.success());
    assert!(String::from_utf8_lossy(&empty.stderr).contains("did not report model options"));
    let flags = "--invariant a --leads-to p,q --fair A,B";
    for (stream, other) in [(&run, &err), (&err, &run)] {
        std::fs::write(other, "").unwrap();
        std::fs::write(stream, format!("  its stderr:\ndanger: explore {flags}\n")).unwrap();
        let found = probe();
        assert!(found.status.success(), "{found:?}");
        assert_eq!(String::from_utf8(found.stdout).unwrap().trim(), flags);
    }
}

#[test]
fn explore_script_wires_flags_for_dg_and_rattle() {
    let dir = tempfile_dir("explore-script");
    let dg = dir.join("peterson.dg");
    std::fs::write(&dg, "proc p {}\n").unwrap();
    let rt = dir.join("hello.rt");
    std::fs::write(&rt, "fn main() {}\n").unwrap();

    let dg_script = Explore {
        source: &dg,
        project_root: None,
        crate_name: "peterson",
        danger_model: true,
        unwinds: true,
        edition: "2021",
        variants: &["bug".to_string()],
        model: Some("small"),
        spec: Some("Spec"),
        fine: true,
        passthrough: &[
            "--max-states".to_string(),
            "1234".to_string(),
            "--sequential".to_string(),
            "--no-liveness".to_string(),
        ],
        stream: true,
    }
    .build_script()
    .unwrap();
    assert!(dg_script.contains("unwinds=1\npanic_options=(--panic unwind)"));
    assert!(dg_script.contains("\"$rattle\" mir --panic unwind "));
    assert_eq!(dg_script.matches("interpret --explore --panic unwind ").count(), 2);
    assert!(dg_script.contains("'--danger-model'"), "{dg_script}");
    assert!(dg_script.contains("'peterson/2021'"), "{dg_script}");
    assert!(dg_script.contains("'peterson/bug'"), "{dg_script}");
    assert!(dg_script.contains("'peterson/small'"), "{dg_script}");
    assert!(dg_script.contains("'peterson/danger_spec_Spec'"), "{dg_script}");
    assert!(dg_script.contains("'--fine'"), "{dg_script}");
    assert!(dg_script.contains("'--max-states' '1234'"), "{dg_script}");
    assert!(dg_script.contains("'--sequential'"), "{dg_script}");
    assert!(!dg_script.contains("'--no-liveness'"), "--no-liveness must be translated, not passed raw:\n{dg_script}");
    assert!(dg_script.contains("s/--leads-to"), "{dg_script}");
    assert_eq!(dg_script.matches("'--max-states'").count(), 1, "{dg_script}");

    let rt_script = Explore {
        source: &rt,
        project_root: None,
        crate_name: "hello",
        danger_model: false,
        unwinds: false,
        edition: "2021",
        variants: &[],
        model: None,
        spec: None,
        fine: false,
        passthrough: &[],
        stream: true,
    }
    .build_script()
    .unwrap();
    assert!(rt_script.contains("unwinds=\npanic_options=()"));
    assert!(!rt_script.contains("'--danger-model'"), "{rt_script}");
    assert!(!rt_script.contains("explore_opts=$(danger_model_options"), "{rt_script}");
    assert!(dg_script.contains("--replay 0 --model-heap"), "{dg_script}");
    assert!(dg_script.contains("explore_opts=$(danger_model_options"), "{dg_script}");
    assert!(rt_script.contains("$rattle_help == *--model-heap*"), "{rt_script}");
    assert!(rt_script.contains("'--model-heap'"), "{rt_script}");
    assert!(!rt_script.contains("--max-states"), "{rt_script}");

    let rt_no_heap = Explore {
        source: &rt,
        project_root: None,
        crate_name: "hello",
        danger_model: false,
        unwinds: false,
        edition: "2021",
        variants: &[],
        model: None,
        spec: None,
        fine: false,
        passthrough: &["--no-model-heap".to_string()],
        stream: true,
    }
    .build_script()
    .unwrap();
    assert!(!rt_no_heap.contains("'--model-heap'"), "{rt_no_heap}");
    assert!(rt_no_heap.contains("'--no-model-heap'"), "{rt_no_heap}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn unwind_binary_type_check_keeps_panic_unwind_and_lib_rejects_it() {
    let dir = tempfile_dir("unwind-json-check");
    let src = dir.join("main.rs");
    let out = dir.join("main.bin");
    std::fs::write(&src, "#![panic(unwind)]\nfn main() {}\n").unwrap();
    let build = crate::backend::Build {
        source: &src,
        project_root: None,
        crate_name: "uw",
        variants: &[],
        backend: crate::backend::Backend::Rattle,
        target: crate::backend::Target::X86_64,
        release: false,
        draft: false,
        rustc: std::path::Path::new("rustc"),
        target_cpu: None,
        verdict: false,
        machine: crate::backend::Machine::AcquireRelease,
        auto_proof_facts: None,
        output: &out,
    };
    let lib_err = build.validate_for(true).unwrap_err();
    assert!(lib_err.contains("abort"), "{lib_err}");
    assert!(build.validate_for(false).is_ok());
    let script = build.remote_script_for_test("2021", true).unwrap();
    assert!(script.contains("--panic-unwind --lib"), "{script}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn verdict_of_handles_mir_explorer_outputs() {
    assert_eq!(
        crate::verdict_of("INVARIANT VIOLATED: `peterson::__dg_invariant__mutual_exclusion`"),
        Some(Verdict::Violates(vec!["mutual_exclusion".to_string()]))
    );
    assert_eq!(
        crate::verdict_of("LIVENESS VIOLATED: `peterson::__dg_from__no_starvation__0,peterson::__dg_to__no_starvation__0`"),
        Some(Verdict::Violates(vec!["no_starvation".to_string()]))
    );
    assert_eq!(crate::verdict_of("BARRIER ABORT: linear value live"), Some(Verdict::Barrier));
    assert_eq!(
        crate::verdict_of("thread 'main' panicked at 'attempt to add with overflow'"),
        Some(Verdict::Overflow)
    );
    assert_eq!(crate::verdict_of("panicked at m.dg:9:5:\nattempt to subtract with overflow\n"), Some(Verdict::Overflow));
    assert_eq!(crate::verdict_of("panicked at m.dg:9:5:\nassertion failed: a != 2\n"), Some(Verdict::Assertion));
    assert_eq!(crate::verdict_of("panicked: the mailbox of process 0 grew past 32 messages: the model is unbounded\n"), Some(Verdict::Assertion));
    assert_eq!(crate::verdict_of("RESULT: PASS, 42 states, 80 transitions"), Some(Verdict::Pass));
}

#[test]
fn interleaving_matches_scalar_execution_including_partial_groups() {
    // Different arithmetic, bounds, names, reduction, and worker count from blocks.
    let source = "param END: u64 = 22;
        param STEPS: u64 = 301;
        shared ticket: u64 = 3;
        fn mix(seed: u64) -> u64 {
            let mut x = seed;
            for round in 0..STEPS {
                x = x.wrapping_add(round) ^ seed;
            }
            x
        }
        proc drain {
            let mut answer: u64 = 0;
            loop {
                let job = fetch ticket += 1;
                if job >= END { break; }
                answer ^= mix(job);
            }
            let stop = load ticket;
            log!(\"{answer} {stop}\");
        }
        expect [] => pass;";
    let (rs, model) = compiles(source);
    assert!(rs.contains("__dg_states"));
    assert!(!model.contains("__dg_states"));
    let dir = tempfile_dir("interleave");
    let path = dir.join("independent.rs");
    std::fs::write(&path, rs).unwrap();
    let mut expected = 0u64;
    for seed in 3u64..22 {
        let mut x = seed;
        for round in 0..301 { x = x.wrapping_add(round) ^ seed; }
        expected ^= x;
    }
    for release in [false, true] {
        let output = dir.join(format!("run-{release}{}", std::env::consts::EXE_SUFFIX));
        Build { source: &path, project_root: None, crate_name: "independent", variants: &[],
            backend: Backend::Rustc, target: Target::host(), release, draft: false, rustc: Path::new("rustc"), target_cpu: None, verdict: false, machine: Machine::AcquireRelease, auto_proof_facts: None, output: &output }
            .run().unwrap();
        let result = std::process::Command::new(output).output().unwrap();
        assert!(result.status.success());
        assert_eq!(String::from_utf8_lossy(&result.stdout).trim(), format!("{expected} 23"));
    }
    for changed in [source.replace("answer ^=", "store ticket = 1; answer ^="),
                    source.replace(" ^ seed", " % seed"),
                    source.replace("ticket += 1", "ticket += answer"),
                    source.replace("answer: u64", "answer: u32").replace("answer ^= mix(job)", "answer ^= mix(job) as u32"),
                    source.replace("proc drain {", "proc drain { let mix = |x: u64| x + 1;")] {
        let changed = compile(&changed).map(|(rs, _)| rs).unwrap_or_default();
        assert!(!changed.contains("__dg_states"));
    }
}

#[test]
fn folds_apply_beside_unrelated_items_and_processes() {
    let source = "param END: u64 = 41; param STEPS: u64 = 300; param WORKERS: usize = 3;
        model { END = 2; STEPS = 2; WORKERS = 2; }
        shared ticket: u64 = 0; shared total: u64 = 0; shared left: u64 = 3;
        struct Label { text: u8 }
        fn mix(seed: u64) -> u64 {
            let mut x = seed;
            for round in 0..STEPS { x = x.wrapping_mul(31) ^ round; }
            x
        }
        fn doubled(value: u64) -> u64 { value.wrapping_mul(2) }
        proc drain[i in 0..WORKERS] {
            let label: Label = Label { text: 7 };
            let mut answer: u64 = 0;
            loop {
                let job = fetch@acqrel ticket += 2;
                if job >= END { break; }
                answer ^= mix(job);
            }
            fetch total ^= answer;
            let own: u64 = mix(i as u64);
            log!(\"own {i} {own} {}\", label.text);
            fetch left -= 1;
        }
        proc report {
            load left until |v| v == 0;
            let fixed: u64 = mix(5);
            let sum = load total;
            log!(\"total {} {fixed}\", doubled(sum));
        }";
    let mix = |seed: u64| (0..300).fold(seed, |x, round| x.wrapping_mul(31) ^ round);
    let (rs, model) = compiles(source);
    assert!(rs.contains("__dg_states"));
    assert!(rs.contains(&format!("5u64 => {}u64", mix(5))));
    assert!(rs.contains(&format!("2u64 => {}u64", mix(2))));
    assert!(!model.contains("__dg_"));
    let total = (0..41).step_by(2).fold(0, |x, job| x ^ mix(job));
    let mut expected: Vec<_> = (0..3).map(|i| format!("own {i} {} 7", mix(i))).collect();
    expected.push(format!("total {} {}", total.wrapping_mul(2), mix(5)));
    for release in [false, true] {
        assert_eq!(native_output("folds", source, &[], release), expected);
    }
    for changed in [
        source.replace("let own: u64 = mix(i as u64);", "let i: usize = 9; let own: u64 = mix(i as u64);"),
        source.replace("let own: u64 = mix(i as u64);", "let own: u64 = mix(answer);"),
        source.replace("fn mix", "#[inline] fn mix"),
        source.replace("WORKERS: usize = 3", "WORKERS: usize = 17"),
    ] {
        assert!(!compiles(&changed).0.contains(&format!("2u64 => {}u64", mix(2))));
    }
}

#[test]
fn only_a_proved_range_reaches_the_native_build() {
    let source = |invariant: &str, body: &str| {
        format!("shared at: u32 = 0; shared other: u32 = 0;
            proc p {{ let v = load at; let w = load other; {body} }} invariant i: {invariant};")
    };
    let proved = |src: &str| compile_with(src, crate::facts::Facts::assumed).unwrap().0;
    let known = |src: &str, range: &str| proved(src).matches(&format!("assert_unchecked({range})")).count();
    assert_eq!(known(&source("at < 8 && 2 <= other", ""), "__dg_value < 8"), 1);
    assert_eq!(known(&source("at < 8 && 2 <= other", ""), "2 <= __dg_value"), 1);
    assert_eq!(known(&source("at < 8", "let x = fetch at &= 3;"), "__dg_value < 8"), 2);
    assert!(!compiles(&source("at < 8", "")).0.contains("assert_unchecked"));
    for src in [
        source("at < 8", "store@release other = 1;"),
        source("at < 8 || other < 8", ""),
        source("at <= other", ""),
        source("(at & 1) == 0", ""),
    ] {
        assert!(!proved(&src).contains("assert_unchecked"), "{src}");
    }
}

#[test]
fn what_one_process_uses_at_a_time_needs_no_atomic_step_and_no_lock() {
    let source = "shared m: Mutex<u64> = 0; shared own: Mutex<u64> = 0; shared x: u64 = 0; shared y: u64 = 0; shared t: [u64; 4] = [0; 4]; shared done: u64 = 0;
        proc p[i in 0..2] {
            lock g = m { let was: u64 = fetch x += 3; *g += was; let r = cas x: 9 => 1; let s: u64 = swap x = 8; store x = s; }
            fetch t[i] += 2; fetch y |= 1; fetch done += 1;
        }
        proc last { load done until |d| d == 2; lock g = own { *g += 5; let a: u64 = load t[0]; log!(\"{g} {a}\"); } }
        invariant ok: true;";
    let (plain, _) = compiles(source);
    assert!(!plain.contains("__Alone") && !plain.contains("__in_range") && !plain.contains("__Plain"));
    let none = |program: &crate::ast::Program| {
        let mut facts = crate::facts::Facts::assumed(program);
        facts.alone.words.retain(|w| w == "x");
        facts.alone.locks.retain(|l| l == "own");
        facts
    };
    let (fast, model) = compile_with(source, none).unwrap();
    assert!(!model.contains("__Alone") && !model.contains("__in_range"));
    assert!(fast.contains("pub own: __Alone<u64>") && fast.contains("pub m: std::sync::Mutex<u64>"));
    assert!(fast.contains("pub x: __Plain_x,") && fast.contains("pub y: std::sync::atomic::AtomicU64,"));
    assert!(fast.contains("__in_range(&__g.t"));
    let dir = tempfile_dir("alone");
    let input = dir.join("alone.rs");
    std::fs::write(&input, &fast).unwrap();
    for release in [false, true] {
        let output = dir.join(format!("alone{release}{}", std::env::consts::EXE_SUFFIX));
        Build { source: &input, project_root: None, crate_name: "alone", variants: &[], backend: Backend::Rustc, target: Target::host(), release, draft: false, rustc: Path::new("rustc"), target_cpu: None, verdict: false, machine: Machine::AcquireRelease, auto_proof_facts: None, output: &output }
            .run()
            .unwrap();
        let run = std::process::Command::new(&output).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout), "5 2\n");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn proved_panic_drops_record_range_checks_in_native_only() {
    let source = "record Slot packs u64 { a: u8, b: u8 }
        shared cell: u64 = 0;
        proc p {
            let w = slot_pack(3, 5);
            let w2 = slot_set_a(w, 9);
            store cell = w2;
            log!(\"{} {} {}\", slot_a(w2), slot_b(w2), slot_fits(w2));
        }
        invariant ok: true;";
    let (plain, plain_model) = compiles(source);
    assert!(plain.contains("does not fit in its 8 bits") && plain.contains("assert ! ( a <= 255") && plain.contains("assert ! ( v <= 255"), "{plain}");
    assert!(plain_model.contains("does not fit in its 8 bits"));
    let (unchecked, model) = compile_with(source, crate::facts::Facts::assumed).unwrap();
    assert!(!unchecked.contains("does not fit in its 8 bits"), "{unchecked}");
    for name in ["pub fn slot_pack(", "pub fn slot_a (", "pub fn slot_set_a(", "pub fn slot_fits ("] {
        assert!(unchecked.contains(name), "missing {name} in {unchecked}");
    }
    assert!(model.contains("does not fit in its 8 bits"));
    let tokens = lexer::lex(source).unwrap();
    let program = parser::parse(tokens).unwrap().for_build(Only::Native);
    let (symbols, _) = sema::analyze(&program).unwrap();
    let lib_rs = native::standalone(&program, &symbols, &crate::facts::Facts::assumed(&program), "test", true);
    assert!(lib_rs.contains("does not fit in its 8 bits"), "lib build must keep checks");
    let dir = tempfile_dir("unchecked-records");
    let input = dir.join("rec.rs");
    let output = dir.join(format!("rec{}", std::env::consts::EXE_SUFFIX));
    std::fs::write(&input, &unchecked).unwrap();
    Build { source: &input, project_root: None, crate_name: "rec", variants: &[], backend: Backend::Rustc, target: Target::host(), release: true, draft: false, rustc: Path::new("rustc"), target_cpu: None, verdict: false, machine: Machine::AcquireRelease, auto_proof_facts: None, output: &output }
        .run()
        .unwrap();
    let run = std::process::Command::new(&output).output().unwrap();
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout), "9 5 true\n");
    std::fs::remove_dir_all(dir).unwrap();
    if crate::formal::live_z3() {
        let proves_panic = |src: &str| {
            let mut m = parser::parse(lexer::lex(src).unwrap()).unwrap().for_build(Only::Model);
            m.apply_model(None).unwrap();
            crate::formal::inductive("test", &m, &[])
                .iter()
                .filter_map(|f| f.certificate.as_ref())
                .any(|c| c.kind == danger_rt::claims::Kind::Panic)
        };
        assert!(proves_panic(source));
        assert!(!proves_panic(&source.replace("slot_pack(3, 5)", "slot_pack(300, 5)")));
    }
}

#[test]
fn pack_a_slot_beside_processes_that_cannot_see_it() {
    let source = "param END: u32 = 500; model { END = 2; }
        shared other: u64 = 0; shared data: u32 = 0; shared full: bool = false;
        fn half(x: u32) -> u32 { x / 2 }
        proc noise[i in 0..2] { for j in 0..9u64 { fetch other += j; } }
        proc sink {
            let mut total: u32 = 0;
            for j in 0..END {
                loop { let seen = load full; if seen { break; } }
                let got = load data;
                total += half(got);
                store full = false;
            }
            log!(\"total {total}\");
        }
        proc sender {
            for n in 0..END {
                loop { let busy = load full; if !busy { break; } }
                store data = n;
                store full = true;
            }
        }";
    assert!(compiles(source).0.contains("__dg_word"));
    for release in [false, true] {
        assert_eq!(native_output("slot", source, &[], release), ["total 62250"]);
    }
    for changed in [
        source.replace("fetch other += j;", "let peek = load data;"),
        source.replace("fetch other += j;", "store full = false;"),
        source.replace("proc sender {", "proc sender { store other = 1;"),
    ] {
        assert!(!compiles(&changed).0.contains("__dg_word"));
    }
}

#[test]
fn pack_only_a_closed_single_writer_single_reader_slot() {
    let source = r#"
        param END: u32 = 7;
        param READS: u32 = 7;
        shared available: bool = false;
        shared data: u32 = 0;
        proc sink {
            let mut total: u32 = 0;
            for j in 0..READS {
                loop { let seen = load available; if seen { break; } }
                let got = load data;
                total += got;
                store available = false;
            }
            log!("total {total}");
        }
        proc sender {
            for n in 0..END {
                loop { let busy = load available; if !busy { break; } }
                store data = n;
                store available = true;
            }
        }
    "#;
    let (native, checker) = compiles(source);
    assert!(native.contains("__g.data.store(n + 1, std::sync::atomic::Ordering::SeqCst)"));
    assert!(native.contains("if __dg_word != 0 { break __dg_word - 1; }"));
    assert!(native.contains("__g.data.store(0, std::sync::atomic::Ordering::SeqCst)"));
    assert!(native.contains("__g.available.store(false,"));
    assert_eq!(native.matches("if __dg_spins < 64").count(), 2);
    assert!(!checker.contains("__dg_word"));
    assert!(!checker.contains("__dg_spins"));
    let matched = source.replace("0..READS", "0..END");
    let (fast, checker) = compiles(&matched);
    assert!(fast.contains("let j = __dg_index;"));
    assert!(fast.contains("let got = __dg_index;"));
    assert!(!fast.contains("__dg_word"));
    assert!(!checker.contains("__dg_batch"));
    for fallback in [
        format!("{source} proc observer {{ let old = load data; }}"),
        source.replace("store data = n;", "store data = n + 1;"),
        source.replace("total += got;", "let second = load data; total += second;"),
        source.replace("store available = false;", "store available = true;"),
        source.replace("store data = n;\n                store available = true;", "store available = true; store data = n;"),
        source.replace("if !busy", "if busy"),
        source.replace("available: bool = false", "available: bool = true"),
        source.replace("sender {", "sender[k in 0..2] {"),
        source.replace("0..END", "0..END + 0"),
        source.replace("u32", "i32"),
    ] {
        let (rs, _) = compiles(&fallback);
        assert!(!rs.contains("__dg_word"), "{fallback}");
    }
}

#[test]
fn keep_the_broken_publication_order_in_its_own_variant() {
    let source = include_str!("../../../bench/agent/handoff/handoff.dg");
    let (rs, _) = compiles(source);
    assert_eq!(rs.matches("if !cfg!(debug_assertions) && !publish_early").count(), 2);
    assert!(rs.contains("__g.slot.store(__dg_batch.start + 1,"));
    assert!(rs.contains("while __g.slot.load("));
    assert!(rs.contains("let value = __dg_index;"));
    assert!(rs.contains("if publish_early {"));
    assert!(rs.contains("if ! publish_early {"));
}

#[test]
fn summarize_only_whole_ranges_with_local_reader_work() {
    let source = include_str!("../../../bench/agent/handoff/handoff.dg");
    for program in [
        source.replace("1..ITEMS + 1", "ITEMS..ITEMS"),
        source.replace("1..ITEMS + 1", "0..ITEMS"),
        source.replace("sum += value;", "sum ^= value; sum |= i;"),
    ] {
        let (rs, checker) = compiles(&program);
        assert_eq!(rs.matches("if __dg_batch.start < __dg_batch.end").count(), 2);
        assert!(rs.contains("__g.slot.store(0,"));
        assert!(!checker.contains("__dg_batch"));
    }
    for program in [
        source.replacen("1..ITEMS + 1", "0..ITEMS", 1),
        source.replacen("1..ITEMS + 1", "1..ITEMS", 1),
        source.replace("1..ITEMS + 1", "1u64..3"),
        source.replace("sum += value;", "log!(\"{value}\"); sum += value;"),
        source.replace("sum += value;", "sum /= value;"),
        source.replace("sum += value;", "sum += value; break;"),
        source.replace("sum += value;", "sum += value; let other = load slot;"),
        source.replace("let mut sum:", "log!(\"starting\"); let mut sum:"),
        format!("{source} proc observer {{ let old = load slot; }}"),
    ] {
        let (rs, _) = compiles(&program);
        assert!(!rs.contains("__dg_batch"), "{program}");
    }
}

#[test]
fn detects_dg_modules_requiring_mir_explorer() {
    let mixed = include_str!("../../../examples/mixed_cargo/src/work_queue.dg");
    let mixed_prog = parser::parse(lexer::lex(mixed).unwrap()).unwrap();
    assert_eq!(mixed_prog.requires_mir_explorer().as_deref(), Some("submit"));

    let standalone = include_str!("../../../bench/agent/counter/counter.dg");
    let standalone_prog = parser::parse(lexer::lex(standalone).unwrap()).unwrap();
    assert_eq!(standalone_prog.requires_mir_explorer(), None);
}

#[test]
fn a_match_arm_may_interleave_and_leave_its_loop_in_both_builds() {
    let (native_rs, model_rs) = compiles(
        "shared x: u64 = 0;\nproc p { loop { match cas x: 0 => 1 { Ok(v) => { store x = v; break; } Err(e) if e > 3 => continue, Err(_) => return, } } }",
    );
    assert!(native_rs.contains("match __dg_op_1 {") && native_rs.contains("Err ( e ) if e > 3 =>"), "{native_rs}");
    assert!(model_rs.contains("let (Ok ( v )) = __dg_match_3.clone() else { ::danger_rt::check::fault(format_args!(\"internal error: entered unreachable code\")); return __Status::Ran; };"), "{model_rs}");
    assert!(model_rs.contains("__dg_match_3 = Err(Default::default());"), "the matched value is forgotten:\n{model_rs}");
}

#[test]
fn what_a_match_arm_cannot_do_is_named_at_its_line() {
    let program = |body: &str| format!("shared x: u64 = 0;\nproc p {{\n{body}\n}}");
    rejected_with(&program("let o: Option<u64> = None; match o { Some(v) if load x == v => {} _ => {} }"), "line 3: a `match` guard may not contain an operation");
    rejected_with(&program("let o: Option<u64> = None; match o { Some(mut v) => { store x = v; } _ => {} }"), "line 3: `mut` in a pattern");
    rejected_with(&program("match strange() { 1 => { store x = 1; } _ => {} }"), "line 3: this matches a value across an interleaving point");
    rejected_with(&program("let o: Option<u64> = None; if let Some(v) = o && v > 1 { store x = v; }"), "nest an `if` inside the `if let`");
}

#[test]
fn control_flow_the_model_cannot_follow_is_refused() {
    let program = |body: &str| format!("shared x: u64 = 0;\nproc p {{ let o: Option<u64> = None; loop {{ fetch x += 1;\n{body}\n}} }}");
    rejected_with(&program("let v: u64 = match o { Some(v) => v, None => continue };"), "line 3: `continue` inside an expression");
    rejected_with(&program("let Some(v) = o else { return; };"), "line 3: `return` inside an expression");
    rejected_with(&program("let v: u64 = o?;"), "line 3: `?` inside an expression");
    rejected_with(&program("if true { let v: u64 = match o { Some(v) => v, None => break }; }"), "line 3: `break` inside an expression");
    rejected_with(&program("aux { if true { break; } }"), "line 3: aux code may not `break` out of its block");
    compiles(&program("let v: u64 = (|| -> Option<u64> { Some(o? + 1) })().unwrap_or(0); let w: u64 = loop { if v == 0 { break 1; } };"));
}

#[test]
fn a_destructured_name_does_not_cross_an_interleaving_point() {
    rejected_with("shared x: u64 = 0;\nproc p { let v: u64 = 1; let (v, w) = (2u64, 3u64); store x = v; }", "`v` is bound by a pattern and read at line 2, after an interleaving point");
    compiles("shared x: u64 = 0;\nproc p { let (v, w) = (2u64, 3u64); let sum: u64 = v + w; store x = sum; }");
    compiles("shared x: u64 = 0;\nproc p { let ((mut v, _), w): ((u64, bool), u8) = ((2, true), 3); store x = 0; v += w as u64; store x = v; }");
}

#[test]
fn renaming_a_local_spares_fields_methods_and_ordinary_strings() {
    let rename = |text: &str| lexer::pretty(&crate::rename::rename(&lexer::lex(text).unwrap(), "v", "w"));
    assert_eq!(rename("v + a.v + a.v() + v::f() + S { v: v, u }"), "w + a.v + a.v() + v::f() + S { v : w, u }");
    assert_eq!(rename("let s = S { v }; if a == B { v }"), "let s = S { v : w }; if a == B { w }");
    assert_eq!(rename("println!(\"{v} {{v}} {v:>3} {}\", \"{v}\"); f(\"{v}\")"), "println!(\"{w} {{v}} {w:>3} {}\", \"{v}\"); f(\"{v}\")");
    assert_eq!(rename("assert!(v > 0, \"{v:?}\"); xs.map(|v| v + 1)"), "assert!(w > 0, \"{w:?}\"); xs.map(| w | w + 1)");
}

#[test]
fn a_function_with_operations_is_inlined_into_each_process_that_calls_it() {
    let (native_rs, model_rs) = compiles(
        "shared x: u64 = 0;\nfn add(by: u64) -> u64 { let old = fetch x += by; old + by }\nfn pure(v: u64) -> u64 { v }\n\
         proc p { let old: u64 = 3; let new = add(old); let kept = pure(new); assert!(kept == old); }",
    );
    for rs in [&native_rs, &model_rs] {
        assert!(!rs.contains("fn add") && rs.contains("fn pure"), "{rs}");
    }
    assert!(native_rs.contains("add_old + add_by"), "its locals are its own:\n{native_rs}");
    assert!(model_rs.contains("ops::add(::danger_rt::check::ops::val(add_old), ::danger_rt::check::ops::val(add_by))"), "its locals are its own, checked in the model:\n{model_rs}");
    assert!(!native_rs.contains("__dg_ret"), "one value at the end needs no slot:\n{native_rs}");
}

#[test]
fn a_function_that_cannot_be_inlined_is_refused_by_name_at_the_call() {
    let program = |function: &str, call: &str| format!("shared x: u64 = 0;\n{function}\nproc p {{\n{call}\n}}");
    for (function, call, why) in [
        ("fn f(n: u64) { if n > 0 { store x = n; f(n - 1); } }", "f(3);", "it is recursive"),
        ("fn f(n: u64) { store x = n; g(n); } fn g(n: u64) { if n > 0 { f(n - 1); } }", "f(3);", "it is recursive"),
        ("fn f<T>(n: T) { store x = 1; }", "f(3u64);", "it is generic"),
        ("fn f(n: &mut u64) { *n = load x; }", "let mut n: u64 = 0; f(&mut n);", "its parameter `n` is a reference"),
        ("fn f() -> &'static u64 { store x = 1; &3 }", "let n: u64 = *f();", "it returns a reference"),
        ("fn f((a, b): (u64, u64)) { store x = a + b; }", "f((1, 2));", "a parameter is a pattern"),
        ("#[model] fn f() { store x = 1; }", "f();", "it is `model`"),
        ("fn f() { store x = 1; }", "f(1);", "it takes 0 arguments and this call passes 1"),
        ("fn f(c: bool) -> u64 { if c { load x } else { store x = 1; } }", "let n = f(true);", "a branch of it ends without a value"),
    ] {
        let error = rejected(&program(function, call));
        assert!(error.contains("line 4: `f` contains operations") && error.contains(why), "expected `{why}` in: {error}");
    }
    rejected_with(&program("fn f() -> bool { load x == 0 }", "let c: bool = true; let o: Option<bool> = c.then(|| f());"), "line 4: `f` sits inside a closure");
    rejected_with(&program("fn f() -> bool { load x == 0 }", "aux { assert!(f()); }"), "line 4: `aux` code may not contain an operation");
    rejected_with("shared x: u64 = 0;\nfn f() -> bool { load x == 0 }\nproc p { }\ninvariant i: f();", "line 4: `f` contains an operation, so a predicate cannot call it");
    compiles(&program("fn f(n: u64) { if n > 0 { store x = n; f(n - 1); } }", "store x = 1;"));
    rejected_with(&program("struct S; impl S { fn f(&self) { store x = 1; } }", "S.f();"), "line 2: `store` is an operation inside a method");
}

#[test]
fn a_shared_struct_is_one_shared_item_per_field() {
    let (native_rs, model_rs) = compiles(
        "struct Q { #[align(64)] head: Atomic<u64>, m: Mutex<(u64, u64)> }\nshared q: Q = Q { head: Atomic::new(4), m: Mutex::new((1, 2)) };\n\
         proc p { let v = load q.head; lock g = q.m { g.0 = v; } }\ninvariant i: q.head == 4;\ntransition t: q.head >= old.q.head;",
    );
    assert!(native_rs.contains("pub q_head: __Aligned_q_head<std::sync::atomic::AtomicU64>,"), "{native_rs}");
    assert!(native_rs.contains("std::sync::Mutex::new(( 1 , 2 ))"), "the value alone:\n{}", native_rs.lines().filter(|l| l.contains("q_m")).collect::<String>());
    assert!(model_rs.contains("q_head >= old . q_head"), "old reads the field:\n{}", model_rs.lines().filter(|l| l.contains("q_head")).collect::<String>());
}

#[test]
fn a_shared_struct_is_used_only_through_its_atomic_fields() {
    let program = |rest: &str| format!("struct Q {{ head: Atomic<u64> }}\nshared q: Q = Q {{ head: Atomic::new(0) }};\nshared qs: [Q; 2] = [Q {{ head: Atomic::new(0) }}; 2];\n{rest}");
    rejected_with(&program("proc p { let v = q; }"), "line 4: shared `q` is a struct: name one of its fields (head), as `q.head`");
    rejected_with(&program("proc p { let v = load qs.head; }"), "as `qs[i].head`");
    rejected_with(&program("proc p { let v = load q.tail; }"), "line 4: shared `q` is a struct");
    rejected_with(&program("proc p { let v: u64 = q.head; }"), "line 4: shared `q_head` is used outside an atomic operation");
    rejected_with(&program("fn f(x: Q) { }\nproc p { }"), "line 4: `Q` is the type of a `shared` item");
    rejected_with("struct Q { head: u64 }\nshared q: Q = Q { head: 0 };\nproc p { }", "line 1: `Q` is shared, so its field `head` must be an `Atomic<T>`");
    rejected_with("struct Q { a: Atomic<u64>, b: Atomic<u64> }\nshared q: Q = Q { a: Atomic::new(0) };\nproc p { }", "line 2: the initial `Q` gives `b` no value");
    rejected_with("struct Q { a: Atomic<u64> }\n#[align(64)] shared q: Q = Q { a: Atomic::new(0) };\nproc p { }", "write `#[align(N)]` on the fields of `Q`");
    let error = rejected("struct Q { a: [Atomic<u64>; 2] }\nshared qs: [Q; 2] = [Q { a: [Atomic::new(0); 2] }; 2];\nproc p { }");
    assert!(error.contains("line 2: `qs` is an array of `Q`, whose field `a` is an array too"), "{error}");
}

#[test]
fn an_array_of_locks_remembers_the_element_it_locked() {
    let program = |body: &str| format!("shared ms: [Mutex<u64>; 2] = [0; 2];\nshared m: Mutex<u64> = 0;\nproc p {{ let mut i: usize = 0;\n{body}\n}}");
    let (native_rs, model_rs) = compiles(&program("lock g = ms[i] { i = 1; *g = 2; }"));
    assert!(native_rs.contains("let __at_g: usize = ( i ) as usize;") && native_rs.contains("__g.ms[__at_g].lock()"), "{native_rs}");
    assert!(model_rs.contains("0 => { g.m__owner = None; }") && model_rs.contains("1 => { g.ms__owner[lock / 2] = None; }"), "{model_rs}");
    let (native_rs, _) = compiles(&program("lock g = ms[i] { *g = 1; } lock g = ms[1 - i] { *g = 2; } lock g_2 = ms[i] { *g_2 = 3; }"));
    for name in ["__at_g", "__at_g_2", "__at_g_2_2"] {
        assert!(native_rs.contains(&format!("__g.ms[{name}].lock()")), "{name}: {native_rs}");
    }
    let (native_rs, _) = compiles(&format!("{}\nproc q {{ lock g = ms[1] {{ *g = 3; }} }}", program("lock g = ms[i] { *g = 1; }")));
    assert!(!native_rs.contains("__at_g_2"), "{native_rs}");
    rejected_with(&program("lock g = ms { }"), "`ms` is an array of locks: index it");
    rejected_with(&program("lock g = m[0] { }"), "`m` is not an array");
    rejected_with("shared ms: [Mutex<u64>; 2] level 1 = [0; 2];\nproc p { lock a = ms[0] { lock b = ms[1] { } } }", "the elements of a leveled array are held one at a time");
}

#[test]
fn a_predicate_asks_a_process_only_what_it_answers() {
    rejected_with("proc p { }\nproc w[i in 0..2] { }\ninvariant i: w[0].enabled();", "line 3: a process has no `enabled()`");
    rejected_with("proc p { }\ninvariant i: true ||\n p.enabled();", "line 3: a process has no `enabled()`");
    let (_, model_rs) = compiles("proc p { label a; }\nproperty ends: eventually p.done();");
    assert!(model_rs.contains("fn done(&self) -> bool { self.first().unwrap().done() }"), "{model_rs}");
}

#[test]
fn line_marks_reach_only_the_programs_that_ask_for_them() {
    let tokens = lexer::lex("a +\nb").unwrap();
    assert_eq!(lexer::render(&tokens), "a + b");
    assert_eq!(lexer::with_line_marks(|| lexer::render(&tokens)), "/*dg:1*/ a + /*dg:2*/ b");
    assert_eq!(lexer::render(&tokens), "a + b");
}

#[test]
fn a_fetch_that_only_chooses_a_lock_is_observed() {
    let program = |index: &str| parser::parse(lexer::lex(&format!(
        "shared t: u64 = 0;\nshared ms: [Mutex<u64>; 2] = [0; 2];\n\
         proc a {{ for _ in 0u64..9 {{ fetch t += 1; }} }}\n\
         proc b {{ loop {{ let k = fetch t += 0; lock g = ms[{index}] {{ *g += 1; }} }} }}"
    )).unwrap()).unwrap();
    let chosen = program("k as usize % 2");
    assert!(crate::flow::Flow::of(&chosen, &[]).awaited("t"));
    assert!(crate::reduction::find(&chosen, &chosen.procs[0], &chosen.procs[0].body[0]).is_empty());
    let ignored = program("0");
    assert!(!crate::flow::Flow::of(&ignored, &[]).observed("t"));
    assert_eq!(crate::reduction::find(&ignored, &ignored.procs[0], &ignored.procs[0].body[0]).len(), 1);
}

#[test]
fn an_arm_never_binds_the_name_of_a_let() {
    let program = parser::parse(
        lexer::lex(
            "shared x: u64 = 0;\nshared y: u64 = 0;\n\
             proc a { if true { let v: u64 = load y; store y = v; } match load x { v => { store y = v; } } }",
        )
        .unwrap(),
    )
    .unwrap();
    let mut arms = Vec::new();
    crate::ast::walk(&program.procs[0].body, &mut |s| {
        if let crate::ast::StmtKind::Match { arms: found, .. } = &s.kind {
            arms.extend(found.iter().map(|(pattern, _)| lexer::render(pattern)));
        }
    });
    assert_eq!(arms, ["v__2"]);
}

#[test]
fn aux_code_copies_only_the_real_locals_it_could_move() {
    let text = "param N: usize = 2; shared f: [u64; N] = [0; N]; aux w: [u64; N] = [0; N]; aux names: Vec<u64> = Vec::new();\n\
                proc p[i in 0..N] { let ns: Vec<u64> = Vec::new(); let k: u64 = 1; store f[i] = 1; aux { names = ns; w[i] += k; } }";
    let mut program = crate::parser::parse(crate::lexer::lex(text).unwrap()).unwrap().for_build(crate::ast::Only::Model);
    let constraints = program.apply_model(None).unwrap();
    let (symbols, infos) = crate::sema::analyze(&program).unwrap();
    let code = crate::model::generate(&program, &symbols, &infos, &constraints, "t").unwrap();
    // A move into aux state takes a copy, so the frame keeps its vector.
    assert!(code.contains("let ns = ns.clone();"), "{code}");
    // The index and other words are read as they are: no copy, and the processes stay interchangeable.
    assert!(!code.contains("let i = i.clone();") && !code.contains("let k = k.clone();"), "{code}");
    assert!(code.contains("fn interchangeable"), "{code}");
}

#[test]
fn processes_that_can_learn_their_index_are_not_interchangeable() {
    let relabels = |body: &str, rest: &str| {
        let text = format!(
            "param N: usize = 3; shared x: u64 = 0; shared f: [u64; N] = [0; N]; shared m: Mutex<u64> = 0;\n\
             aux w: [u64; N] = [0; N]; proc p[i in 0..N] {{ {body} }} {rest}"
        );
        let mut program = crate::parser::parse(crate::lexer::lex(&text).unwrap()).unwrap().for_build(crate::ast::Only::Model);
        let constraints = program.apply_model(None).unwrap();
        let (symbols, infos) = crate::sema::analyze(&program).unwrap();
        crate::model::generate(&program, &symbols, &infos, &constraints, "t").unwrap().contains("fn interchangeable")
    };
    for body in [
        "fetch x += 1;",
        "store f[i] = 1; aux { w[i] += 1; }",
        "lock g = m { *g += 1; aux { w[i as usize] = *g; } }",
        "let v = load x; assert!(v < 9, \"worker {i}\"); log!(\"{i}\", i);",
    ] {
        assert!(relabels(body, ""), "{body}");
        assert!(relabels(body, "invariant a: f[0] <= f[2] && !p[1].done();"), "{body}");
    }
    for body in [
        "store x = i as u64;",
        "store f[i] = i as u64;",
        "store f[i] = 1; let v = load f[0]; store x = v;",
        "store f[N - 1 - i] = 1;",
        "if i == 0 { fetch x += 1; }",
        "aux { w[i] = w.iter().sum::<u64>() + 1; }",
        "aux { let k = i; w[k] += 1; }",
        "aux { let s = format!(\"{i}\"); w[i] = s.len() as u64; }",
        "store x = me.index() as u64;",
        "store@relaxed x = 1;",
    ] {
        assert!(!relabels(body, ""), "{body}");
    }
    assert!(!relabels("store f[i] = 1;", "proc q { let v = load f[1]; store x = v; }"));
    assert!(!relabels("store f[i] = 1;", "model { constraint f[1] == 0; }"));
    assert!(!relabels("lock g = locks[i] { *g += 1; }", "shared locks: [Mutex<u64>; N] = [0; N];"));
    assert!(relabels("bump();", "fn bump() { fetch x += 1; }"));
    assert!(!relabels("put(i as u64);", "fn put(v: u64) { store x = v; }"));
    assert!(relabels("store f[i] = 1;", "model { constraint x == 0; }"));
}

#[test]
fn a_param_may_have_any_name_but_the_two_that_mean_a_process() {
    for name in ["me", "pid"] {
        rejected_with(&format!("param {name}: u64 = 1;\nshared n: u64 = 0;\nproc p {{ store n = {name}; }}\ninvariant s: n < 9;"), "call the param something else");
    }
}

#[test]
fn lowered_for_wildcard_lock_store_and_bitwise_not_compile_and_interpret() {
    let judge = |source: &str| {
        let (_, model_rs) = compiles(source);
        let program = parser::parse(lexer::lex(source).unwrap()).unwrap().for_build(Only::Model);
        let out = crate::audit::judged(&program).unwrap_or_else(|e| panic!("interpreter failed on:\n{source}\nerror: {e}"));
        assert!(out.contains("pass"), "expected pass in `{out}` for:\n{source}");
        model_rs
    };

    let for_wild = judge("shared n: u64 = 0;\nproc p { for _ in 0u64..5 { fetch n += 1; } }\ninvariant bound: n <= 5;\n");
    assert!(for_wild.contains("__dg_for_"), "expected synthetic hoisted loop var");

    judge("use std::sync::Mutex;\nshared m: Mutex<u8> = 7;\nshared x: u8 = 0;\nproc p { lock g = m { store x = *g; } }\ninvariant ok: x == 0 || x == 7;\n");
    judge("shared done: u8 = 0;\nproc a { send to b: 1u8; }\nproc b mailbox<u8> { receive { v => { store done = v; } } }\ninvariant ok: done == 0 || done == 1;\n");
    judge("shared x: u64 = 0;\nproc p { let v: u64 = 0x1ff; let m = !255u64; store x = v & m; }\ninvariant ok: x == 0 || x == 0x100;\n");
    judge("shared x: u64 = 0;\nproc p { let v: u64 = 0x1ff; let m = !255; store x = v & m; }\ninvariant ok: x == 0 || x == 0x100;\n");
    judge("shared ok_flag: bool = false;\nproc p { let f: bool = false; let g = !f; let h = !false; if g && h { store ok_flag = true; } }\ninvariant ok: ok_flag || !ok_flag;\n");
}

#[test]
fn a_hoisted_local_is_rejected_after_its_block_ends() {
    rejected_with(
        "shared a: u8 = 0;\nproc p { { let x: u8 = load a; } store a = x; }\ninvariant ok: a == 0;\n",
        "`x` is not in scope here",
    );
    // Still allowed when an outer `x` is in scope, or when used inside its own block.
    compiles("shared a: u8 = 0;\nproc p { let x: u8 = 1; { let x: u8 = load a; } store a = x; }\ninvariant ok: a <= 1;\n");
    compiles("shared a: u8 = 0;\nproc p { { let x: u8 = load a; store a = x; } }\ninvariant ok: a == 0;\n");
}

#[test]
fn a_byte_literal_is_one_token_and_prints_back_whole() {
    let tokens = crate::lexer::lex("pub fn f(x: u8) -> bool { x == b'_' || x == b'\\n' || x == b'\\'' }").unwrap();
    for text in [crate::lexer::render(&tokens), crate::lexer::pretty(&tokens)] {
        assert!(text.contains("b'_'") && text.contains("b'\\n'") && text.contains("b'\\''"), "{text}");
        assert!(!text.contains("b '"), "a byte literal split in two: {text}");
    }
}

fn run_local_check(name: &str, source: &str) -> (i32, usize, String) {
    let dir = tempfile_dir(name);
    let file = dir.join(format!("{name}.dg"));
    std::fs::write(&file, source).unwrap();
    let loaded = crate::Source::load(&file).unwrap();
    let bin = loaded.checker(None, &[], crate::Tier::Quick).unwrap();
    let output = std::process::Command::new(&bin).arg("--no-symmetry").output().unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let states = stdout
        .lines()
        .find_map(|l| l.trim_start().strip_prefix("explored ")?.split_whitespace().next()?.parse().ok())
        .unwrap_or(0);
    (output.status.code().unwrap_or(-1), states, stdout)
}

#[test]
fn dead_local_and_same_step_choose_elimination_reduces_states_and_preserves_verdicts() {
    // 1. Structural check on generated __workerLocals:
    //    - `chosen` (same-step choose -> store) and `same_step` (read only in same block) are omitted.
    //    - `across` (live across a yield boundary, dead at later boundaries) stays in the struct with
    //      dead-boundary zeroing (`if matches!(__pc, ...)`).
    //    - `claimed_v` (referenced by an invariant) stays in the struct without dead-boundary zeroing.
    let structural = r#"
shared a: u8 = 0;
shared b: u8 = 0;
shared c: u8 = 0;
proc worker[i in 0..2] {
    let chosen: u8 = choose(0..4);
    store a = chosen;
    let same_step: u8 = load b;
    if same_step > 10 { store b = 1; }
    let across: u8 = load a;
    let claimed_v: u8 = load b;
    store c = across;
    load b;
}
invariant pin: forall w in worker { w.claimed_v < 99 };
"#;
    let (_, model_rs) = compiles(structural);
    let struct_start = model_rs.find("pub struct __workerLocals").expect("worker locals struct");
    let struct_end = struct_start + model_rs[struct_start..].find("\n}\n").expect("end of struct");
    let struct_def = &model_rs[struct_start..struct_end];
    assert!(!struct_def.contains("pub chosen:"), "same-step choose local should be omitted:\n{struct_def}");
    assert!(!struct_def.contains("pub same_step:"), "same-step local should be omitted:\n{struct_def}");
    assert!(struct_def.contains("pub across:"), "cross-step local must stay in struct:\n{struct_def}");
    assert!(struct_def.contains("pub claimed_v:"), "invariant-referenced local must stay in struct:\n{struct_def}");
    assert!(model_rs.contains("__L.across = if matches!(__pc,"), "dead-boundary zeroing expected for `across`");
    assert!(model_rs.contains("__L.claimed_v = claimed_v;"), "claimed local must never be zeroed");

    // 2. Measurable state-count reduction on a multi-actor looping `choose(..)` model.
    let multi_actor = r#"
shared a: u8 = 0;
shared b: u8 = 0;
proc worker[i in 0..3] {
    loop {
        let x: u8 = choose(0..4);
        store a = x;
        let y: u8 = load b;
        if y > 10 { store b = 1; }
    }
}
invariant bounded: a < 4;
"#;
    let pinned_baseline = format!("{multi_actor}invariant pin: forall w in worker {{ w.x < 99 && w.y < 99 }};\n");
    let (code_red, states_red, out_red) = run_local_check("dead_local_reduced", multi_actor);
    let (code_pin, states_pin, out_pin) = run_local_check("dead_local_pinned", &pinned_baseline);
    assert_eq!(code_red, 0, "reduced model should pass:\n{out_red}");
    assert_eq!(code_pin, 0, "pinned baseline should pass:\n{out_pin}");
    assert!(
        states_red * 10 < states_pin,
        "expected >10x state reduction from same-step choose/dead-local elimination (reduced={states_red}, pinned={states_pin})"
    );

    // 3. Soundness: counterexample is still found when a same-step choose can break an invariant.
    let buggy_choose = r#"
shared a: u8 = 0;
proc worker[i in 0..2] {
    loop {
        let x: u8 = choose(0..5);
        store a = x;
    }
}
invariant bounded: a < 4;
"#;
    let (code_bug, _, out_bug) = run_local_check("dead_local_buggy", buggy_choose);
    assert_eq!(code_bug, 1, "buggy choose model must still fail:\n{out_bug}");
    assert!(out_bug.contains("bounded"), "expected `bounded` failure:\n{out_bug}");

    // 4. Soundness: a local read across a yield boundary retains its exact value.
    let cross_step = r#"
shared a: u8 = 0;
shared b: u8 = 0;
proc p {
    let v: u8 = choose(1..4);
    store a = v;
    load b;
    aux { assert!(v >= 1 && v < 4); }
    store b = v;
}
invariant ok: b == 0 || b == a;
"#;
    let (code_cross, _, out_cross) = run_local_check("dead_local_cross", cross_step);
    assert_eq!(code_cross, 0, "cross-step local model should pass:\n{out_cross}");
}

/// A string names variables in braces, and what it prints may be stored.
#[test]
fn a_local_that_only_a_string_reads_is_kept() {
    for (k, text) in [r#"format!("{x}")"#, r#"format!("{:>x$}", 7).len().to_string()"#].iter().enumerate() {
        let source = format!(
            "shared total: u64 = 0;\nshared seen: u64 = 0;\nproc a {{\n    let x: usize = choose(1..4);\n    let t: u64 = load total;\n    store total = t + 1;\n    let text: String = {text};\n    store seen = text.parse::<u64>().unwrap();\n}}\ninvariant small: seen < 3;\n"
        );
        let (code, _, out) = run_local_check(&format!("read_by_a_string_{k}"), &source);
        assert_eq!(code, 1, "{out}");
        assert!(out.contains("INVARIANT VIOLATED: `small`"), "{out}");
    }
}

#[test]
fn tuple_and_generic_structs_with_large_arrays_compile_and_check() {
    let source = r#"
struct TupleBuf([u64; 40], u64);
struct GenBuf<T> {
    items: [T; 40],
    count: usize,
}
struct GenTuple<T>([T; 40]);

shared done: u64 = 0;

proc worker {
    let mut tb: TupleBuf = TupleBuf::default();
    tb.0[39] = 7;
    tb.1 = 1;
    let mut gb: GenBuf<u64> = GenBuf::default();
    gb.items[39] = tb.0[39];
    gb.count = 40;
    let gt: GenTuple<u64> = GenTuple::default();
    store done = gb.items[39] + tb.1 + gt.0[0];
}

invariant ok: done == 0 || done == 8;
"#;
    let (native_rs, model_rs) = compiles(source);
    for rs in [&native_rs, &model_rs] {
        assert!(rs.contains("impl Default for TupleBuf"), "missing TupleBuf Default:\n{rs}");
        assert!(rs.contains("impl<T> Default for GenBuf<T> where T: Default"), "missing GenBuf Default:\n{rs}");
        assert!(rs.contains("impl<T> Default for GenTuple<T> where T: Default"), "missing GenTuple Default:\n{rs}");
        assert!(rs.contains("std::array::from_fn"), "expected from_fn in Default impls:\n{rs}");
    }
    let (code, _, out) = run_local_check("large_array_tuple_and_generic_structs", source);
    assert_eq!(code, 0, "expected check to pass:\n{out}");
}

#[test]
fn aux_block_borrows_read_only_local_and_clones_moved_local() {
    let source = r#"
shared step: u64 = 0;
aux last_len: usize = 0;
aux names: Vec<u64> = Vec::new();

proc worker {
    let ns: Vec<u64> = vec![1, 2, 3];
    store step = 1;
    aux { last_len = ns.len(); }
    store step = 2;
    aux { names = ns; }
    store step = ns.len() as u64;
}

invariant ok: step <= 3 && last_len <= 3 && names.len() <= 3;
"#;
    let (_, model_rs) = compiles(source);
    assert!(
        model_rs.contains("let ns = &ns; { last_len = ns . len () ; }")
            || model_rs.contains("let ns = &ns; "),
        "read-only aux block should borrow `ns` without cloning:\n{model_rs}"
    );
    assert!(
        model_rs.contains("let ns = ns.clone(); "),
        "moving aux block should still clone `ns`:\n{model_rs}"
    );
    // Exactly one clone (for `names = ns`) and one borrow (for `ns.len()`).
    assert_eq!(model_rs.matches("let ns = &ns;").count(), 1, "expected 1 borrow of ns:\n{model_rs}");
    assert_eq!(model_rs.matches("let ns = ns.clone();").count(), 1, "expected 1 clone of ns:\n{model_rs}");

    let (code, _, out) = run_local_check("aux_borrow_vs_clone", source);
    assert_eq!(code, 0, "expected check to pass:\n{out}");
}
