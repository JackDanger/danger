// Per-function SMT Translation Validation (`mir-llvm --verify-codegen`).
//
// Proves semantic refinement across two stages using Z3 bitvector/array SMT queries:
//   1. `ir_tv`:  MIR-emitted unoptimized LLVM IR (`IR_unopt`, with `.pfacts` preconditions)
//                ⊑ post-`opt -O3` LLVM IR (`IR_opt`).
//   2. `asm_tv`: post-`opt -O3` LLVM IR (`IR_opt`)
//                ⊑ emitted native AArch64 / x86-64 assembly (`Asm`).
//
// Backed by the AnTT composition theorem `proofs/src/TranslationValidation.antt`
// (`tv_composition_sound`: `MIR ⊑ IR_opt` ∧ `IR_opt ⊑ Asm` → `MIR ⊑ Asm`).

pub mod asm_tv;
pub mod ir_tv;

use crate::proofs::{FnProofFacts, ProofFacts};
use crate::sha256;
use crate::target::Target;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::Instant;

pub const TVCERT_SCHEMA: &str = "danger-tvcert/v1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Z3Verdict {
    Unsat,
    Sat(String),
    Unknown(String),
}

/// Locate Z3 (`DANGER_Z3` env var, else `z3` on PATH, else Homebrew default).
pub fn find_z3() -> String {
    if let Ok(path) = std::env::var("DANGER_Z3") {
        if !path.is_empty() {
            return path;
        }
    }
    if Path::new("/opt/homebrew/bin/z3").is_file() {
        return "/opt/homebrew/bin/z3".to_string();
    }
    "z3".to_string()
}

/// Run a single SMT-LIB2 script through Z3 (`-in -smt2`) and return `Unsat`, `Sat(model)`, or `Unknown`.
pub fn run_z3_check(smt2: &str) -> Result<Z3Verdict, String> {
    let z3 = find_z3();
    let mut child = Command::new(&z3)
        .args(["-in", "-smt2", "-T:60"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to launch Z3 ({z3}): {e}"))?;
    {
        let stdin = child.stdin.as_mut().ok_or("failed to open Z3 stdin")?;
        stdin
            .write_all(smt2.as_bytes())
            .map_err(|e| format!("failed to write SMT-LIB2 to Z3: {e}"))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting on Z3: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
    let first_line = stdout.lines().next().unwrap_or("").trim();
    match first_line {
        "unsat" => Ok(Z3Verdict::Unsat),
        "sat" => Ok(Z3Verdict::Sat(stdout)),
        "unknown" | "timeout" => Ok(Z3Verdict::Unknown(stdout)),
        _ => Err(format!(
            "Z3 returned unexpected output (exit={:?}): stdout={stdout:?} stderr={stderr:?}",
            out.status.code()
        )),
    }
}

#[derive(Clone, Debug)]
pub struct FnTvResult {
    pub name: String,
    pub ir_tv_status: String,
    pub asm_tv_status: String,
    pub z3_queries: usize,
    pub elapsed_ms: u128,
}

#[derive(Clone, Debug)]
pub struct TvCertificate {
    pub schema: String,
    pub target: String,
    pub unopt_ir_sha256: String,
    pub opt_ir_sha256: String,
    pub obj_sha256: String,
    pub functions: Vec<FnTvResult>,
    pub overall_digest: String,
}

impl TvCertificate {
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        out.push_str("{\n");
        out.push_str(&format!("  \"schema\": \"{}\",\n", self.schema));
        out.push_str(&format!("  \"target\": \"{}\",\n", self.target));
        out.push_str(&format!("  \"unopt_ir_sha256\": \"{}\",\n", self.unopt_ir_sha256));
        out.push_str(&format!("  \"opt_ir_sha256\": \"{}\",\n", self.opt_ir_sha256));
        out.push_str(&format!("  \"obj_sha256\": \"{}\",\n", self.obj_sha256));
        out.push_str("  \"functions\": [\n");
        for (i, f) in self.functions.iter().enumerate() {
            let comma = if i + 1 < self.functions.len() { "," } else { "" };
            out.push_str(&format!(
                "    {{\"name\": \"{}\", \"ir_tv\": \"{}\", \"asm_tv\": \"{}\", \"z3_queries\": {}, \"elapsed_ms\": {}}}{comma}\n",
                escape_json(&f.name),
                escape_json(&f.ir_tv_status),
                escape_json(&f.asm_tv_status),
                f.z3_queries,
                f.elapsed_ms,
            ));
        }
        out.push_str("  ],\n");
        out.push_str(&format!("  \"overall_digest\": \"{}\"\n", self.overall_digest));
        out.push_str("}\n");
        out
    }
}

fn escape_json(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

/// Promote specified `define internal ... @NAME(` functions to non-internal `noinline`
/// in a temporary copy of the LLVM IR so `clang -O3` optimizes each function's body
/// without deleting or inlining it away before per-function TV.
pub fn promote_functions_for_tv(ir: &str, target_fns: &[String]) -> String {
    let mut out = String::with_capacity(ir.len() + 256);
    for line in ir.lines() {
        let mut rewritten = line.to_string();
        if line.starts_with("define ") {
            if let Some(name) = ir_tv::extract_defined_fn_name(line) {
                let matches = target_fns.is_empty()
                    || target_fns.iter().any(|t| name == *t || name.contains(t.as_str()));
                if matches {
                    if rewritten.starts_with("define internal ") {
                        rewritten = rewritten.replacen("define internal ", "define ", 1);
                    } else if rewritten.starts_with("define private ") {
                        rewritten = rewritten.replacen("define private ", "define ", 1);
                    }
                    if !rewritten.contains("noinline") {
                        if let Some(idx) = rewritten.rfind('{') {
                            rewritten.insert_str(idx, "noinline ");
                        }
                    }
                }
            }
        }
        out.push_str(&rewritten);
        out.push('\n');
    }
    out
}

/// Run end-to-end per-function SMT Translation Validation (`IR_unopt ⊑ IR_opt ⊑ Asm`)
/// on `unopt_ll_path` at `-O3`, returning a signed `TvCertificate` and writing `<output>.tvcert.json`.
pub fn verify_codegen_file(
    unopt_ll_path: &Path,
    target: Target,
    proof_facts: &ProofFacts,
    filter_fns: &[String],
) -> Result<TvCertificate, String> {
    let unopt_ir_raw = std::fs::read_to_string(unopt_ll_path)
        .map_err(|e| format!("cannot read {}: {e}", unopt_ll_path.display()))?;
    let unopt_ir_sha256 = sha256::hex_digest(unopt_ir_raw.as_bytes());

    // Discover target functions: either explicit filter, or functions mentioned in proof_facts,
    // or all non-intrinsic defined functions in the module.
    let all_defined = ir_tv::list_defined_functions(&unopt_ir_raw);
    let target_fns: Vec<String> = if !filter_fns.is_empty() {
        all_defined
            .into_iter()
            .filter(|name| filter_fns.iter().any(|f| name == f || name.contains(f.as_str())))
            .collect()
    } else {
        let pfact_names = proof_facts.target_names();
        if !pfact_names.is_empty() {
            all_defined
                .into_iter()
                .filter(|name| pfact_names.iter().any(|p| name == p || name.contains(p.as_str())))
                .collect()
        } else {
            all_defined
        }
    };
    if target_fns.is_empty() {
        return Err("verify-codegen: no matching functions found in LLVM IR".to_string());
    }

    // Create temp directory for -O3 IR and native object compilation.
    let stamp = std::process::id();
    let tmp_dir = std::env::temp_dir().join(format!("mir-llvm-tv-{stamp}"));
    std::fs::create_dir_all(&tmp_dir)
        .map_err(|e| format!("cannot create {}: {e}", tmp_dir.display()))?;
    let tv_unopt_path = tmp_dir.join("tv_unopt.ll");
    let tv_opt_path = tmp_dir.join("tv_opt.ll");
    let tv_obj_path = tmp_dir.join("tv_opt.o");

    let promoted_ir = promote_functions_for_tv(&unopt_ir_raw, &target_fns);
    std::fs::write(&tv_unopt_path, &promoted_ir)
        .map_err(|e| format!("cannot write {}: {e}", tv_unopt_path.display()))?;

    // Compile to -O3 LLVM IR
    let opt_status = Command::new("clang")
        .args([
            "-O3",
            "-S",
            "-emit-llvm",
            "-Wno-override-module",
            tv_unopt_path.to_str().unwrap(),
            "-o",
            tv_opt_path.to_str().unwrap(),
        ])
        .output()
        .map_err(|e| format!("failed to run clang -O3 -emit-llvm: {e}"))?;
    if !opt_status.status.success() {
        return Err(format!(
            "clang -O3 -emit-llvm failed: {}",
            String::from_utf8_lossy(&opt_status.stderr)
        ));
    }

    // Compile to native -O3 object file
    let obj_status = Command::new("clang")
        .args([
            "-O3",
            "-c",
            "-Wno-override-module",
            tv_opt_path.to_str().unwrap(),
            "-o",
            tv_obj_path.to_str().unwrap(),
        ])
        .output()
        .map_err(|e| format!("failed to run clang -O3 -c: {e}"))?;
    if !obj_status.status.success() {
        return Err(format!(
            "clang -O3 -c failed: {}",
            String::from_utf8_lossy(&obj_status.stderr)
        ));
    }

    let opt_ir = std::fs::read_to_string(&tv_opt_path)
        .map_err(|e| format!("cannot read {}: {e}", tv_opt_path.display()))?;
    let obj_bytes = std::fs::read(&tv_obj_path)
        .map_err(|e| format!("cannot read {}: {e}", tv_obj_path.display()))?;
    let opt_ir_sha256 = sha256::hex_digest(opt_ir.as_bytes());
    let obj_sha256 = sha256::hex_digest(&obj_bytes);

    let disasm = asm_tv::disassemble_object(&tv_obj_path)?;

    let mut results = Vec::new();
    for fn_name in &target_fns {
        let started = Instant::now();
        let facts = proof_facts.lookup_by_name_substring(fn_name);
        let ir_status = ir_tv::verify_ir_refinement(&promoted_ir, &opt_ir, fn_name, facts.as_ref())?;
        let asm_status =
            asm_tv::verify_asm_refinement(&opt_ir, &disasm, fn_name, target, facts.as_ref())?;
        let elapsed_ms = started.elapsed().as_millis();
        results.push(FnTvResult {
            name: fn_name.clone(),
            ir_tv_status: ir_status,
            asm_tv_status: asm_status,
            z3_queries: 2,
            elapsed_ms,
        });
    }

    let _ = std::fs::remove_dir_all(&tmp_dir);

    let mut digest_input = format!("{TVCERT_SCHEMA}|{unopt_ir_sha256}|{opt_ir_sha256}|{obj_sha256}");
    for r in &results {
        digest_input.push_str(&format!("|{}={}:{}", r.name, r.ir_tv_status, r.asm_tv_status));
    }
    let overall_digest = sha256::hex_digest(digest_input.as_bytes());

    let cert = TvCertificate {
        schema: TVCERT_SCHEMA.to_string(),
        target: format!("{target:?}"),
        unopt_ir_sha256,
        opt_ir_sha256,
        obj_sha256,
        functions: results,
        overall_digest,
    };

    let mut cert_path = unopt_ll_path.as_os_str().to_os_string();
    cert_path.push(".tvcert.json");
    std::fs::write(&cert_path, cert.to_json())
        .map_err(|e| format!("cannot write {}: {e}", Path::new(&cert_path).display()))?;

    Ok(cert)
}

/// Format `.pfacts` preconditions into SMT-LIB2 `(assert ...)` statements for parameters `arg0..argN`.
pub fn format_pfacts_preconditions(
    facts: Option<&FnProofFacts>,
    params: &[(String, u32)],
) -> String {
    let mut smt = String::new();
    let Some(facts) = facts else {
        return smt;
    };
    for &(idx, fact) in &facts.param_facts {
        let Some((name, bits)) = params.get(idx) else {
            continue;
        };
        match fact {
            crate::proofs::ParamFact::Range(r) => {
                let lo_bv = bv_const(r.lo, *bits);
                let hi_bv = bv_const(r.hi_incl, *bits);
                if r.signed {
                    smt.push_str(&format!("(assert (bvsge {name} {lo_bv}))\n"));
                    smt.push_str(&format!("(assert (bvsle {name} {hi_bv}))\n"));
                } else {
                    smt.push_str(&format!("(assert (bvuge {name} {lo_bv}))\n"));
                    smt.push_str(&format!("(assert (bvule {name} {hi_bv}))\n"));
                }
            }
            crate::proofs::ParamFact::NonZero => {
                let zero = bv_const(0, *bits);
                smt.push_str(&format!("(assert (not (= {name} {zero})))\n"));
            }
            crate::proofs::ParamFact::Pow2 => {
                let zero = bv_const(0, *bits);
                let one = bv_const(1, *bits);
                smt.push_str(&format!("(assert (not (= {name} {zero})))\n"));
                smt.push_str(&format!(
                    "(assert (= (bvand {name} (bvsub {name} {one})) {zero}))\n"
                ));
            }
        }
    }
    smt
}

pub fn bv_const(val: i128, bits: u32) -> String {
    let mask: u128 = if bits >= 128 {
        u128::MAX
    } else {
        (1u128 << bits) - 1
    };
    let u = (val as u128) & mask;
    format!("(_ bv{u} {bits})")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proofs::{FnProofFacts, IntRange, ParamFact};

    #[test]
    fn ir_tv_proves_valid_wal_hash_optimization() {
        let unopt = r#"
define i32 @sqlite_wal_hash(i32 %arg0) {
start:
  %v1 = zext i32 %arg0 to i64
  %v2 = mul i64 %v1, 383
  %v3 = and i64 %v2, 8191
  %v4 = trunc i64 %v3 to i32
  ret i32 %v4
}
"#;
        let opt = r#"
define range(i32 0, 8192) i32 @sqlite_wal_hash(i32 %arg0) {
start:
  %0 = mul i32 %arg0, 383
  %1 = and i32 %0, 8191
  ret i32 %1
}
"#;
        let res = ir_tv::verify_ir_refinement(unopt, opt, "sqlite_wal_hash", None);
        assert_eq!(res.unwrap(), "proved-unsat");
    }

    #[test]
    fn ir_tv_rejects_wrong_constant_tamper() {
        let unopt = r#"
define i32 @sqlite_wal_hash(i32 %arg0) {
start:
  %v1 = mul i32 %arg0, 383
  %v2 = and i32 %v1, 8191
  ret i32 %v2
}
"#;
        let tampered = r#"
define i32 @sqlite_wal_hash(i32 %arg0) {
start:
  %v1 = mul i32 %arg0, 384
  %v2 = and i32 %v1, 8191
  ret i32 %v2
}
"#;
        let err = ir_tv::verify_ir_refinement(unopt, tampered, "sqlite_wal_hash", None).unwrap_err();
        assert!(err.contains("REFUTED"), "expected SAT refutation, got: {err}");
    }

    #[test]
    fn ir_tv_rejects_unsound_nsw_without_precondition_and_proves_with_pfacts() {
        let unopt = r#"
define i32 @inc(i32 %arg0) {
start:
  %r = add i32 %arg0, 1
  ret i32 %r
}
"#;
        let with_nsw = r#"
define i32 @inc(i32 %arg0) {
start:
  %r = add nsw i32 %arg0, 1
  ret i32 %r
}
"#;
        // Without precondition, `add nsw` introduces poison at INT_MAX -> MUST REJECT!
        let err = ir_tv::verify_ir_refinement(unopt, with_nsw, "inc", None).unwrap_err();
        assert!(err.contains("REFUTED"), "expected unsound nsw rejection, got: {err}");

        // With Danger-proved precondition `0 <= arg0 <= 1000`, `add nsw` is sound -> MUST PROVE!
        let mut facts = FnProofFacts::default();
        facts.param_facts.push((
            0,
            ParamFact::Range(IntRange {
                lo: 0,
                hi_incl: 1000,
                signed: true,
            }),
        ));
        let ok = ir_tv::verify_ir_refinement(unopt, with_nsw, "inc", Some(&facts));
        assert_eq!(ok.unwrap(), "proved-unsat");
    }

    #[test]
    fn asm_tv_proves_arm64_hex_to_int_and_catches_abi_and_constant_tamper() {
        let opt_ir = r#"
define zeroext i8 @danger_hex_to_int(i32 %arg0) {
start:
  %0 = and i32 %arg0, 64
  %.not = icmp eq i32 %0, 0
  %v32 = select i1 %.not, i32 0, i32 9
  %v41 = add i32 %v32, %arg0
  %1 = trunc i32 %v41 to i8
  %v47 = and i8 %1, 15
  ret i8 %v47
}
"#;
        let good_asm = r#"
_danger_hex_to_int:
00000000000009a8	sbfx	w8, w0, #6, #1
00000000000009ac	and	w8, w8, #0xfffffff9
00000000000009b0	add	w8, w8, w0
00000000000009b4	and	w0, w8, #0xf
00000000000009b8	ret
"#;
        let ok = asm_tv::verify_asm_refinement(
            opt_ir,
            good_asm,
            "danger_hex_to_int",
            Target::Aarch64,
            None,
        );
        assert_eq!(ok.unwrap(), "proved-unsat");

        // Tamper 1: drop the `and w0, w8, #0xf` (corrupts both value and zeroext ABI upper bits!)
        let bad_abi_asm = r#"
_danger_hex_to_int:
00000000000009a8	sbfx	w8, w0, #6, #1
00000000000009ac	and	w8, w8, #0xfffffff9
00000000000009b0	add	w0, w8, w0
00000000000009b4	ret
"#;
        let err = asm_tv::verify_asm_refinement(
            opt_ir,
            bad_abi_asm,
            "danger_hex_to_int",
            Target::Aarch64,
            None,
        )
        .unwrap_err();
        assert!(err.contains("REFUTED"), "expected ABI tamper rejection, got: {err}");

        // Tamper 2: wrong constant `#0xfffffff8` instead of `#0xfffffff9`
        let bad_const_asm = r#"
_danger_hex_to_int:
00000000000009a8	sbfx	w8, w0, #6, #1
00000000000009ac	and	w8, w8, #0xfffffff8
00000000000009b0	add	w8, w8, w0
00000000000009b4	and	w0, w8, #0xf
00000000000009b8	ret
"#;
        let err2 = asm_tv::verify_asm_refinement(
            opt_ir,
            bad_const_asm,
            "danger_hex_to_int",
            Target::Aarch64,
            None,
        )
        .unwrap_err();
        assert!(err2.contains("REFUTED"), "expected constant tamper rejection, got: {err2}");
    }
}

