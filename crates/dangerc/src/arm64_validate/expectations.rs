//! Per-symbol MIR/LLVM-IR atomic/ordering expectation parsing and contracts.

use std::path::Path;

use super::decode::SYSREG_FPCR;

/// Specific AArch64 instruction kind permitted by a checked runtime justification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RuntimeAllowedInsn {
    /// `MRS <Xt>, <sysreg>` for an exact encoded system register ID (e.g. `SYSREG_FPCR`).
    MrsSysreg(u16),
    /// `MSR <sysreg>, <Xt>` for an exact encoded system register ID (e.g. `SYSREG_FPCR`).
    MsrSysreg(u16),
    /// `BRK #<imm16>` for an exact immediate (e.g. `0`).
    Brk(u16),
}

impl RuntimeAllowedInsn {
    pub fn describe(self) -> String {
        match self {
            RuntimeAllowedInsn::MrsSysreg(SYSREG_FPCR) => "mrs fpcr".to_string(),
            RuntimeAllowedInsn::MsrSysreg(SYSREG_FPCR) => "msr fpcr".to_string(),
            RuntimeAllowedInsn::MrsSysreg(id) => format!("mrs sysreg={id:#06x}"),
            RuntimeAllowedInsn::MsrSysreg(id) => format!("msr sysreg={id:#06x}"),
            RuntimeAllowedInsn::Brk(imm) => format!("brk #{imm:#x}"),
        }
    }
}

/// Symbol-scoped, count-bounded justification for a single freestanding runtime
/// instruction kind that would otherwise be rejected by `forbid_traps` or
/// `forbid_privileged_sysregs`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimeInsnJustification {
    /// Exact symbol name (matches ELF `name` or Mach-O `_name`).
    pub symbol: String,
    /// Exact instruction kind permitted inside `symbol`.
    pub insn: RuntimeAllowedInsn,
    /// Maximum number of occurrences permitted inside `symbol`.
    pub max_count: usize,
    /// Checked audit justification recorded in validation reports.
    pub reason: String,
}

/// Checked justifications for the freestanding Rattle runtime (`runtime/runtime.c`):
/// - Eight `FPCR` accesses (4 `mrs fpcr` + 4 `msr fpcr`, at most one read and one
///   write per symbol) implementing flush-to-zero (`FZ`, bit 24) control in
///   `rattle_set_flush_to_zero` and its three inlined wrappers/dispatchers
///   (`rattle_enable_flush_to_zero`, `rattle_disable_flush_to_zero`, `rattle_system_call`).
/// - Two `brk #0` fatal abort traps (at most one per symbol) in
///   `rattle_resource_abort` (OOM / oversized type) and `end_out_of_stack`
///   (stack-guard overflow).
pub fn rattle_freestanding_runtime_justifications() -> Vec<RuntimeInsnJustification> {
    vec![
        RuntimeInsnJustification {
            symbol: "rattle_set_flush_to_zero".into(),
            insn: RuntimeAllowedInsn::MrsSysreg(SYSREG_FPCR),
            max_count: 1,
            reason: "freestanding Rattle runtime reads FPCR to toggle flush-to-zero (FZ, bit 24)"
                .into(),
        },
        RuntimeInsnJustification {
            symbol: "rattle_set_flush_to_zero".into(),
            insn: RuntimeAllowedInsn::MsrSysreg(SYSREG_FPCR),
            max_count: 1,
            reason: "freestanding Rattle runtime writes FPCR to toggle flush-to-zero (FZ, bit 24)"
                .into(),
        },
        RuntimeInsnJustification {
            symbol: "rattle_enable_flush_to_zero".into(),
            insn: RuntimeAllowedInsn::MrsSysreg(SYSREG_FPCR),
            max_count: 1,
            reason: "freestanding Rattle runtime reads FPCR (inlined rattle_set_flush_to_zero(1))"
                .into(),
        },
        RuntimeInsnJustification {
            symbol: "rattle_enable_flush_to_zero".into(),
            insn: RuntimeAllowedInsn::MsrSysreg(SYSREG_FPCR),
            max_count: 1,
            reason: "freestanding Rattle runtime writes FPCR (inlined rattle_set_flush_to_zero(1))"
                .into(),
        },
        RuntimeInsnJustification {
            symbol: "rattle_disable_flush_to_zero".into(),
            insn: RuntimeAllowedInsn::MrsSysreg(SYSREG_FPCR),
            max_count: 1,
            reason: "freestanding Rattle runtime reads FPCR (inlined rattle_set_flush_to_zero(0))"
                .into(),
        },
        RuntimeInsnJustification {
            symbol: "rattle_disable_flush_to_zero".into(),
            insn: RuntimeAllowedInsn::MsrSysreg(SYSREG_FPCR),
            max_count: 1,
            reason: "freestanding Rattle runtime writes FPCR (inlined rattle_set_flush_to_zero(0))"
                .into(),
        },
        RuntimeInsnJustification {
            symbol: "rattle_system_call".into(),
            insn: RuntimeAllowedInsn::MrsSysreg(SYSREG_FPCR),
            max_count: 1,
            reason: "freestanding Rattle runtime reads FPCR on SYS_RATTLE_SET_FTZ dispatch".into(),
        },
        RuntimeInsnJustification {
            symbol: "rattle_system_call".into(),
            insn: RuntimeAllowedInsn::MsrSysreg(SYSREG_FPCR),
            max_count: 1,
            reason: "freestanding Rattle runtime writes FPCR on SYS_RATTLE_SET_FTZ dispatch".into(),
        },
        RuntimeInsnJustification {
            symbol: "rattle_resource_abort".into(),
            insn: RuntimeAllowedInsn::Brk(0),
            max_count: 1,
            reason: "freestanding Rattle runtime OOM / oversized-type fatal abort trap".into(),
        },
        RuntimeInsnJustification {
            symbol: "end_out_of_stack".into(),
            insn: RuntimeAllowedInsn::Brk(0),
            max_count: 1,
            reason: "freestanding Rattle runtime stack-guard overflow fatal abort trap".into(),
        },
    ]
}

/// Expected stack-frame and return structure for a lowered MIR function symbol.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FrameExpectation {
    /// No specific prologue/epilogue requirement.
    #[default]
    Any,
    /// Must contain at least one `RET` instruction.
    MustReturn,
    /// Must contain balanced `STP`/`LDP` frame pair (`x29, x30, [sp, ...]`) and `RET`.
    BalancedFrameAndReturn,
}

/// Per-symbol MIR-to-binary structural expectation (`M7-validate` parity).
#[allow(dead_code)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MirSymbolExpectation {
    /// Symbol name (matches exact ELF name or Mach-O leading-underscore `_name`).
    pub symbol: String,
    /// Minimum expected acquire loads (`LDAR` / `LDAPR` / `LDAXR`).
    pub min_acquire_loads: usize,
    /// Minimum expected release stores (`STLR` / `STLXR`).
    pub min_release_stores: usize,
    /// Minimum expected acquire-release RMW / CAS (`LDADDAL` / `SWPAL` / `CASAL`).
    pub min_rmw_acq_rel: usize,
    /// Minimum expected `DMB ISH` / `DMB SY` barriers.
    pub min_dmb_ish: usize,
    /// Expected direct `BL` call target symbol names (resolved via `pc + offset`).
    pub expected_call_targets: Vec<String>,
    /// Expected return / stack-frame structure.
    pub frame: FrameExpectation,
    /// Forbid relaxed/plain memory ops (`LDXR`, `STXR`, weak LSE/CAS, plain `LDR`/`STR`, `NOP`).
    pub forbid_relaxed_ops: bool,
}

/// Per-symbol summary emitted in `ValidationReport`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolValidationSummary {
    pub symbol: String,
    pub start: u64,
    pub end: u64,
    pub instructions: usize,
    pub acquire_loads: usize,
    pub release_stores: usize,
    pub rmw_acq_rel: usize,
    pub dmb_ish: usize,
    pub frame_stp: usize,
    pub frame_ldp: usize,
    pub returns: usize,
    pub call_targets: Vec<String>,
    pub ok: bool,
}

/// Verification contract checked against an AArch64 executable's text sections.
#[derive(Clone, Debug)]
pub struct OrderingContract {
    /// Forbid relaxed/partial-ordering atomic RMW instructions (`LDADD`, `LDADDA`,
    /// `LDADDL`, `SWP`, `CAS`, `LDXR`, `STXR`), matching Danger's `Replay.antt`
    /// requirement that every atomic update is acquire-release.
    pub forbid_relaxed_rmw: bool,
    /// Enforce W^X on executable segments/sections (`LC_SEGMENT_64` `__TEXT` and
    /// ELF64 `SHF_EXECINSTR` / `PT_LOAD` must never be writable+executable).
    pub forbid_wx_segments: bool,
    /// Forbid trap opcodes (`BRK`, `HLT`) in executable text.
    pub forbid_traps: bool,
    /// Forbid `MRS`/`MSR` system register accesses outside `TPIDR_EL0`.
    pub forbid_privileged_sysregs: bool,
    /// Forbid indirect `BR` jumps that do not match a local `ADR`/`ADRP` switch table.
    pub forbid_unverified_indirect_br: bool,
    pub allow_rattle_long_jump: bool,
    /// Require at least one `DMB ISH` or `DMB SY` barrier in executable text.
    pub require_dmb_ish: bool,
    /// Require at least one `SVC` instruction in executable text.
    pub require_svc: bool,
    /// Symbol name substrings whose bodies must not contain plain `LDR`/`STR`
    /// or `NOP`-erased barriers (used to catch `stlr -> str`, `ldar -> ldr`,
    /// and `dmb ish -> nop` tampers in verified atomic/barrier symbols).
    pub strict_atomic_symbols: Vec<String>,
    /// Optional expected SHA-256 hex digest of concatenated executable text bytes.
    pub expected_text_sha256: Option<String>,
    /// Checked symbol-scoped, count-bounded justifications for freestanding runtime
    /// instructions (e.g. Rattle runtime FPCR flush-to-zero accesses and fatal
    /// `brk #0` aborts). Any unmatched symbol, unexpected sysreg/trap, or count
    /// exceeding `max_count` still fails validation.
    pub runtime_justifications: Vec<RuntimeInsnJustification>,
}

impl OrderingContract {
    /// Default contract enforced on AArch64 `--verdict` executables.
    pub fn verified_default() -> Self {
        Self {
            forbid_relaxed_rmw: true,
            forbid_wx_segments: true,
            forbid_traps: true,
            forbid_privileged_sysregs: true,
            forbid_unverified_indirect_br: true,
            allow_rattle_long_jump: false,
            require_dmb_ish: false,
            require_svc: false,
            strict_atomic_symbols: Vec::new(),
            expected_text_sha256: None,
            runtime_justifications: Vec::new(),
        }
    }

    /// Attaches the checked freestanding Rattle runtime justifications (the 8 FPCR
    /// flush-to-zero accesses across 4 runtime symbols and 2 `brk #0` fatal abort
    /// traps in `rattle_resource_abort` and `end_out_of_stack`).
    pub fn with_rattle_runtime_justifications(mut self) -> Self {
        self.runtime_justifications = rattle_freestanding_runtime_justifications();
        self
    }

    /// Contract enforced on AArch64 `--verdict --machine weak` executables:
    /// relaxed stores lower to plain `str` and relaxed RMWs lower to acquire-only
    /// forms (`ldadda`/`swpa`/`casa`), while W^X, trap, sysreg and indirect-branch
    /// invariants remain enforced.
    pub fn verified_weak() -> Self {
        Self {
            forbid_relaxed_rmw: false,
            ..Self::verified_default()
        }
    }

    /// Contract enforced on genuinely AnTT-proved AArch64 `--verdict --backend rattle`
    /// executables (compiled by `rattle verdict --no-fallback --target arm64-macos|aarch64-linux`):
    /// enforces W^X, atomic ordering (no relaxed RMW), no privileged sysregs, and no
    /// unverified indirect `BR`, while permitting Rattle runtime `BRK` trap stubs.
    pub fn verified_rattle_arm64() -> Self {
        Self {
            forbid_traps: false,
            allow_rattle_long_jump: true,
            ..Self::verified_default()
        }
    }
}


fn parse_llvm_symbol_with_end(line: &str, at_idx: usize) -> Option<(String, usize)> {
    let rest = line.get(at_idx + 1..)?;
    if let Some(quoted_rest) = rest.strip_prefix('"') {
        let rel_end = quoted_rest.find('"')?;
        let name = &quoted_rest[..rel_end];
        (!name.is_empty()).then(|| (name.to_string(), at_idx + 2 + rel_end + 1))
    } else {
        let rel_end = rest
            .find(|c: char| !c.is_ascii_alphanumeric() && !matches!(c, '_' | '.' | '$' | '-'))
            .unwrap_or(rest.len());
        let name = &rest[..rel_end];
        (!name.is_empty()).then(|| (name.to_string(), at_idx + 1 + rel_end))
    }
}

fn parse_llvm_symbol_at(line: &str, at_idx: usize) -> Option<String> {
    parse_llvm_symbol_with_end(line, at_idx).map(|(name, _)| name)
}

fn parse_llvm_direct_callee(line: &str) -> Option<String> {
    let after_kw = if let Some(idx) = line.find("call ") {
        &line[idx + 5..]
    } else {
        let idx = line.find("invoke ")?;
        &line[idx + 7..]
    };
    let bytes = after_kw.as_bytes();
    let mut i = 0usize;
    let mut depth = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => {
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' {
                        i = (i + 2).min(bytes.len());
                    } else if bytes[i] == b'"' {
                        i += 1;
                        break;
                    } else {
                        i += 1;
                    }
                }
            }
            b'(' => {
                depth += 1;
                i += 1;
            }
            b')' => {
                depth = depth.saturating_sub(1);
                i += 1;
            }
            b'@' if depth == 0 => {
                if let Some((callee, end)) = parse_llvm_symbol_with_end(after_kw, i) {
                    if after_kw.as_bytes().get(end) == Some(&b'(') {
                        return Some(callee);
                    }
                    i = end;
                } else {
                    i += 1;
                }
            }
            _ => i += 1,
        }
    }
    None
}

fn has_llvm_ordering_token(line: &str, tokens: &[&str]) -> bool {
    line.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|tok| tokens.contains(&tok))
}

/// Automatically extracts per-symbol `MirSymbolExpectation`s from an LLVM IR
/// (`.ll`) dump emitted by `mir-llvm` during an AArch64 `--verdict` build.
///
/// Non-`internal`, non-`private` `define` blocks are inspected for:
/// - acquire atomic loads (`load atomic ... acquire|acq_rel|seq_cst`),
/// - release atomic stores (`store atomic ... release|acq_rel|seq_cst`),
/// - acquire-release RMW / CAS (`atomicrmw|cmpxchg ... acq_rel|seq_cst`),
/// - full memory barriers (`fence seq_cst|acq_rel` or inline `dmb ish`/`dmb sy`),
/// - direct non-intrinsic calls (`call ... @callee(`),
/// - return structure (`ret `).
pub fn extract_mir_expectations_from_ir(ir: &str) -> Vec<MirSymbolExpectation> {
    let mut expectations = Vec::new();
    let mut current: Option<(MirSymbolExpectation, bool)> = None;

    for raw_line in ir.lines() {
        let line = raw_line.split(';').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if current.is_none() {
            if let Some(rest) = line.strip_prefix("define ") {
                let header_before_at = rest.split('@').next().unwrap_or("");
                let is_local_linkage = header_before_at
                    .split_whitespace()
                    .any(|tok| matches!(tok, "internal" | "private"));
                if is_local_linkage {
                    continue;
                }
                if let Some(at_idx) = line.find('@') {
                    if let Some(symbol) = parse_llvm_symbol_at(line, at_idx) {
                        current = Some((
                            MirSymbolExpectation {
                                symbol,
                                ..Default::default()
                            },
                            false,
                        ));
                    }
                }
            }
            continue;
        }

        if line == "}" {
            if let Some((mut exp, has_ret)) = current.take() {
                if has_ret {
                    exp.frame = FrameExpectation::MustReturn;
                }
                expectations.push(exp);
            }
            continue;
        }

        let Some((exp, has_ret)) = current.as_mut() else {
            continue;
        };

        if line.contains("load atomic ")
            && has_llvm_ordering_token(line, &["acquire", "acq_rel", "seq_cst"])
        {
            exp.min_acquire_loads += 1;
        } else if line.contains("store atomic ")
            && has_llvm_ordering_token(line, &["release", "acq_rel", "seq_cst"])
        {
            exp.min_release_stores += 1;
        } else if (line.contains("atomicrmw ") || line.contains("cmpxchg "))
            && has_llvm_ordering_token(line, &["acq_rel", "seq_cst"])
        {
            exp.min_rmw_acq_rel += 1;
        } else if (line.starts_with("fence ")
            && has_llvm_ordering_token(line, &["acq_rel", "seq_cst"]))
            || line.contains("dmb ish")
            || line.contains("dmb sy")
        {
            exp.min_dmb_ish += 1;
        }

        if (line.contains("call ") || line.contains("invoke ")) && !line.contains(" asm ") {
            if let Some(callee) = parse_llvm_direct_callee(line) {
                if !callee.starts_with("llvm.")
                    && !exp.expected_call_targets.iter().any(|c| c == &callee)
                {
                    exp.expected_call_targets.push(callee);
                }
            }
        }

        if line == "ret void" || line.starts_with("ret ") {
            *has_ret = true;
        }
    }

    expectations
}

/// Parses structured JSON `MirSymbolExpectation`s (either a JSON array of
/// symbol objects or `{"symbols": [...]}`).
pub fn extract_mir_expectations_from_json(text: &str) -> Result<Vec<MirSymbolExpectation>, String> {
    use crate::cargo::json::Json;

    let root = Json::parse(text).map_err(|e| format!("invalid MIR expectations JSON: {e}"))?;
    let items = match &root {
        Json::Array(arr) => arr.as_slice(),
        Json::Object(_) => root.get("symbols").array(),
        _ => {
            return Err(
                "MIR expectations JSON must be an array or an object with a `symbols` array".into(),
            )
        }
    };

    let opt_usize = |v: &Json| -> usize {
        match v {
            Json::Number(n) if n.is_finite() && *n >= 0.0 => *n as usize,
            _ => 0,
        }
    };

    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let symbol = item
            .get("symbol")
            .str()
            .ok_or("MIR expectation entry missing string `symbol`")?
            .to_string();
        let frame = match item.get("frame").str().unwrap_or("any") {
            "any" => FrameExpectation::Any,
            "must_return" => FrameExpectation::MustReturn,
            "balanced_frame_and_return" => FrameExpectation::BalancedFrameAndReturn,
            other => {
                return Err(format!(
                    "unknown MIR expectation frame `{other}` for symbol `{symbol}`"
                ))
            }
        };
        let forbid_relaxed_ops = matches!(item.get("forbid_relaxed_ops"), Json::Bool(true));
        out.push(MirSymbolExpectation {
            symbol,
            min_acquire_loads: opt_usize(item.get("min_acquire_loads")),
            min_release_stores: opt_usize(item.get("min_release_stores")),
            min_rmw_acq_rel: opt_usize(item.get("min_rmw_acq_rel")),
            min_dmb_ish: opt_usize(item.get("min_dmb_ish")),
            expected_call_targets: item.get("expected_call_targets").strings(),
            frame,
            forbid_relaxed_ops,
        });
    }
    Ok(out)
}

/// Loads `MirSymbolExpectation`s from a file containing either LLVM IR (`.ll`)
/// or structured JSON.
pub fn extract_mir_expectations_from_file(path: &Path) -> Result<Vec<MirSymbolExpectation>, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read MIR expectations {}: {e}", path.display()))?;
    let trimmed = text.trim_start();
    if trimmed.starts_with('[') || trimmed.starts_with('{') {
        extract_mir_expectations_from_json(&text)
    } else {
        Ok(extract_mir_expectations_from_ir(&text))
    }
}
