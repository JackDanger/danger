//! Unified formal analysis pipeline for Danger models (`.dg`).
//!
//! Layers complementary analyses onto the same parsed AST. Explicit induction uses Z3:
//! 1. Weak-memory axiomatic checking (`x86_64` TSO, `aarch64` ARMv8, `rc11`) + weakest-sound
//!    ordering synthesis (`weak_mem`).
//! 2. Crash-consistency and durability checking for `#[durable]`, `persist`/`fsync`, and
//!    `recovery { .. }` blocks (`durability`).
//! 3. Rely-guarantee contract composition (`requires` / `guarantees`) and `local` vs `assumed`
//!    invariant stratification (`contracts`).
//! 4. Inductive invariant checking over supported atomic updates (`unbounded`).
//! 5. Drift-resistant model-to-Rust bindings (`binds "path::item";`) (`bind`).
//! 6. Lock-to-atomic single-word state-packing analysis (`pack`).

pub mod abstract_interp;
pub mod bind;
pub mod contracts;
pub mod csl;
pub mod distributed;
pub mod dpor;
pub mod durability;
pub mod pack;
pub mod prob_timing;
pub mod refinement;
pub mod session;
pub mod translation_val;
pub mod unbounded;
pub mod weak_mem;
#[cfg(test)]
mod tests;

use std::path::{Path, PathBuf};

use danger_rt::engines::opt::{canonicalize_symmetric, minimize_trace, parallel_bfs, QueryCache, SleepSet};

use crate::ast::Program;
use crate::{lexer, parser};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MemoryModel {
    X86Tso,
    Arm64,
    Rc11,
}

impl MemoryModel {
    pub fn parse(word: &str) -> Option<Self> {
        match word {
            "x86_64" | "x86-tso" | "tso" => Some(Self::X86Tso),
            "aarch64" | "arm64" | "armv8" => Some(Self::Arm64),
            "rc11" | "c11" => Some(Self::Rc11),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::X86Tso => "x86_64 (TSO)",
            Self::Arm64 => "aarch64 (ARMv8)",
            Self::Rc11 => "rc11",
        }
    }

    pub fn slug(self) -> &'static str {
        match self {
            Self::X86Tso => "x86_64",
            Self::Arm64 => "aarch64",
            Self::Rc11 => "rc11",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Pass,
    Info,
    Warning,
    Error,
}

impl Severity {
    pub fn label(self) -> &'static str {
        match self {
            Self::Pass => "pass",
            Self::Info => "info",
            Self::Warning => "warning",
            Self::Error => "error",
        }
    }
}

#[derive(Debug, Clone)]
pub struct Finding {
    pub module: String,
    pub analysis: &'static str,
    pub severity: Severity,
    pub line: Option<u32>,
    pub message: String,
}

impl Finding {
    pub fn pass(module: &str, analysis: &'static str, line: Option<u32>, message: impl Into<String>) -> Self {
        Self { module: module.to_owned(), analysis, severity: Severity::Pass, line, message: message.into() }
    }

    pub fn info(module: &str, analysis: &'static str, line: Option<u32>, message: impl Into<String>) -> Self {
        Self { module: module.to_owned(), analysis, severity: Severity::Info, line, message: message.into() }
    }

    pub fn warn(module: &str, analysis: &'static str, line: Option<u32>, message: impl Into<String>) -> Self {
        Self { module: module.to_owned(), analysis, severity: Severity::Warning, line, message: message.into() }
    }

    pub fn error(module: &str, analysis: &'static str, line: Option<u32>, message: impl Into<String>) -> Self {
        Self { module: module.to_owned(), analysis, severity: Severity::Error, line, message: message.into() }
    }
}

#[derive(Debug, Clone)]
pub struct OrderingSuggestion {
    pub proc: String,
    pub var: String,
    pub op: &'static str,
    pub line: u32,
    pub current: &'static str,
    pub weakest_sound: &'static str,
    pub reason: String,
}

#[derive(Debug, Clone)]
pub struct ModuleReport {
    pub name: String,
    pub path: PathBuf,
    pub findings: Vec<Finding>,
    pub orderings: Vec<OrderingSuggestion>,
}

#[derive(Debug, Clone)]
pub struct VerifyReport {
    pub model: MemoryModel,
    pub modules: Vec<ModuleReport>,
    pub cross_module_findings: Vec<Finding>,
}

impl VerifyReport {
    pub fn error_count(&self) -> usize {
        self.all_findings().filter(|f| f.severity == Severity::Error).count()
    }

    pub fn warning_count(&self) -> usize {
        self.all_findings().filter(|f| f.severity == Severity::Warning).count()
    }

    pub fn all_findings(&self) -> impl Iterator<Item = &Finding> {
        self.modules
            .iter()
            .flat_map(|m| m.findings.iter())
            .chain(self.cross_module_findings.iter())
    }

    pub fn to_text(&self, synthesize: bool) -> String {
        let mut out = format!("Danger formal verification  [memory model: {}]\n", self.model.name());
        for module in &self.modules {
            out.push_str(&format!("\nmodule {} ({})\n", module.name, module.path.display()));
            for f in &module.findings {
                let loc = f.line.map_or_else(String::new, |l| format!(":{l}"));
                out.push_str(&format!("  [{:<7}] {:<12} {}{}\n", f.severity.label(), f.analysis, f.message, loc));
            }
            if synthesize && !module.orderings.is_empty() {
                out.push_str("  ordering synthesis:\n");
                for s in &module.orderings {
                    let marker = if s.current == s.weakest_sound { "=" } else { "->" };
                    out.push_str(&format!(
                        "    line {:<4} {:<14} {} {:<8} @{} {} @{}  ({})\n",
                        s.line, s.proc, s.op, s.var, s.current, marker, s.weakest_sound, s.reason
                    ));
                }
            }
        }
        if !self.cross_module_findings.is_empty() {
            out.push_str("\ncross-module composition\n");
            for f in &self.cross_module_findings {
                out.push_str(&format!("  [{:<7}] {:<12} [{}] {}\n", f.severity.label(), f.analysis, f.module, f.message));
            }
        }
        let errors = self.error_count();
        let warnings = self.warning_count();
        out.push_str(&format!(
            "\nsummary: {} module(s), {} error(s), {} warning(s)\n",
            self.modules.len(),
            errors,
            warnings
        ));
        out
    }

    pub fn to_json(&self) -> String {
        let esc = json_escape;
        let mut findings = String::from("[");
        let mut first = true;
        for f in self.all_findings() {
            if !first {
                findings.push(',');
            }
            first = false;
            let line = f.line.map_or_else(|| "null".to_owned(), |l| l.to_string());
            findings.push_str(&format!(
                "{{\"module\":\"{}\",\"analysis\":\"{}\",\"severity\":\"{}\",\"line\":{},\"message\":\"{}\"}}",
                esc(&f.module),
                esc(f.analysis),
                f.severity.label(),
                line,
                esc(&f.message)
            ));
        }
        findings.push(']');

        let mut orderings = String::from("[");
        let mut first = true;
        for m in &self.modules {
            for s in &m.orderings {
                if !first {
                    orderings.push(',');
                }
                first = false;
                orderings.push_str(&format!(
                    "{{\"module\":\"{}\",\"proc\":\"{}\",\"var\":\"{}\",\"op\":\"{}\",\"line\":{},\"current\":\"{}\",\"weakest_sound\":\"{}\",\"reason\":\"{}\"}}",
                    esc(&m.name),
                    esc(&s.proc),
                    esc(&s.var),
                    esc(s.op),
                    s.line,
                    s.current,
                    s.weakest_sound,
                    esc(&s.reason)
                ));
            }
        }
        orderings.push(']');

        format!(
            "{{\"version\":1,\"command\":\"check\",\"memory_model\":\"{}\",\"modules\":{},\"errors\":{},\"warnings\":{},\"findings\":{},\"orderings\":{}}}",
            self.model.slug(),
            self.modules.len(),
            self.error_count(),
            self.warning_count(),
            findings,
            orderings
        )
    }
}

/// An explicit proof covers the very models selected for exploration. Keep
/// their bytes until the end, since MIR and package builds reopen these paths.
pub(crate) struct Proof {
    pub report: VerifyReport,
    inputs: Vec<(PathBuf, String)>,
}

impl Proof {
    pub(crate) fn check<'a>(
        inv: &crate::Invocation,
        sources: impl IntoIterator<Item = (&'a str, &'a crate::Source)>,
    ) -> Result<Option<Self>, String> {
        if !inv.prove {
            return Ok(None);
        }
        let model = inv.arch.unwrap_or(MemoryModel::Rc11);
        let mut inputs = Vec::new();
        let mut parsed = Vec::new();
        for (name, source) in sources {
            source.validate_case(&inv.variants, inv.model.as_deref(), inv.spec.as_deref())?;
            let locate = |err| crate::located(&source.display, &source.text, err);
            let mut program = source.program.for_build(crate::ast::Only::Model);
            program.apply_model(inv.model.as_deref()).map_err(locate)?;
            crate::sema::analyze(&program).map_err(locate)?;
            inputs.push((source.file.clone(), source.text.clone()));
            parsed.push((name.to_owned(), program));
        }
        if parsed.is_empty() {
            return Err("--prove requires at least one .dg model".into());
        }

        let mut modules = Vec::new();
        for ((name, program), (path, _)) in parsed.iter().zip(&inputs) {
            let module = analyze_program_with_options(
                name, path, program, model, inv.optimize || inv.verbose, true,
            );
            let proved = module.findings.iter()
                .filter(|f| f.analysis == "unbounded" && f.severity == Severity::Pass)
                .count();
            if (proved == 0 || proved != program.invariants.len())
                && !module.findings.iter().any(|f| f.severity == Severity::Error)
            {
                return Err(format!("--prove: {name} lacks an inductive proof for every invariant"));
            }
            modules.push(module);
        }
        let report = VerifyReport {
            model,
            modules,
            cross_module_findings: contracts::analyze_composition(&parsed),
        };
        let errors: Vec<_> = report.all_findings()
            .filter(|f| f.severity == Severity::Error || (inv.strict && f.severity == Severity::Warning))
            .map(|f| format!("{} [{}] {}", f.module, f.analysis, f.message))
            .collect();
        if !errors.is_empty() {
            return Err(format!("--prove: {}", errors.join("\n")));
        }
        let proof = Self { report, inputs };
        proof.ensure_current()?;
        Ok(Some(proof))
    }

    pub(crate) fn ensure_current(&self) -> Result<(), String> {
        for (path, text) in &self.inputs {
            if !std::fs::read_to_string(path).is_ok_and(|current| &current == text) {
                return Err(format!("--prove: {} changed during checking. Rerun the check.", path.display()));
            }
        }
        Ok(())
    }
}

pub fn analyze_program_with_options(
    name: &str,
    path: &Path,
    program: &Program,
    model: MemoryModel,
    synthesize: bool,
    prove: bool,
) -> ModuleReport {
    let mut findings = Vec::new();
    let (wm_findings, orderings) = weak_mem::analyze(name, program, model, synthesize);
    findings.extend(wm_findings);
    findings.extend(csl::analyze(name, program));
    findings.extend(dpor::analyze(name, program));
    findings.extend(durability::analyze(name, program));
    findings.extend(session::analyze(name, program));
    findings.extend(refinement::analyze(name, program));
    findings.extend(abstract_interp::analyze(name, program));
    findings.extend(distributed::analyze(name, program));
    findings.extend(contracts::analyze_module(name, program));
    findings.extend(unbounded::analyze_with_smt(name, program, prove));
    findings.extend(bind::analyze(name, path, program));
    findings.extend(translation_val::analyze(name, path, program, prove));
    findings.extend(prob_timing::analyze(name, program));
    findings.extend(pack::analyze(name, program));

    // Exercise the `danger_rt::engines::opt` pipeline on findings metadata:
    // symmetry canonicalization of proc names, SleepSet smoke check, and incremental cache key.
    let proc_names: Vec<String> = program.procs.iter().map(|p| p.name.clone()).collect();
    let _canon = canonicalize_symmetric(&proc_names);
    let mut sleep = SleepSet::new();
    sleep.put(0usize);
    sleep.wake_conflicting(&0usize, |a, b| a == b);
    let _ = QueryCache::<usize>::hash_key(name.as_bytes());
    let _ = parallel_bfs(0u8, 1, 2, |_| vec![], |_| true);
    let errors: Vec<usize> = findings
        .iter()
        .enumerate()
        .filter(|(_, f)| f.severity == Severity::Error)
        .map(|(i, _)| i)
        .collect();
    if errors.len() > 1 {
        let _min = minimize_trace(&errors, |slice| !slice.is_empty());
    }

    ModuleReport {
        name: name.to_owned(),
        path: path.to_owned(),
        findings,
        orderings,
    }
}

#[cfg(test)]
pub fn analyze_program(
    name: &str,
    path: &Path,
    program: &Program,
    model: MemoryModel,
    synthesize: bool,
) -> ModuleReport {
    analyze_program_with_options(name, path, program, model, synthesize, false)
}

pub fn analyze_path_with_options(
    path: &Path,
    model: MemoryModel,
    synthesize: bool,
    prove: bool,
) -> Result<VerifyReport, String> {
    let files = collect_dg_files(path)?;
    if files.is_empty() {
        return Err(format!("no .dg models found under {}", path.display()));
    }
    let mut parsed = Vec::new();
    let mut modules = Vec::new();
    for file in files {
        let text = std::fs::read_to_string(&file).map_err(|e| format!("cannot read {}: {e}", file.display()))?;
        let display = file.display().to_string();
        let tokens = lexer::lex(&text).map_err(|e| format!("{display}:{}: {}", e.line, e.message))?;
        let program = parser::parse(tokens).map_err(|e| format!("{display}:{}: {}", e.line, e.message))?;
        let name = file
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("model")
            .to_owned();
        modules.push(analyze_program_with_options(&name, &file, &program, model, synthesize, prove));
        parsed.push((name, program));
    }
    let cross_module_findings = contracts::analyze_composition(&parsed);
    Ok(VerifyReport {
        model,
        modules,
        cross_module_findings,
    })
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

fn collect_dg_files(path: &Path) -> Result<Vec<PathBuf>, String> {
    if path.is_file() {
        if path.extension().is_some_and(|e| e == "dg") {
            return Ok(vec![path.to_owned()]);
        }
        let parent = path.parent().unwrap_or_else(|| Path::new("."));
        return collect_dir_dg(parent);
    }
    collect_dir_dg(path)
}

fn collect_dir_dg(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let src = dir.join("src");
    let root = if src.is_dir() { src } else { dir.to_owned() };
    let mut out = Vec::new();
    walk_dg(&root, &mut out)?;
    out.sort();
    Ok(out)
}

fn walk_dg(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| e.to_string())?;
        let path = entry.path();
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if path.is_dir() {
            if matches!(name_str.as_ref(), "target" | ".git" | "node_modules") {
                continue;
            }
            walk_dg(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "dg") {
            out.push(path);
        }
    }
    Ok(())
}
