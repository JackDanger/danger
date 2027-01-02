//! Unified formal analysis pipeline for Danger models (`.dg`).
//!
//! Layers complementary analyses onto the same parsed AST. Explicit induction uses Z3:
//! 1. MP and SB graph checks (`x86_64` TSO, `aarch64` ARMv8, `rc11`) and
//!    ordering suggestions for the tested property (`weak_mem`).
//! 2. Crash-consistency and durability checking for `#[durable]`, `persist`/`fsync`, and
//!    `recovery { .. }` blocks (`durability`).
//! 3. Rely-guarantee contract composition (`requires` / `guarantees`) and `local` vs `assumed`
//!    invariant stratification (`contracts`).
//! 4. Inductive invariant checking: over supported atomic updates (`unbounded`), and over process
//!    positions, locals and parameters (`control`).
//! 5. Drift-resistant model-to-Rust bindings (`binds "path::item";`) (`bind`).
//! 6. Lock-to-atomic single-word state-packing analysis (`pack`).

pub mod abstract_interp;
pub mod antt;
pub mod bind;
pub(crate) mod claims;
pub(crate) mod control;
pub mod contracts;
pub mod csl;
pub mod distributed;
pub mod dormant;
pub mod dpor;
pub mod durability;
pub(crate) mod limits;
pub mod loc_prove;
pub mod pack;
pub mod progress;
pub mod prob_timing;
pub mod refinement;
mod scalar;
pub mod session;
pub mod translation_val;
pub(crate) mod z3;
#[cfg(test)]
mod soundness;
pub mod unbounded;
pub mod weak_mem;
#[cfg(test)]
mod tests;

use std::path::{Path, PathBuf};

use danger_rt::claims::Kind;

use crate::ast::Program;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MemoryModel {
    X86Tso,
    Arm64,
    Rc11,
    Ptx,
    Spirv,
}

impl MemoryModel {
    pub fn parse(word: &str) -> Option<Self> {
        match word {
            "x86_64" | "x86-tso" | "tso" => Some(Self::X86Tso),
            "aarch64" | "arm64" | "armv8" => Some(Self::Arm64),
            "rc11" | "c11" => Some(Self::Rc11),
            "ptx" | "cuda" | "ptx-scopes" => Some(Self::Ptx),
            "spirv" | "vulkan" | "spirv-memory" => Some(Self::Spirv),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::X86Tso => "x86_64 (TSO)",
            Self::Arm64 => "aarch64 (ARMv8)",
            Self::Rc11 => "rc11",
            Self::Ptx => "ptx (PTX Scopes)",
            Self::Spirv => "spirv (Vulkan/SPIR-V)",
        }
    }

    pub fn slug(self) -> &'static str {
        match self {
            Self::X86Tso => "x86_64",
            Self::Arm64 => "aarch64",
            Self::Rc11 => "rc11",
            Self::Ptx => "ptx",
            Self::Spirv => "spirv",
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Engine {
    /// `unbounded`: any sequence of the program's updates to a word.
    Word,
    /// `loc_prove`: the reachable graph of a finite model.
    Locations,
    /// `control`: process positions, locals and parameters.
    Control,
    /// The explorer: every state of a copy whose loops may stop at any turn.
    Search,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Arithmetic {
    /// Shared words and locals wrap wherever they can overflow, as a release build does.
    Wraps,
    /// The proof stops at the first overflow.
    UntilOverflow,
    /// Integers have no width.
    Unbounded,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MemoryOrder {
    /// Every shared access is `seqcst` or under a mutex.
    SequentiallyConsistent,
    /// Some access is weaker, so an execution need not be an interleaving.
    Weaker,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParamScope {
    Every,
    /// Only this value, as the model gives it.
    Only(String),
}

/// What a proved invariant holds of. A consumer compares every field with the program it builds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Certificate {
    pub kind: Kind,
    /// The id of the claim it proves.
    pub invariant: String,
    pub engine: Engine,
    pub variants: Vec<String>,
    pub params: Vec<(String, ParamScope)>,
    /// Constraints on the params that the proof assumes.
    pub assumptions: Vec<String>,
    /// Limits on the params that the proof assumes and the model's values meet.
    pub bounds: Vec<String>,
    pub order: MemoryOrder,
    pub arithmetic: Arithmetic,
    /// Whether the proof also covers runs in which a process panics.
    pub outlives_panics: bool,
    /// Other claims that the proof takes for granted, by id.
    pub given: Vec<String>,
}

impl Certificate {
    /// The scope of an engine that reads each param at the model's value.
    fn at_model_values(invariant: &str, engine: Engine, arithmetic: Arithmetic, program: &Program, variants: &[String]) -> Self {
        let params = program.params.iter().map(|p| (p.name.clone(), ParamScope::Only(crate::lexer::render(&p.value))));
        Certificate {
            kind: Kind::Invariant,
            invariant: invariant.to_owned(),
            engine,
            variants: variants.to_vec(),
            params: params.collect(),
            assumptions: Vec::new(),
            bounds: Vec::new(),
            order: memory_order(program),
            arithmetic,
            outlives_panics: true,
            given: Vec::new(),
        }
    }
}

/// Holds `program` to the rules of the language before its steps are decided. The rules for held units
/// and lock levels know an `acquire` by the block it is written as, which deciding the steps takes
/// apart, and the proof of `deadlock` by lock ranks rests on them.
pub(crate) fn judge_as_written(program: &Program, model: Option<&str>) -> crate::diag::Result<()> {
    let mut written = program.for_model();
    written.apply_model(model)?;
    crate::sema::analyze(&written).map(drop)
}

/// Whether some access is weaker than `seqcst`, so that a run need not be an interleaving.
pub(crate) fn reads_weakly(program: &Program) -> bool {
    memory_order(&program.for_build(crate::ast::Only::Model)) == MemoryOrder::Weaker
}

fn memory_order(program: &Program) -> MemoryOrder {
    match crate::sema::analyze(program) {
        Ok((symbols, _)) if symbols.weak.is_empty() && symbols.havoc.is_empty() => MemoryOrder::SequentiallyConsistent,
        _ => MemoryOrder::Weaker,
    }
}

#[derive(Debug, Clone)]
pub struct Finding {
    pub module: String,
    pub analysis: &'static str,
    pub severity: Severity,
    pub line: Option<u32>,
    pub message: String,
    /// What an inductive proof of a claim covers.
    pub certificate: Option<Certificate>,
    /// The claim that an unsuccessful proof was of.
    pub subject: Option<claims::Subject>,
}

impl Finding {
    pub fn pass(module: &str, analysis: &'static str, line: Option<u32>, message: impl Into<String>) -> Self {
        Self { module: module.to_owned(), analysis, severity: Severity::Pass, line, message: message.into(), certificate: None, subject: None }
    }

    /// What a search of every state settled, for every value of the params in `free`.
    pub(crate) fn searched(module: &str, claim: &danger_rt::claims::Claim, free: &[String], program: &Program, variants: &[String]) -> Self {
        let mut proof = Certificate { kind: claim.kind, ..Certificate::at_model_values(&claim.id, Engine::Search, Arithmetic::Wraps, program, variants) };
        for (_, scope) in proof.params.iter_mut().filter(|(name, _)| free.contains(name)) {
            *scope = ParamScope::Every;
        }
        let declared = program.invariants.iter().chain(&program.transitions).find(|c| c.name == claim.id);
        let line = declared.and_then(|c| c.expr.first()).map(|t| t.line);
        Self::pass(module, "search", line, format!("{} `{}`: {}", claim.kind.slug(), claim.id, claim.reason)).certified(proof)
    }

    fn certified(mut self, certificate: Certificate) -> Self {
        self.certificate = Some(certificate);
        self
    }

    pub fn about(mut self, subject: claims::Subject) -> Self {
        self.subject = Some(subject);
        self
    }

    pub fn info(module: &str, analysis: &'static str, line: Option<u32>, message: impl Into<String>) -> Self {
        Self { module: module.to_owned(), analysis, severity: Severity::Info, line, message: message.into(), certificate: None, subject: None }
    }

    pub fn warn(module: &str, analysis: &'static str, line: Option<u32>, message: impl Into<String>) -> Self {
        Self { module: module.to_owned(), analysis, severity: Severity::Warning, line, message: message.into(), certificate: None, subject: None }
    }

    pub fn error(module: &str, analysis: &'static str, line: Option<u32>, message: impl Into<String>) -> Self {
        Self { module: module.to_owned(), analysis, severity: Severity::Error, line, message: message.into(), certificate: None, subject: None }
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
    /// The prover's answers, by claim. Empty unless a proof was asked for.
    pub claims: Vec<danger_rt::claims::Claim>,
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

    /// Diagnostic candidates only. Equal observed values do not establish
    /// that removing synchronization preserves the executions of a program.
    pub fn emit_proof_facts(&self) -> String {
        let mut out = String::from(
            "# Danger weak-memory candidates for inspection only\nformat 1\n",
        );
        let mut by_proc: std::collections::BTreeMap<String, Vec<&str>> =
            std::collections::BTreeMap::new();
        for module in &self.modules {
            for s in &module.orderings {
                by_proc.entry(s.proc.clone()).or_default().push(s.weakest_sound);
            }
        }
        for (proc_name, orders) in by_proc {
            if !orders.is_empty() && orders.iter().all(|o| *o == "relaxed") {
                out.push_str(&format!("atomic_order {proc_name} monotonic\n"));
            }
        }
        out
    }

    pub fn to_text(&self, synthesize: bool) -> String {
        let mut out = format!("Danger formal analysis  [memory model: {}]\n", self.model.name());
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

/// Analyze only the cases selected for exploration. Keep the original
/// bytes of explicit proof inputs since MIR and package builds reopen them.
pub(crate) struct Analysis {
    pub report: VerifyReport,
    inputs: Vec<(PathBuf, String)>,
    antt: antt::Checks,
    proves: bool,
}

impl Analysis {
    pub(crate) fn check<'a>(
        inv: &crate::Invocation,
        sources: impl IntoIterator<Item = (&'a str, &'a crate::Source)>,
    ) -> Result<Option<Self>, String> {
        if inv.command != "check" {
            return Ok(None);
        }
        let model = inv.arch.unwrap_or(MemoryModel::Rc11);
        let mut inputs = Vec::new();
        let mut prepared = Vec::new();
        let spec = inv.spec.as_deref().filter(|_| inv.prove);
        let mut chosen = Vec::new();
        for (name, source) in sources {
            source.validate_case(&inv.variants, inv.model.as_deref(), inv.spec.as_deref())?;
            let of_spec = spec.map(|spec| {
                let mut own = crate::Source::of_text(&source.file, source.text.clone())?;
                let is_split = own.program.specs.iter().find(|s| s.name == spec).is_some_and(crate::spec_proof::splits);
                crate::spec_proof::enter(&mut own, spec).map(|()| (own, is_split))
            });
            chosen.push((name, source, of_spec.transpose()?));
        }
        for (name, source, of_spec) in &chosen {
            let (name, source, is_split) = match of_spec {
                Some((own, is_split)) => (*name, own, *is_split),
                None => (*name, *source, false),
            };
            let locate = |err| crate::located(&source.display, &source.text, err);
            let split = inv.prove && inv.fine && inv.spec.is_none();
            let with_sources = crate::helpers::with_sources(&source.program, &source.file).map_err(locate)?;
            let mut program = if split { with_sources.for_search() } else { with_sources.for_build(crate::ast::Only::Model) };
            if split {
                crate::moments::defer(&mut program);
            }
            program.apply_model(inv.model.as_deref()).map_err(locate)?;
            if inv.prove {
                judge_as_written(&with_sources, inv.model.as_deref()).map_err(locate)?;
                dormant::settle(&mut program).map_err(locate)?;
                crate::sema::analyze(&program).map_err(locate)?;
                source.shows_its_state()?;
                inputs.push((source.file.clone(), source.text.clone()));
            }
            prepared.push((name, source, program, is_split));
        }
        if prepared.is_empty() {
            return if inv.prove {
                Err("--prove requires at least one .dg model".into())
            } else {
                Ok(None)
            };
        }
        if inv.prove {
            crate::formal::z3::prepare()?;
        }
        let synthesize = inv.optimize || inv.verbose;
        // The progress argument the explorer must have machine-checked for
        // the proof report: whether liveness ran, and the mode this run used.
        let progress: Progress = if inv.prove {
            Some((
                !inv.passthrough.iter().any(|flag| flag == "--no-liveness"),
                if inv.fine { "fine" } else { "coarse" },
                inv.variants.clone(),
            ))
        } else {
            None
        };
        let antt = std::sync::Mutex::new(antt::Checks::new(inv.dual_kernel));
        let results: Vec<ModuleReport> = if prepared.len() > 1 {
            std::thread::scope(|scope| {
                let handles: Vec<_> = prepared
                    .iter()
                    .map(|(name, source, program, is_split)| {
                        let (antt, progress) = (&antt, &progress);
                        scope.spawn(move || {
                            if (inv.spec.is_some() || !inv.variants.is_empty()) && !inv.prove {
                                return ModuleReport {
                                    name: (*name).into(),
                                    path: source.file.clone(),
                                    orderings: Vec::new(),
                                    claims: Vec::new(),
                                    findings: vec![Finding::info(
                                        name,
                                        "scope",
                                        None,
                                        "static checks unavailable for variant or specification selection",
                                    )],
                                };
                            }
                            if *is_split {
                                if let Some(spec_name) = spec {
                                    return prove_split_spec(name, &source.file, program, &inv.variants, spec_name);
                                }
                            }
                            let proof = inv.prove.then_some(antt);
                            analyze_program_with_options_sync(
                                name,
                                &source.file,
                                program,
                                SyncOptions { model, synthesize, proof, progress: progress.as_ref().map(|p| (p.0, p.1, &p.2)), spec: spec.is_some() },
                            )
                        })
                    })
                    .collect();
                handles.into_iter().map(|h| h.join().expect("formal analysis worker panicked")).collect()
            })
        } else {
            prepared
                .iter()
                .map(|(name, source, program, is_split)| {
                    if (inv.spec.is_some() || !inv.variants.is_empty()) && !inv.prove {
                        return ModuleReport {
                            name: (*name).into(),
                            path: source.file.clone(),
                            orderings: Vec::new(),
                            claims: Vec::new(),
                            findings: vec![Finding::info(
                                name,
                                "scope",
                                None,
                                "static checks unavailable for variant or specification selection",
                            )],
                        };
                    }
                    if *is_split {
                        if let Some(spec_name) = spec {
                            return prove_split_spec(name, &source.file, program, &inv.variants, spec_name);
                        }
                    }
                    let proof = inv.prove.then_some(&antt);
                    analyze_program_with_options_sync(
                        name,
                        &source.file,
                        program,
                        SyncOptions { model, synthesize, proof, progress: progress.as_ref().map(|p| (p.0, p.1, &p.2)), spec: spec.is_some() },
                    )
                })
                .collect()
        };
        let antt = antt.into_inner().expect("antt checks mutex poisoned");
        let mut parsed = Vec::new();
        let mut modules = Vec::with_capacity(results.len());
        for ((name, source, program, _), mut module) in prepared.into_iter().zip(results) {
            if inv.prove {
                let alone = crate::Invocation { spec: None, ..inv.clone() };
                claims::confirm(&mut module.findings, source, &alone);
                claims::left_open(&mut module.findings, &program);
                spec.into_iter().for_each(|spec| crate::spec_proof::tidied(&mut module.findings, spec));
                module.claims = claims::answers(&module.findings, &program, &inv.variants);
            }
            if inv.spec.is_some() {
                // The explorer types an action's parameters by itself, so it answers for the built-in claims.
                module.claims.retain(|c| c.kind == danger_rt::claims::Kind::Invariant);
            }
            if inv.variants.is_empty() && inv.spec.is_none() {
                parsed.push((name.to_owned(), program));
            }
            modules.push(module);
        }
        let report = VerifyReport {
            model,
            modules,
            cross_module_findings: contracts::analyze_composition(&parsed),
        };
        let analysis = Self { report, inputs, antt, proves: inv.prove };
        if inv.prove {
            analysis.ensure_current()?;
        }
        Ok(Some(analysis))
    }

    /// Whether a proof was asked for, so that the claims have the prover's answers.
    pub(crate) fn proves(&self) -> bool {
        self.proves
    }

    /// The prover's answers, by claim.
    pub(crate) fn answers(&self, module: Option<&str>) -> Vec<danger_rt::claims::Claim> {
        let chosen = self.report.modules.iter().filter(|m| module.is_none_or(|name| name == m.name));
        chosen.flat_map(|m| m.claims.iter().cloned()).collect()
    }

    /// Why this analysis does not prove every invariant, for a build that relies on them all.
    pub(crate) fn shortfall(&self, invariants: usize, strict: bool) -> Option<String> {
        let failed = self.listed(|f| f.severity == Severity::Error || (strict && f.severity == Severity::Warning));
        let proved = self.report.all_findings().filter(|f| f.analysis == "unbounded" && f.severity == Severity::Pass).count();
        failed.or_else(|| (proved == 0 || proved != invariants).then(|| "no inductive proof for every invariant".to_owned()))
    }

    /// The faults that no claim speaks of. A proof that failed is not one: its claim says so.
    pub(crate) fn failure(&self, strict: bool, module: Option<&str>) -> Option<String> {
        let by_word = self.report.all_findings().filter_map(|f| f.certificate.as_ref()).any(|c| c.engine == Engine::Word);
        self.listed(|f| {
            let told = matches!(f.analysis, "unbounded" | "z3-cases" | "lemma" | "transition" | "progress")
                || (!by_word && f.analysis == "antt" && f.message.starts_with("AnTT lowering unsupported"));
            let counts = (f.severity == Severity::Error && !told) || (strict && f.severity == Severity::Warning);
            counts && module.is_none_or(|m| m == f.module)
        })
    }

    fn listed(&self, wanted: impl Fn(&Finding) -> bool) -> Option<String> {
        let errors: Vec<_> = self.report.all_findings()
            .filter(|f| wanted(f))
            .map(|f| format!("{} [{}] {}", f.module, f.analysis, f.message))
            .collect();
        (!errors.is_empty()).then(|| errors.join("\n"))
    }

    pub(crate) fn ensure_current(&self) -> Result<(), String> {
        for (path, text) in &self.inputs {
            if !std::fs::read_to_string(path).is_ok_and(|current| &current == text) {
                return Err(format!("--prove: {} changed during checking. Rerun the check.", path.display()));
            }
        }
        self.antt.ensure_current()
    }
}

/// `finding`, which a proof by cases gave of `claim`, with the claim it answers: a certificate
/// when the claim is proved and every split covers its steps, else the claim as its subject. The
/// certificate has the `limits` of the proof.
pub(crate) fn by_cases_of(finding: Finding, claim: &str, fate: &control::cases::Fate, covered: bool, variants: &[String], program: &Program, limits: &control::cases::Limits) -> Finding {
    use control::cases::Fate;
    let subject = |reason: String, stuck: Option<String>, taken: bool, declined: bool, cause: Option<danger_rt::claims::Cause>, next: &str| claims::Subject {
        kind: danger_rt::claims::Kind::Invariant,
        id: claim.to_owned(),
        reason,
        stuck,
        elsewhere: false,
        run: None,
        movers: Vec::new(),
        taken,
        declined,
        cause,
        trace: None,
        next: next.into(),
    };
    match fate {
        Fate::Proved if covered => finding.certified(Certificate {
            kind: danger_rt::claims::Kind::Invariant,
            invariant: claim.to_owned(),
            engine: Engine::Control,
            variants: variants.to_vec(),
            params: program.params.iter().map(|p| (p.name.clone(), if limits.held.contains(&p.name) { ParamScope::Only(crate::lexer::render(&p.value)) } else { ParamScope::Every })).collect(),
            assumptions: limits.assumed.iter().cloned().collect(),
            bounds: limits.bounds.iter().cloned().collect(),
            order: MemoryOrder::SequentiallyConsistent,
            arithmetic: Arithmetic::Wraps,
            outlives_panics: true,
            given: Vec::new(),
        }),
        Fate::Proved => finding.about(subject("a split does not cover its steps".into(), None, false, false, None, "split the action so that its cases cover every step")),
        Fate::Broken(_, Some(run)) => finding.about(claims::Subject {
            kind: danger_rt::claims::Kind::Invariant,
            id: claim.to_owned(),
            reason: "a run reaches a state that violates it".into(),
            stuck: None,
            elsewhere: false,
            run: Some(run.values.clone()),
            movers: run.movers.clone(),
            taken: true,
            declined: false,
            cause: None,
            trace: Some(run.text()),
            next: "fix the spec or the claim".into(),
        }),
        Fate::Broken(ctis, None) => {
            let stuck = ctis.iter().map(|c| c.text("    ")).collect::<Vec<_>>().join("\n");
            finding.about(subject("it is not inductive".into(), Some(stuck), false, false, None, "state the missing helper fact as a `lemma` in the spec"))
        }
        Fate::Initial(why) => finding.about(subject(why.clone(), None, true, false, None, "fix the spec or the claim")),
        Fate::Unknown(steps) => finding.about(subject(format!("z3 gave up on {} step(s)", steps.len()), None, false, true, Some(danger_rt::claims::Cause::GaveUp), "")),
        Fate::Unsettled(why) => finding.about(subject(why.clone(), None, false, false, None, "")),
    }
}

type Progress = Option<(bool, &'static str, Vec<String>)>;

fn prove_split_spec(name: &str, path: &Path, program: &Program, variants: &[String], spec: &str) -> ModuleReport {
    use control::cases::Fate;
    let plan = crate::spec_proof::PLAN.lock().unwrap_or_else(std::sync::PoisonError::into_inner).clone().unwrap_or_default();
    let mut findings = Vec::new();
    let analysis = "z3-cases";
    let outcome = match control::cases::prove(program, variants, &plan, spec, true) {
        Ok(outcome) => outcome,
        Err(why) => {
            findings.push(Finding::error(name, "unbounded", None, why));
            return ModuleReport { name: name.to_owned(), path: path.to_path_buf(), orderings: Vec::new(), claims: Vec::new(), findings };
        }
    };
    let covered = outcome.covers.is_empty();
    for (action, split, state) in &outcome.covers {
        let why = match state {
            Ok(values) => {
                let shown: Vec<String> = values.iter().take(48).map(|(n, v)| format!("{n} = {v}")).collect();
                format!("a state where every claim holds and the guard does, but a split word is outside its domain: {}", if shown.is_empty() { "nothing".to_owned() } else { shown.join(", ") })
            }
            Err(why) => why.clone(),
        };
        findings.push(Finding::error(name, analysis, None, format!("the split of `{action}` on {split} does not cover its steps: {why}")));
    }
    let within = outcome.limits.text(program);
    for (claim, line, lemma, fate) in &outcome.claims {
        let noun = if *lemma { "lemma" } else { "invariant" };
        let finding = match fate {
            Fate::Proved if covered => Finding::pass(name, analysis, Some(*line), format!("{noun} `{claim}`: proved for runs of every length{within}, by cases, whatever its arithmetic overflows to (z3)")),
            Fate::Proved => Finding::error(name, analysis, Some(*line), format!("{noun} `{claim}` is not proved: a split does not cover its steps")),
            Fate::Broken(_, Some(_)) => Finding::error(name, analysis, Some(*line), format!("{noun} `{claim}` is broken: a run reaches a state that violates it")),
            Fate::Broken(_, None) => Finding::error(name, analysis, Some(*line), format!("{noun} `{claim}` is not proved: it is not inductive")),
            Fate::Initial(why) => Finding::error(name, analysis, Some(*line), format!("{noun} `{claim}` is broken: {why}")),
            Fate::Unknown(steps) => Finding::error(name, analysis, Some(*line), format!("{noun} `{claim}` is not proved: z3 gave up on {} step(s)", steps.len())),
            Fate::Unsettled(why) => Finding::error(name, analysis, Some(*line), format!("{noun} `{claim}` is not proved: {why}")),
        };
        let finding = by_cases_of(finding, claim, fate, covered, variants, program, &outcome.limits);
        findings.push(finding);
    }
    ModuleReport { name: name.to_owned(), path: path.to_path_buf(), orderings: Vec::new(), claims: Vec::new(), findings }
}

struct SyncOptions<'a> {
    model: MemoryModel,
    synthesize: bool,
    proof: Option<&'a std::sync::Mutex<antt::Checks>>,
    progress: Option<(bool, &'static str, &'a Vec<String>)>,
    spec: bool,
}

fn analyze_program_with_options_sync(name: &str, path: &Path, program: &Program, opts: SyncOptions<'_>) -> ModuleReport {
    let SyncOptions { model, synthesize, proof, progress, spec } = opts;
    let prove = proof.is_some();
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
    let induction = if proof.is_some() {
        translation_val::discharge(name, program, &mut findings)
    } else {
        std::borrow::Cow::Borrowed(program)
    };
    // The prove lowering carries the run's --variant selection: a branch
    // that names a declared variant contributes only the selected side,
    // matching the branches this exploration can reach.
    let selected: Vec<String> =
        progress.as_ref().map(|(_, _, v)| (*v).clone()).unwrap_or_default();
    let lowered =
        proof.as_ref().map(|_| unbounded::lower_program_with_variants(&induction, &selected));
    let mut inductive = unbounded::analyze_with_smt(name, &induction, lowered.as_ref(), &selected);
    let mut by_control = false;
    if let Some(lowered) = &lowered {
        let dual = proof
            .as_ref()
            .is_some_and(|c| c.lock().expect("antt checks mutex poisoned").dual_kernel_active());
        (inductive, by_control) = antt::with_dual_kernel(dual, || {
            control::settle(name, path, &induction, &selected, inductive, lowered.is_ok(), spec)
        });
    }
    findings.extend(inductive);
    if proof.is_some() {
        if let Some((liveness_checked, mode, variants)) = progress.map(|p| (p.0, p.1, p.2.clone())) {
            findings.extend(progress::analyze(name, program, liveness_checked, mode));
            if !variants.is_empty() {
                // The selection is recorded, not reused: this run derived
                // its obligations fresh, folded to the selected branches.
                findings.push(Finding::pass(
                    name,
                    "scope",
                    None,
                    format!(
                        "proved with `--variant {}`: this run derived every obligation fresh from these model bytes, under a transition relation folded to the selected branches (a branch that names a declared variant contribute only the side the selection takes); nothing from an earlier model, variant, mode or solver is reused",
                        variants.join(", ")
                    ),
                ));
            }
        }
    }
    if let (Some(checks), Some(lowered)) = (proof, lowered) {
        let mut guard = checks.lock().expect("antt checks mutex poisoned");
        let mut checked = guard.analyze(name, path, &induction, &lowered);
        // AnTT only checks again what Z3 proves, so a claim that it cannot read stays proved.
        let proved: Vec<String> = findings.iter().filter_map(|f| f.certificate.as_ref()).map(|c| format!("AnTT lowering unsupported for invariant `{}`", c.invariant)).collect();
        let gap = |f: &Finding| by_control && f.message.starts_with("AnTT lowering unsupported") || proved.iter().any(|p| f.message.starts_with(p));
        for f in checked.iter_mut().filter(|f| gap(f)) {
            f.severity = Severity::Info;
        }
        findings.extend(checked);
    }
    findings.extend(bind::analyze(name, path, program));
    findings.extend(translation_val::analyze(name, path, program));
    findings.extend(prob_timing::analyze(name, program));
    findings.extend(pack::analyze(name, program));

    ModuleReport {
        name: name.to_owned(),
        path: path.to_owned(),
        claims: if prove { claims::answers(&findings, program, &selected) } else { Vec::new() },
        findings,
        orderings,
    }
}

/// What `check --prove` finds of the claims of `program`, which has its model applied, without the
/// explorer: the findings, and the answer for each claim. Each `run` that a finding names is the
/// prover's own, not yet repeated by the explorer.
pub(crate) fn prove_claims(name: &str, path: &Path, program: &Program, selected: &[String]) -> (Vec<Finding>, Vec<danger_rt::claims::Claim>) {
    let mut findings = Vec::new();
    let induction = translation_val::discharge(name, program, &mut findings);
    let lowered = unbounded::lower_program_with_variants(&induction, selected);
    let scalar = unbounded::analyze_with_smt(name, &induction, Some(&lowered), selected);
    findings.extend(control::settle(name, path, &induction, selected, scalar, lowered.is_ok(), false).0);
    let answers = claims::answers(&findings, program, selected);
    (findings, answers)
}

/// Danger's pure-`.dg` built-in Z3 solver is always available with zero external dependencies.
#[cfg(test)]
pub(crate) fn live_z3() -> bool {
    let _ = z3::prepare();
    true
}

#[cfg(test)]
pub(crate) fn inductive(name: &str, program: &Program, selected: &[String]) -> Vec<Finding> {
    let lowered = unbounded::lower_program_with_variants(program, selected);
    let scalar = unbounded::analyze_with_smt(name, program, Some(&lowered), selected);
    control::settle(name, Path::new(""), program, selected, scalar, lowered.is_ok(), false).0
}

#[cfg(test)]
pub fn analyze_program(
    name: &str,
    path: &Path,
    program: &Program,
    model: MemoryModel,
    synthesize: bool,
) -> ModuleReport {
    analyze_program_with_options_sync(
        name,
        path,
        program,
        SyncOptions { model, synthesize, proof: None, progress: None, spec: false },
    )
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
