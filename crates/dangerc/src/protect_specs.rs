//! `--protect-specs <git-ref>`: fail CI if declared specs (`invariant`, `transition`,
//! `property`, `refines`, `lemma`, `expect`, or newly added `accept` gaps) were weakened,
//! modified, or deleted relative to `<git-ref>`.
//!
//! Inspired by `mysticriverx/maracas` and `apenugon/maraca` (Apache-2.0).

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

use crate::ast::{Expectation, Invariant, Program, Property, Refines, SharedKind, Spec, Temporal, Tokens, Verdict};
use crate::cli::quoted;
use crate::lexer::{Kind, Token};

/// A single specification weakening, deletion, or newly added acceptance gap.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Violation {
    pub kind: &'static str,
    pub id: String,
    pub file: String,
    pub line: Option<u32>,
    pub reason: String,
    pub next: String,
}

/// Result of comparing current `.dg` specs against `<git-ref>`.
#[derive(Debug, Clone)]
pub struct Report {
    pub git_ref: String,
    pub violations: Vec<Violation>,
    /// Existing claims whose tokens changed but were proved semantically stronger (`new => old`).
    pub strengthened: Vec<String>,
}

impl Report {
    pub fn is_ok(&self) -> bool {
        self.violations.is_empty()
    }
}

/// Compares the current `.dg` file at `file` against its version at `git_ref`.
pub fn check_file(file: &Path, git_ref: &str) -> Result<Report, String> {
    let current_text = std::fs::read_to_string(file)
        .map_err(|e| format!("--protect-specs: cannot read {}: {e}", file.display()))?;
    let Some(base_text) = git_show_file(file, git_ref)? else {
        // File did not exist at `git_ref` (newly added model): nothing was weakened.
        return Ok(Report { git_ref: git_ref.to_owned(), violations: Vec::new(), strengthened: Vec::new() });
    };
    let display = file.display().to_string();
    let base_prog = parse_specs(&base_text, file)
        .map_err(|e| format!("--protect-specs: cannot parse `{git_ref}:{display}`: {e}"))?;
    let curr_prog = parse_specs(&current_text, file)
        .map_err(|e| format!("--protect-specs: cannot parse `{display}`: {e}"))?;
    let (violations, strengthened) = compare_programs_detailed(&display, git_ref, &base_prog, &curr_prog);
    Ok(Report { git_ref: git_ref.to_owned(), violations, strengthened })
}

/// Compares multiple `.dg` files against `git_ref` and aggregates violations.
pub fn check_files(files: &[PathBuf], git_ref: &str) -> Result<Report, String> {
    let mut violations = Vec::new();
    let mut strengthened = Vec::new();
    for file in files {
        let rep = check_file(file, git_ref)?;
        violations.extend(rep.violations);
        strengthened.extend(rep.strengthened);
    }
    Ok(Report { git_ref: git_ref.to_owned(), violations, strengthened })
}

/// Emits a spec-drift failure report in text, JSON, `--brief`, or `--sarif` format.
pub fn emit_failure(command: &str, input: &Path, report: &Report, json: bool) -> ExitCode {
    if json {
        let violations: Vec<String> = report
            .violations
            .iter()
            .map(|v| {
                let line = v.line.map_or_else(|| "null".to_owned(), |l| l.to_string());
                format!(
                    "{{\"kind\":{},\"id\":{},\"file\":{},\"line\":{line},\"reason\":{},\"next\":{}}}",
                    quoted(v.kind),
                    quoted(&v.id),
                    quoted(&v.file),
                    quoted(&v.reason),
                    quoted(&v.next),
                )
            })
            .collect();
        let out = format!(
            "{{\"version\":1,\"command\":{},\"file\":{},\"outcome\":\"spec_drift\",\"exit_code\":1,\"protect_specs\":{{\"ref\":{},\"ok\":false,\"violations\":[{}]}}}}",
            quoted(command),
            quoted(&input.to_string_lossy()),
            quoted(&report.git_ref),
            violations.join(","),
        );
        crate::cli::brief::emit(&out);
    } else {
        eprintln!(
            "error: --protect-specs {}: {} protected specification change(s) detected in {}",
            report.git_ref,
            report.violations.len(),
            input.display(),
        );
        for v in &report.violations {
            let loc = match v.line {
                Some(line) if line > 0 => format!("{}:{line}", v.file),
                _ => v.file.clone(),
            };
            eprintln!("  [{kind}] {loc}: {reason}\n    next: {next}", kind = v.kind, reason = v.reason, next = v.next);
        }
        println!("RESULT: SPEC_DRIFT");
    }
    ExitCode::from(1)
}

fn parse_specs(text: &str, file: &Path) -> Result<Program, String> {
    // Parse directly from tokens without reading neighbor files from the working tree,
    // so baseline `<git-ref>` files parse accurately even if neighbor files changed.
    let tokens = crate::lexer::lex(text).map_err(|e| format!("line {}: {}", e.line, e.message))?;
    match crate::parser::parse(tokens) {
        Ok(program) => Ok(program),
        Err(first_err) => crate::parsed(text, file)
            .map_err(|_| format!("line {}: {}", first_err.line, first_err.message)),
    }
}

/// Reads `<git_ref>:<rel_path>` via `git show`. Returns `Ok(None)` if `git_ref` is a valid
/// commit/tree-ish and the file did not exist at that ref.
fn git_show_file(file: &Path, git_ref: &str) -> Result<Option<String>, String> {
    let abs = file
        .canonicalize()
        .map_err(|e| format!("--protect-specs: cannot resolve {}: {e}", file.display()))?;
    let parent = abs.parent().unwrap_or(Path::new("."));
    let top = Command::new("git")
        .arg("-C")
        .arg(parent)
        .args(["rev-parse", "--show-toplevel"])
        .output()
        .map_err(|e| format!("--protect-specs: cannot run git: {e}"))?;
    if !top.status.success() {
        return Err(format!(
            "--protect-specs: {} is not inside a git repository ({})",
            file.display(),
            String::from_utf8_lossy(&top.stderr).trim()
        ));
    }
    let root_str = String::from_utf8_lossy(&top.stdout).trim().to_owned();
    let root = Path::new(&root_str)
        .canonicalize()
        .unwrap_or_else(|_| PathBuf::from(&root_str));
    let rel = abs
        .strip_prefix(&root)
        .map_err(|_| format!("--protect-specs: {} is outside git root {}", abs.display(), root.display()))?;
    let rel_git = rel.to_string_lossy().replace('\\', "/");

    // Verify `git_ref` itself resolves to a valid commit or tree.
    let valid_ref = Command::new("git")
        .arg("-C")
        .arg(&root)
        .args(["rev-parse", "--verify", "--quiet", &format!("{git_ref}^{{tree}}")])
        .output()
        .map_err(|e| format!("--protect-specs: cannot run git: {e}"))?;
    if !valid_ref.status.success() {
        return Err(format!("--protect-specs: unknown git ref `{git_ref}`"));
    }

    let spec = format!("{git_ref}:{rel_git}");
    let exists = Command::new("git")
        .arg("-C")
        .arg(&root)
        .args(["cat-file", "-e", &spec])
        .output()
        .map_err(|e| format!("--protect-specs: cannot run git: {e}"))?;
    if !exists.status.success() {
        return Ok(None);
    }

    let shown = Command::new("git")
        .arg("-C")
        .arg(&root)
        .args(["show", &spec])
        .output()
        .map_err(|e| format!("--protect-specs: cannot run git show: {e}"))?;
    if !shown.status.success() {
        return Err(format!(
            "--protect-specs: `git show {spec}` failed: {}",
            String::from_utf8_lossy(&shown.stderr).trim()
        ));
    }
    String::from_utf8(shown.stdout)
        .map(Some)
        .map_err(|_| format!("--protect-specs: `{spec}` is not valid UTF-8"))
}

/// Pure AST comparison between a baseline `Program` (at `git_ref`) and the current `Program`.
/// Adding new claims, lemmas, or expectations — removing `accept` gaps — or rewriting an
/// existing invariant/lemma to a provably stronger formula (`new => old`) is allowed.
#[allow(dead_code)]
pub fn compare_programs(file: &str, git_ref: &str, base: &Program, curr: &Program) -> Vec<Violation> {
    compare_programs_detailed(file, git_ref, base, curr).0
}

/// Like [`compare_programs`], also returning the names of existing claims accepted as provably
/// stronger rewrites (`new => old`).
pub fn compare_programs_detailed(
    file: &str,
    git_ref: &str,
    base: &Program,
    curr: &Program,
) -> (Vec<Violation>, Vec<String>) {
    let mut out = Vec::new();
    let mut strengthened = Vec::new();
    compare_invariants(
        file,
        git_ref,
        ("invariant", "removed_invariant", "modified_invariant"),
        base,
        curr,
        None,
        &base.invariants,
        &curr.invariants,
        &mut out,
        &mut strengthened,
    );
    compare_invariants(
        file,
        git_ref,
        ("transition", "removed_transition", "modified_transition"),
        base,
        curr,
        None,
        &base.transitions,
        &curr.transitions,
        &mut out,
        &mut strengthened,
    );
    compare_invariants(
        file,
        git_ref,
        ("lemma", "removed_lemma", "modified_lemma"),
        base,
        curr,
        None,
        &base.lemmas,
        &curr.lemmas,
        &mut out,
        &mut strengthened,
    );
    compare_properties(file, git_ref, "", &base.properties, &curr.properties, &mut out);
    compare_refinements(file, git_ref, &base.refinements, &curr.refinements, &mut out);
    compare_specs(file, git_ref, base, curr, &base.specs, &curr.specs, &mut out, &mut strengthened);
    compare_acceptances(file, git_ref, &base.acceptances, &curr.acceptances, &mut out);
    compare_expectations(file, git_ref, &base.expectations, &curr.expectations, &mut out);
    (out, strengthened)
}

fn norm_tokens(tokens: &Tokens) -> Vec<&str> {
    tokens.iter().map(|t| t.text.as_str()).collect()
}

fn first_line(tokens: &Tokens) -> Option<u32> {
    tokens.first().map(|t| t.line).filter(|&l| l > 0)
}

#[allow(clippy::too_many_arguments)]
fn compare_invariants(
    file: &str,
    git_ref: &str,
    (noun, removed_kind, modified_kind): (&str, &'static str, &'static str),
    base_prog: &Program,
    curr_prog: &Program,
    spec: Option<(&Spec, &Spec)>,
    base: &[Invariant],
    curr: &[Invariant],
    out: &mut Vec<Violation>,
    strengthened: &mut Vec<String>,
) {
    let curr_by_name: BTreeMap<&str, &Invariant> = curr.iter().map(|c| (c.name.as_str(), c)).collect();
    for b in base {
        let qualified = spec.map_or_else(|| b.name.clone(), |(s, _)| format!("{}.{}", s.name, b.name));
        match curr_by_name.get(b.name.as_str()) {
            None => out.push(Violation {
                kind: removed_kind,
                id: qualified,
                file: file.to_owned(),
                line: None,
                reason: format!("{noun} `{}` was removed relative to `{git_ref}`", b.name),
                next: format!("restore {noun} `{}` or update the protected baseline", b.name),
            }),
            Some(c) => {
                if norm_tokens(&b.expr) != norm_tokens(&c.expr) || b.when != c.when {
                    let allow_semantic = b.when == c.when
                        && matches!(noun, "invariant" | "spec invariant" | "lemma" | "spec lemma");
                    if allow_semantic && implies_via_z3(base_prog, curr_prog, spec, &c.expr, &b.expr) {
                        strengthened.push(qualified);
                        continue;
                    }
                    out.push(Violation {
                        kind: modified_kind,
                        id: qualified,
                        file: file.to_owned(),
                        line: first_line(&c.expr),
                        reason: format!("{noun} `{}` was modified relative to `{git_ref}`", b.name),
                        next: format!("restore {noun} `{}` to match `{git_ref}`, or add a new stronger {noun} instead", b.name),
                    });
                }
            }
        }
    }
}

#[derive(PartialEq, Eq)]
enum NormTemporal<'a> {
    LeadsTo(Vec<&'a str>, Vec<&'a str>),
    AlwaysEventually(Vec<&'a str>),
    Eventually(Vec<&'a str>),
    EventuallyAlways(Vec<&'a str>),
    Within(Box<NormTemporal<'a>>, Vec<&'a str>),
    WithinTicks(Box<NormTemporal<'a>>, Vec<&'a str>),
}

fn norm_temporal(t: &Temporal) -> NormTemporal<'_> {
    match t {
        Temporal::LeadsTo { p, q } => NormTemporal::LeadsTo(norm_tokens(p), norm_tokens(q)),
        Temporal::AlwaysEventually { p } => NormTemporal::AlwaysEventually(norm_tokens(p)),
        Temporal::Eventually { p } => NormTemporal::Eventually(norm_tokens(p)),
        Temporal::EventuallyAlways { p } => NormTemporal::EventuallyAlways(norm_tokens(p)),
        Temporal::Within { formula, steps } => NormTemporal::Within(Box::new(norm_temporal(formula)), norm_tokens(steps)),
        Temporal::WithinTicks { formula, ticks } => NormTemporal::WithinTicks(Box::new(norm_temporal(formula)), norm_tokens(ticks)),
    }
}

fn norm_forall(forall: &Option<(String, Tokens)>) -> Option<(&str, Vec<&str>)> {
    forall.as_ref().map(|(v, domain)| (v.as_str(), norm_tokens(domain)))
}

fn compare_properties(
    file: &str,
    git_ref: &str,
    prefix: &str,
    base: &[Property],
    curr: &[Property],
    out: &mut Vec<Violation>,
) {
    let curr_by_name: BTreeMap<&str, &Property> = curr.iter().map(|p| (p.name.as_str(), p)).collect();
    for b in base {
        let id = if prefix.is_empty() { b.name.clone() } else { format!("{prefix}.{}", b.name) };
        match curr_by_name.get(b.name.as_str()) {
            None => out.push(Violation {
                kind: "removed_property",
                id: id.clone(),
                file: file.to_owned(),
                line: None,
                reason: format!("property `{id}` was removed relative to `{git_ref}`"),
                next: format!("restore property `{id}` or update the protected baseline"),
            }),
            Some(c) => {
                if norm_forall(&b.forall) != norm_forall(&c.forall) || norm_temporal(&b.formula) != norm_temporal(&c.formula) {
                    out.push(Violation {
                        kind: "modified_property",
                        id: id.clone(),
                        file: file.to_owned(),
                        line: first_line(c.formula.goal()),
                        reason: format!("property `{id}` was modified relative to `{git_ref}`"),
                        next: format!("restore property `{id}` to match `{git_ref}`, or add a new property instead"),
                    });
                }
            }
        }
    }
}

fn compare_refinements(
    file: &str,
    git_ref: &str,
    base: &[Refines],
    curr: &[Refines],
    out: &mut Vec<Violation>,
) {
    let curr_by_spec: BTreeMap<&str, &Refines> = curr.iter().map(|r| (r.spec.as_str(), r)).collect();
    for b in base {
        match curr_by_spec.get(b.spec.as_str()) {
            None => out.push(Violation {
                kind: "removed_refines",
                id: b.spec.clone(),
                file: file.to_owned(),
                line: None,
                reason: format!("`refines {}` was removed relative to `{git_ref}`", b.spec),
                next: format!("restore `refines {}` or update the protected baseline", b.spec),
            }),
            Some(c) => {
                let curr_fields: BTreeMap<&str, Vec<&str>> = c
                    .fields
                    .iter()
                    .map(|(k, v)| (k.as_str(), norm_tokens(v)))
                    .collect();
                let changed = b.linearizable != c.linearizable || b.fields.iter().any(|(k, v)| {
                    curr_fields.get(k.as_str()).is_none_or(|cv| *cv != norm_tokens(v))
                });
                if changed {
                    out.push(Violation {
                        kind: "modified_refines",
                        id: b.spec.clone(),
                        file: file.to_owned(),
                        line: (c.line > 0).then_some(c.line),
                        reason: format!("`refines {}` mapping was modified relative to `{git_ref}`", b.spec),
                        next: format!("restore `refines {}` to match `{git_ref}`", b.spec),
                    });
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn compare_specs(
    file: &str,
    git_ref: &str,
    base_prog: &Program,
    curr_prog: &Program,
    base: &[Spec],
    curr: &[Spec],
    out: &mut Vec<Violation>,
    strengthened: &mut Vec<String>,
) {
    let curr_by_name: BTreeMap<&str, &Spec> = curr.iter().map(|s| (s.name.as_str(), s)).collect();
    for b in base {
        match curr_by_name.get(b.name.as_str()) {
            None => out.push(Violation {
                kind: "removed_spec",
                id: b.name.clone(),
                file: file.to_owned(),
                line: None,
                reason: format!("spec `{}` was removed relative to `{git_ref}`", b.name),
                next: format!("restore spec `{}` or update the protected baseline", b.name),
            }),
            Some(c) => {
                compare_invariants(
                    file,
                    git_ref,
                    ("spec invariant", "removed_invariant", "modified_invariant"),
                    base_prog,
                    curr_prog,
                    Some((b, c)),
                    &b.invariants,
                    &c.invariants,
                    out,
                    strengthened,
                );
                compare_invariants(
                    file,
                    git_ref,
                    ("spec lemma", "removed_lemma", "modified_lemma"),
                    base_prog,
                    curr_prog,
                    Some((b, c)),
                    &b.lemmas,
                    &c.lemmas,
                    out,
                    strengthened,
                );
                compare_properties(file, git_ref, &b.name, &b.properties, &c.properties, out);
            }
        }
    }
}

fn compare_acceptances(
    file: &str,
    git_ref: &str,
    base: &[crate::ast::Acceptance],
    curr: &[crate::ast::Acceptance],
    out: &mut Vec<Violation>,
) {
    for c in curr {
        let existed = base.iter().any(|b| b.claim == c.claim);
        if !existed {
            out.push(Violation {
                kind: "added_accept",
                id: c.claim.clone(),
                file: file.to_owned(),
                line: (c.line > 0).then_some(c.line),
                reason: format!("new `accept {}` gap was added relative to `{git_ref}`", c.claim),
                next: format!("fix the underlying gap and remove `accept {}`", c.claim),
            });
        }
    }
}

fn expect_key(exp: &Expectation) -> (Vec<String>, Option<String>) {
    let mut vars = exp.variants.clone();
    vars.sort();
    (vars, exp.model.clone())
}

fn format_expect_key(variants: &[String], model: &Option<String>) -> String {
    let mut s = format!("[{}]", variants.join(", "));
    if let Some(m) = model {
        s.push_str(&format!(" model {m}"));
    }
    s
}

fn verdict_preserved(base: &Verdict, curr: &Verdict) -> bool {
    if base == curr {
        return true;
    }
    match (base, curr) {
        (Verdict::Pass, Verdict::Proved { .. }) => true,
        (Verdict::Proved { claim: bc, given: bg }, Verdict::Proved { claim: cc, given: cg }) => {
            bc == cc && cg.iter().all(|g| bg.contains(g))
        }
        (Verdict::Violates(bv), Verdict::Violates(cv)) => bv.iter().all(|v| cv.contains(v)),
        _ => false,
    }
}

fn compare_expectations(
    file: &str,
    git_ref: &str,
    base: &[Expectation],
    curr: &[Expectation],
    out: &mut Vec<Violation>,
) {
    for b in base {
        let key = expect_key(b);
        let label = format_expect_key(&key.0, &key.1);
        let matches: Vec<&Expectation> = curr.iter().filter(|c| expect_key(c) == key).collect();
        if matches.is_empty() {
            out.push(Violation {
                kind: "removed_expect",
                id: label.clone(),
                file: file.to_owned(),
                line: None,
                reason: format!("`expect {label} => {}` was removed relative to `{git_ref}`", b.verdict),
                next: format!("restore `expect {label} => {};`", b.verdict),
            });
            continue;
        }
        let preserved = matches.iter().any(|c| {
            let main_ok = verdict_preserved(&b.verdict, &c.verdict);
            let local_ok = match (&b.local_verdict, &c.local_verdict) {
                (None, _) => true,
                (Some(bl), Some(cl)) => verdict_preserved(bl, cl),
                (Some(bl), None) => verdict_preserved(bl, &c.verdict),
            };
            main_ok && local_ok
        });
        if !preserved {
            let first = matches[0];
            out.push(Violation {
                kind: "modified_expect",
                id: label.clone(),
                file: file.to_owned(),
                line: (first.line > 0).then_some(first.line),
                reason: format!(
                    "`expect {label}` verdict changed from `{}` to `{}` relative to `{git_ref}`",
                    b.verdict, first.verdict
                ),
                next: format!("restore `expect {label} => {};`", b.verdict),
            });
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ScalarType {
    Bool,
    Unsigned(u32),
    Signed(u32),
}

impl ScalarType {
    fn parse(ty: &str) -> Option<Self> {
        match ty.trim() {
            "bool" => Some(Self::Bool),
            "u8" => Some(Self::Unsigned(8)),
            "u16" => Some(Self::Unsigned(16)),
            "u32" => Some(Self::Unsigned(32)),
            "u64" | "usize" => Some(Self::Unsigned(64)),
            "i8" => Some(Self::Signed(8)),
            "i16" => Some(Self::Signed(16)),
            "i32" => Some(Self::Signed(32)),
            "i64" | "isize" => Some(Self::Signed(64)),
            _ => None,
        }
    }

    fn is_bool(self) -> bool {
        matches!(self, Self::Bool)
    }

    fn is_signed(self) -> bool {
        matches!(self, Self::Signed(_))
    }

    fn bits(self) -> u32 {
        match self {
            Self::Bool => 1,
            Self::Unsigned(b) | Self::Signed(b) => b,
        }
    }

    fn bounds(self) -> Option<(i128, i128)> {
        match self {
            Self::Bool => None,
            Self::Unsigned(bits) => {
                let max = if bits >= 64 { u64::MAX as i128 } else { (1i128 << bits) - 1 };
                Some((0, max))
            }
            Self::Signed(bits) => {
                let min = -(1i128 << (bits - 1));
                let max = (1i128 << (bits - 1)) - 1;
                Some((min, max))
            }
        }
    }

    fn smt_bv_sort(self) -> String {
        match self {
            Self::Bool => "Bool".to_owned(),
            Self::Unsigned(b) | Self::Signed(b) => format!("(_ BitVec {b})"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VarType {
    Scalar(ScalarType),
    Array { elem: ScalarType, len: Option<u64> },
}

fn parse_array_len(tokens: &[Token], params: &[crate::ast::Param]) -> Option<u64> {
    if let [tok] = tokens {
        if tok.kind == Kind::Literal {
            return parse_int_literal(&tok.text).and_then(|(v, _)| u64::try_from(v).ok());
        }
        if let Some(p) = params.iter().find(|p| p.name == tok.text) {
            return parse_array_len(&p.value, &[]);
        }
    }
    None
}

fn parse_var_type(tokens: &[Token], params: &[crate::ast::Param]) -> Option<VarType> {
    if let [open, inner @ .., close] = tokens {
        if open.is("[") && close.is("]") {
            let parts = crate::sugar::split_top(inner, ";");
            if let [elem_toks, len_toks] = parts.as_slice() {
                let elem = ScalarType::parse(&crate::lexer::render(elem_toks))?;
                return Some(VarType::Array { elem, len: parse_array_len(len_toks, params) });
            }
            return None;
        }
    }
    ScalarType::parse(&crate::lexer::render(tokens)).map(VarType::Scalar)
}

fn smt_int(v: i128) -> String {
    if v < 0 {
        format!("(- {})", v.unsigned_abs())
    } else {
        v.to_string()
    }
}

fn collect_env(program: &Program, spec: Option<&Spec>) -> BTreeMap<String, VarType> {
    let mut env = BTreeMap::new();
    for p in &program.params {
        if let Some(vt) = ScalarType::parse(&crate::lexer::render(&p.ty)) {
            env.insert(p.name.clone(), VarType::Scalar(vt));
        }
    }
    if let Some(s) = spec {
        for v in &s.vars {
            if let Some(vt) = parse_var_type(&v.ty, &program.params) {
                env.insert(v.name.clone(), vt);
            }
        }
    } else {
        for s in &program.shared {
            match &s.kind {
                SharedKind::Atomic { prim } => {
                    if let Some(vt) = ScalarType::parse(prim) {
                        env.insert(s.name.clone(), VarType::Scalar(vt));
                    }
                }
                SharedKind::AtomicArray { prim, len } => {
                    if let Some(elem) = ScalarType::parse(prim) {
                        env.insert(s.name.clone(), VarType::Array { elem, len: parse_array_len(len, &program.params) });
                    }
                }
                SharedKind::Mutex { .. } => {}
            }
        }
        for a in &program.auxes {
            if let Some(vt) = parse_var_type(&a.ty, &program.params) {
                env.insert(a.name.clone(), vt);
            }
        }
    }
    env
}

struct SmtExpr {
    smt: String,
    ty: Option<ScalarType>,
    is_bool: bool,
}

struct ExprParser<'a> {
    tokens: &'a [Token],
    pos: usize,
    env: &'a BTreeMap<String, VarType>,
    used: BTreeSet<String>,
    guards: Vec<String>,
    nonlinear: bool,
}

impl<'a> ExprParser<'a> {
    fn peek(&self) -> Option<&'a Token> {
        self.tokens.get(self.pos)
    }

    fn eat(&mut self, text: &str) -> bool {
        if self.peek().is_some_and(|t| t.text == text) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn parse_bool_expr(&mut self) -> Option<SmtExpr> {
        let e = self.parse_or()?;
        if self.pos != self.tokens.len() || !e.is_bool {
            return None;
        }
        Some(e)
    }

    fn parse_or(&mut self) -> Option<SmtExpr> {
        let mut lhs = self.parse_and()?;
        while self.eat("||") {
            let rhs = self.parse_and()?;
            if !lhs.is_bool || !rhs.is_bool {
                return None;
            }
            lhs = SmtExpr { smt: format!("(or {} {})", lhs.smt, rhs.smt), ty: Some(ScalarType::Bool), is_bool: true };
        }
        Some(lhs)
    }

    fn parse_and(&mut self) -> Option<SmtExpr> {
        let mut lhs = self.parse_cmp()?;
        while self.eat("&&") {
            let rhs = self.parse_cmp()?;
            if !lhs.is_bool || !rhs.is_bool {
                return None;
            }
            lhs = SmtExpr { smt: format!("(and {} {})", lhs.smt, rhs.smt), ty: Some(ScalarType::Bool), is_bool: true };
        }
        Some(lhs)
    }

    fn parse_cmp(&mut self) -> Option<SmtExpr> {
        let lhs = self.parse_add()?;
        let op = match self.peek().map(|t| t.text.as_str()) {
            Some(op @ ("==" | "!=" | "<" | "<=" | ">" | ">=")) => {
                self.pos += 1;
                op
            }
            _ => return Some(lhs),
        };
        let rhs = self.parse_add()?;
        if lhs.is_bool != rhs.is_bool {
            return None;
        }
        if lhs.is_bool && !matches!(op, "==" | "!=") {
            return None;
        }
        let smt = match op {
            "==" => format!("(= {} {})", lhs.smt, rhs.smt),
            "!=" => format!("(distinct {} {})", lhs.smt, rhs.smt),
            "<" | "<=" | ">" | ">=" => format!("({op} {} {})", lhs.smt, rhs.smt),
            _ => return None,
        };
        Some(SmtExpr { smt, ty: Some(ScalarType::Bool), is_bool: true })
    }

    fn parse_add(&mut self) -> Option<SmtExpr> {
        let mut lhs = self.parse_mul()?;
        while let Some(op @ ("+" | "-")) = self.peek().map(|t| t.text.as_str()) {
            self.pos += 1;
            let rhs = self.parse_mul()?;
            if lhs.is_bool || rhs.is_bool {
                return None;
            }
            let ty = combine_int_types(lhs.ty, rhs.ty)?;
            let smt = format!("({op} {} {})", lhs.smt, rhs.smt);
            if let Some((min, max)) = ty.and_then(ScalarType::bounds) {
                self.guards.push(format!("(and (>= {smt} {}) (<= {smt} {}))", smt_int(min), smt_int(max)));
            }
            lhs = SmtExpr { smt, ty, is_bool: false };
        }
        Some(lhs)
    }

    fn parse_mul(&mut self) -> Option<SmtExpr> {
        let mut lhs = self.parse_unary()?;
        while self.eat("*") {
            let rhs = self.parse_unary()?;
            if lhs.is_bool || rhs.is_bool {
                return None;
            }
            let ty = combine_int_types(lhs.ty, rhs.ty)?;
            let smt = format!("(* {} {})", lhs.smt, rhs.smt);
            self.nonlinear = true;
            if let Some((min, max)) = ty.and_then(ScalarType::bounds) {
                self.guards.push(format!("(and (>= {smt} {}) (<= {smt} {}))", smt_int(min), smt_int(max)));
            }
            lhs = SmtExpr { smt, ty, is_bool: false };
        }
        Some(lhs)
    }

    fn parse_unary(&mut self) -> Option<SmtExpr> {
        if self.eat("!") {
            let inner = self.parse_unary()?;
            if !inner.is_bool {
                return None;
            }
            return Some(SmtExpr { smt: format!("(not {})", inner.smt), ty: Some(ScalarType::Bool), is_bool: true });
        }
        if self.eat("-") {
            let inner = self.parse_unary()?;
            if inner.is_bool {
                return None;
            }
            let smt = format!("(- {})", inner.smt);
            if let Some((min, max)) = inner.ty.and_then(ScalarType::bounds) {
                self.guards.push(format!("(and (>= {smt} {}) (<= {smt} {}))", smt_int(min), smt_int(max)));
            }
            return Some(SmtExpr { smt, ty: inner.ty, is_bool: false });
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> Option<SmtExpr> {
        if self.eat("(") {
            let inner = self.parse_or()?;
            if !self.eat(")") {
                return None;
            }
            return Some(inner);
        }
        let tok = self.peek()?;
        match tok.kind {
            Kind::Ident => {
                self.pos += 1;
                match tok.text.as_str() {
                    "true" => Some(SmtExpr { smt: "true".to_owned(), ty: Some(ScalarType::Bool), is_bool: true }),
                    "false" => Some(SmtExpr { smt: "false".to_owned(), ty: Some(ScalarType::Bool), is_bool: true }),
                    name => {
                        let VarType::Scalar(vt) = *self.env.get(name)? else {
                            return None;
                        };
                        self.used.insert(name.to_owned());
                        Some(SmtExpr { smt: name.to_owned(), ty: Some(vt), is_bool: vt.is_bool() })
                    }
                }
            }
            Kind::Literal => {
                self.pos += 1;
                let (val, ty) = parse_int_literal(&tok.text)?;
                Some(SmtExpr { smt: smt_int(val), ty, is_bool: false })
            }
            _ => None,
        }
    }
}

fn combine_int_types(a: Option<ScalarType>, b: Option<ScalarType>) -> Option<Option<ScalarType>> {
    match (a, b) {
        (Some(ta), Some(tb)) if ta == tb => Some(Some(ta)),
        (Some(_), Some(_)) => None,
        (Some(t), None) | (None, Some(t)) => Some(Some(t)),
        (None, None) => Some(None),
    }
}

fn parse_int_literal(raw: &str) -> Option<(i128, Option<ScalarType>)> {
    let clean = raw.replace('_', "");
    let suffixes = [
        ("u8", ScalarType::Unsigned(8)),
        ("u16", ScalarType::Unsigned(16)),
        ("u32", ScalarType::Unsigned(32)),
        ("u64", ScalarType::Unsigned(64)),
        ("usize", ScalarType::Unsigned(64)),
        ("i8", ScalarType::Signed(8)),
        ("i16", ScalarType::Signed(16)),
        ("i32", ScalarType::Signed(32)),
        ("i64", ScalarType::Signed(64)),
        ("isize", ScalarType::Signed(64)),
    ];
    let (digits, ty) = suffixes
        .iter()
        .find_map(|(suf, vt)| clean.strip_suffix(suf).map(|d| (d, Some(*vt))))
        .unwrap_or((clean.as_str(), None));
    let val = if let Some(hex) = digits.strip_prefix("0x").or_else(|| digits.strip_prefix("0X")) {
        i128::from_str_radix(hex, 16).ok()?
    } else if let Some(bin) = digits.strip_prefix("0b").or_else(|| digits.strip_prefix("0B")) {
        i128::from_str_radix(bin, 2).ok()?
    } else {
        digits.parse::<i128>().ok()?
    };
    Some((val, ty))
}

fn needs_bv(tokens: &[Token], env: &BTreeMap<String, VarType>) -> bool {
    tokens.iter().any(|t| {
        matches!(t.text.as_str(), "&" | "|" | "^" | "<<" | ">>" | "/" | "%" | "[" | "]" | "as")
            || matches!(env.get(&t.text), Some(VarType::Array { .. }))
    })
}

fn bv_lit(bits: u32, v: i128) -> Option<String> {
    let max_u = if bits >= 64 { u64::MAX as i128 } else { (1i128 << bits) - 1 };
    let min_s = -(1i128 << (bits - 1));
    if v < min_s || v > max_u {
        return None;
    }
    let raw = if v < 0 {
        if bits == 64 { (v as i64) as u64 as u128 } else { (1u128 << bits) - v.unsigned_abs() }
    } else {
        v as u128
    };
    Some(format!("(_ bv{raw} {bits})"))
}

fn bv_resize(expr: &str, from: ScalarType, to: ScalarType) -> String {
    let (fw, tw) = (from.bits(), to.bits());
    if fw == tw {
        expr.to_owned()
    } else if tw < fw {
        format!("((_ extract {} 0) {expr})", tw - 1)
    } else if from.is_signed() {
        format!("((_ sign_extend {}) {expr})", tw - fw)
    } else {
        format!("((_ zero_extend {}) {expr})", tw - fw)
    }
}

#[derive(Clone)]
enum BvExpr {
    Bool(String),
    Int { smt: String, ty: Option<ScalarType>, lit: Option<i128> },
}

struct BvExprParser<'a> {
    tokens: &'a [Token],
    pos: usize,
    env: &'a BTreeMap<String, VarType>,
    used: BTreeSet<String>,
    used_array: bool,
    guards: Vec<String>,
}

impl<'a> BvExprParser<'a> {
    fn peek(&self) -> Option<&'a Token> {
        self.tokens.get(self.pos)
    }

    fn eat(&mut self, text: &str) -> bool {
        if self.peek().is_some_and(|t| t.text == text) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn unify_ints(&self, a: &BvExpr, b: &BvExpr) -> Option<(String, String, ScalarType)> {
        let (BvExpr::Int { smt: sa, ty: ta, lit: la }, BvExpr::Int { smt: sb, ty: tb, lit: lb }) = (a, b) else {
            return None;
        };
        let ty = match (*ta, *tb) {
            (Some(x), Some(y)) if x == y => x,
            (Some(_), Some(_)) => return None,
            (Some(x), None) | (None, Some(x)) => x,
            (None, None) => ScalarType::Unsigned(64),
        };
        let sa = if ta.is_none() { bv_lit(ty.bits(), (*la)?)? } else { sa.clone() };
        let sb = if tb.is_none() { bv_lit(ty.bits(), (*lb)?)? } else { sb.clone() };
        Some((sa, sb, ty))
    }

    fn parse_bool_expr(&mut self) -> Option<String> {
        match self.parse_or()? {
            BvExpr::Bool(s) if self.pos == self.tokens.len() => Some(s),
            _ => None,
        }
    }

    fn parse_or(&mut self) -> Option<BvExpr> {
        let mut lhs = self.parse_and()?;
        while self.eat("||") {
            let (BvExpr::Bool(a), BvExpr::Bool(b)) = (lhs, self.parse_and()?) else { return None };
            lhs = BvExpr::Bool(format!("(or {a} {b})"));
        }
        Some(lhs)
    }

    fn parse_and(&mut self) -> Option<BvExpr> {
        let mut lhs = self.parse_bitor()?;
        while self.eat("&&") {
            let (BvExpr::Bool(a), BvExpr::Bool(b)) = (lhs, self.parse_bitor()?) else { return None };
            lhs = BvExpr::Bool(format!("(and {a} {b})"));
        }
        Some(lhs)
    }

    fn parse_bitor(&mut self) -> Option<BvExpr> {
        let mut lhs = self.parse_bitxor()?;
        while self.eat("|") {
            let rhs = self.parse_bitxor()?;
            let (a, b, ty) = self.unify_ints(&lhs, &rhs)?;
            lhs = BvExpr::Int { smt: format!("(bvor {a} {b})"), ty: Some(ty), lit: None };
        }
        Some(lhs)
    }

    fn parse_bitxor(&mut self) -> Option<BvExpr> {
        let mut lhs = self.parse_bitand()?;
        while self.eat("^") {
            let rhs = self.parse_bitand()?;
            let (a, b, ty) = self.unify_ints(&lhs, &rhs)?;
            lhs = BvExpr::Int { smt: format!("(bvxor {a} {b})"), ty: Some(ty), lit: None };
        }
        Some(lhs)
    }

    fn parse_bitand(&mut self) -> Option<BvExpr> {
        let mut lhs = self.parse_cmp()?;
        while self.eat("&") {
            let rhs = self.parse_cmp()?;
            let (a, b, ty) = self.unify_ints(&lhs, &rhs)?;
            lhs = BvExpr::Int { smt: format!("(bvand {a} {b})"), ty: Some(ty), lit: None };
        }
        Some(lhs)
    }

    fn parse_cmp(&mut self) -> Option<BvExpr> {
        let lhs = self.parse_shift()?;
        let op = match self.peek().map(|t| t.text.as_str()) {
            Some(op @ ("==" | "!=" | "<" | "<=" | ">" | ">=")) => {
                self.pos += 1;
                op
            }
            _ => return Some(lhs),
        };
        let rhs = self.parse_shift()?;
        if let (BvExpr::Bool(a), BvExpr::Bool(b)) = (&lhs, &rhs) {
            return match op {
                "==" => Some(BvExpr::Bool(format!("(= {a} {b})"))),
                "!=" => Some(BvExpr::Bool(format!("(distinct {a} {b})"))),
                _ => None,
            };
        }
        let (a, b, ty) = self.unify_ints(&lhs, &rhs)?;
        let smt = match (op, ty.is_signed()) {
            ("==", _) => format!("(= {a} {b})"),
            ("!=", _) => format!("(distinct {a} {b})"),
            ("<", false) => format!("(bvult {a} {b})"),
            ("<=", false) => format!("(bvule {a} {b})"),
            (">", false) => format!("(bvugt {a} {b})"),
            (">=", false) => format!("(bvuge {a} {b})"),
            ("<", true) => format!("(bvslt {a} {b})"),
            ("<=", true) => format!("(bvsle {a} {b})"),
            (">", true) => format!("(bvsgt {a} {b})"),
            (">=", true) => format!("(bvsge {a} {b})"),
            _ => return None,
        };
        Some(BvExpr::Bool(smt))
    }

    fn parse_shift(&mut self) -> Option<BvExpr> {
        let mut lhs = self.parse_add()?;
        while let Some(op @ ("<<" | ">>")) = self.peek().map(|t| t.text.as_str()) {
            self.pos += 1;
            let rhs = self.parse_add()?;
            let BvExpr::Int { smt: la, ty: lt, lit: ll } = lhs else { return None };
            let BvExpr::Int { smt: ra, ty: rt, lit: rl } = rhs else { return None };
            let ty = lt.unwrap_or(ScalarType::Unsigned(64));
            let w = ty.bits();
            let a = if lt.is_none() { bv_lit(w, ll?)? } else { la };
            let rty = rt.unwrap_or(ScalarType::Unsigned(64));
            let r_raw = if rt.is_none() { bv_lit(rty.bits(), rl?)? } else { ra };
            let b = bv_resize(&r_raw, rty, ty);
            self.guards.push(format!("(bvult {b} (_ bv{w} {w}))"));
            let smt = match (op, ty.is_signed()) {
                ("<<", _) => format!("(bvshl {a} {b})"),
                (">>", false) => format!("(bvlshr {a} {b})"),
                (">>", true) => format!("(bvashr {a} {b})"),
                _ => return None,
            };
            lhs = BvExpr::Int { smt, ty: Some(ty), lit: None };
        }
        Some(lhs)
    }

    fn parse_add(&mut self) -> Option<BvExpr> {
        let mut lhs = self.parse_mul()?;
        while let Some(op @ ("+" | "-")) = self.peek().map(|t| t.text.as_str()) {
            self.pos += 1;
            let rhs = self.parse_mul()?;
            let (a, b, ty) = self.unify_ints(&lhs, &rhs)?;
            let bv_op = if op == "+" { "bvadd" } else { "bvsub" };
            let ext = if ty.is_signed() { "sign_extend" } else { "zero_extend" };
            let res = format!("({bv_op} {a} {b})");
            let wide = format!("({bv_op} ((_ {ext} 1) {a}) ((_ {ext} 1) {b}))");
            self.guards.push(format!("(= {wide} ((_ {ext} 1) {res}))"));
            lhs = BvExpr::Int { smt: res, ty: Some(ty), lit: None };
        }
        Some(lhs)
    }

    fn parse_mul(&mut self) -> Option<BvExpr> {
        let mut lhs = self.parse_unary()?;
        while let Some(op @ ("*" | "/" | "%")) = self.peek().map(|t| t.text.as_str()) {
            self.pos += 1;
            let rhs = self.parse_unary()?;
            let (a, b, ty) = self.unify_ints(&lhs, &rhs)?;
            let w = ty.bits();
            let smt = match op {
                "*" => {
                    let ext = if ty.is_signed() { "sign_extend" } else { "zero_extend" };
                    let res = format!("(bvmul {a} {b})");
                    let wide = format!("(bvmul ((_ {ext} {w}) {a}) ((_ {ext} {w}) {b}))");
                    self.guards.push(format!("(= {wide} ((_ {ext} {w}) {res}))"));
                    res
                }
                "/" | "%" => {
                    self.guards.push(format!("(distinct {b} (_ bv0 {w}))"));
                    if ty.is_signed() {
                        let min_bv = format!("(_ bv{} {w})", 1u128 << (w - 1));
                        let neg_one = bv_lit(w, -1)?;
                        self.guards.push(format!("(not (and (= {a} {min_bv}) (= {b} {neg_one})))"));
                    }
                    let bv_op = match (op, ty.is_signed()) {
                        ("/", false) => "bvudiv",
                        ("/", true) => "bvsdiv",
                        ("%", false) => "bvurem",
                        ("%", true) => "bvsrem",
                        _ => return None,
                    };
                    format!("({bv_op} {a} {b})")
                }
                _ => return None,
            };
            lhs = BvExpr::Int { smt, ty: Some(ty), lit: None };
        }
        Some(lhs)
    }

    fn parse_unary(&mut self) -> Option<BvExpr> {
        if self.eat("!") {
            return match self.parse_unary()? {
                BvExpr::Bool(s) => Some(BvExpr::Bool(format!("(not {s})"))),
                BvExpr::Int { smt, ty: Some(ty), .. } => Some(BvExpr::Int { smt: format!("(bvnot {smt})"), ty: Some(ty), lit: None }),
                BvExpr::Int { lit: Some(v), .. } => Some(BvExpr::Int { smt: bv_lit(64, v)?, ty: None, lit: Some(!v) }),
                _ => None,
            };
        }
        if self.eat("-") {
            return match self.parse_unary()? {
                BvExpr::Int { lit: Some(v), ty, .. } => {
                    let nv = v.checked_neg()?;
                    if let Some(t) = ty {
                        Some(BvExpr::Int { smt: bv_lit(t.bits(), nv)?, ty: Some(t), lit: None })
                    } else {
                        Some(BvExpr::Int { smt: String::new(), ty: None, lit: Some(nv) })
                    }
                }
                BvExpr::Int { smt, ty: Some(ty), .. } if ty.is_signed() => {
                    let w = ty.bits();
                    self.guards.push(format!("(distinct {smt} (_ bv{} {w}))", 1u128 << (w - 1)));
                    Some(BvExpr::Int { smt: format!("(bvneg {smt})"), ty: Some(ty), lit: None })
                }
                _ => None,
            };
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Option<BvExpr> {
        let mut expr = self.parse_primary()?;
        while self.eat("as") {
            let tok = self.peek()?;
            let target = ScalarType::parse(&tok.text)?;
            self.pos += 1;
            if target.is_bool() {
                return None;
            }
            expr = match expr {
                BvExpr::Int { lit: Some(v), ty: None, .. } => {
                    BvExpr::Int { smt: bv_lit(target.bits(), v)?, ty: Some(target), lit: None }
                }
                BvExpr::Int { smt, ty: Some(from), .. } => {
                    BvExpr::Int { smt: bv_resize(&smt, from, target), ty: Some(target), lit: None }
                }
                BvExpr::Bool(b) => {
                    let one = bv_lit(target.bits(), 1)?;
                    let zero = bv_lit(target.bits(), 0)?;
                    BvExpr::Int { smt: format!("(ite {b} {one} {zero})"), ty: Some(target), lit: None }
                }
                _ => return None,
            };
        }
        Some(expr)
    }

    fn parse_primary(&mut self) -> Option<BvExpr> {
        if self.eat("(") {
            let inner = self.parse_or()?;
            if !self.eat(")") {
                return None;
            }
            return Some(inner);
        }
        let tok = self.peek()?;
        match tok.kind {
            Kind::Ident => {
                self.pos += 1;
                match tok.text.as_str() {
                    "true" => Some(BvExpr::Bool("true".to_owned())),
                    "false" => Some(BvExpr::Bool("false".to_owned())),
                    name => match *self.env.get(name)? {
                        VarType::Scalar(vt) => {
                            self.used.insert(name.to_owned());
                            if vt.is_bool() {
                                Some(BvExpr::Bool(name.to_owned()))
                            } else {
                                Some(BvExpr::Int { smt: name.to_owned(), ty: Some(vt), lit: None })
                            }
                        }
                        VarType::Array { elem, len } => {
                            if !self.eat("[") {
                                return None;
                            }
                            let idx = self.parse_or()?;
                            if !self.eat("]") {
                                return None;
                            }
                            let idx_bv = match idx {
                                BvExpr::Int { lit: Some(v), ty: None, .. } => bv_lit(64, v)?,
                                BvExpr::Int { smt, ty: Some(t), .. } => bv_resize(&smt, t, ScalarType::Unsigned(64)),
                                _ => return None,
                            };
                            if let Some(n) = len {
                                self.guards.push(format!("(bvult {idx_bv} (_ bv{n} 64))"));
                            }
                            self.used.insert(name.to_owned());
                            self.used_array = true;
                            let sel = format!("(select {name} {idx_bv})");
                            if elem.is_bool() {
                                Some(BvExpr::Bool(sel))
                            } else {
                                Some(BvExpr::Int { smt: sel, ty: Some(elem), lit: None })
                            }
                        }
                    },
                }
            }
            Kind::Literal => {
                self.pos += 1;
                let (val, ty) = parse_int_literal(&tok.text)?;
                if let Some(t) = ty {
                    Some(BvExpr::Int { smt: bv_lit(t.bits(), val)?, ty: Some(t), lit: None })
                } else {
                    Some(BvExpr::Int { smt: String::new(), ty: None, lit: Some(val) })
                }
            }
            _ => None,
        }
    }
}

/// Checks via Z3 whether `new_expr => old_expr` holds over all values of the model's shared/param
/// (or spec) state, using `QF_LIA`/`QF_NIA` for scalar integer claims and `QF_BV`/`QF_ABV` when
/// bitwise operations, division, casts, or array indexing appear. Strictly sound: returns `true`
/// ONLY when Z3 proves `!(new => old)` is `unsat`.
fn implies_via_z3(
    base_prog: &Program,
    curr_prog: &Program,
    spec: Option<(&Spec, &Spec)>,
    new_expr: &Tokens,
    old_expr: &Tokens,
) -> bool {
    let base_env = collect_env(base_prog, spec.map(|(b, _)| b));
    let curr_env = collect_env(curr_prog, spec.map(|(_, c)| c));
    let mut env = BTreeMap::new();
    for (k, &vt) in &curr_env {
        if let Some(&bvt) = base_env.get(k) {
            if bvt != vt {
                return false;
            }
        }
        env.insert(k.clone(), vt);
    }
    for (k, &bvt) in &base_env {
        env.entry(k.clone()).or_insert(bvt);
    }

    let script = if needs_bv(new_expr, &env) || needs_bv(old_expr, &env) {
        let mut new_p = BvExprParser { tokens: new_expr, pos: 0, env: &env, used: BTreeSet::new(), used_array: false, guards: Vec::new() };
        let Some(new_smt) = new_p.parse_bool_expr() else { return false };
        let mut old_p = BvExprParser { tokens: old_expr, pos: 0, env: &env, used: BTreeSet::new(), used_array: false, guards: Vec::new() };
        let Some(old_smt) = old_p.parse_bool_expr() else { return false };
        let logic = if new_p.used_array || old_p.used_array { "QF_ABV" } else { "QF_BV" };
        let mut s = format!("(set-logic {logic})\n");
        let used: BTreeSet<&String> = new_p.used.iter().chain(&old_p.used).collect();
        for name in used {
            match env[name] {
                VarType::Scalar(vt) => s.push_str(&format!("(declare-const {name} {})\n", vt.smt_bv_sort())),
                VarType::Array { elem, .. } => s.push_str(&format!("(declare-const {name} (Array (_ BitVec 64) {}))\n", elem.smt_bv_sort())),
            }
        }
        s.push_str(&format!("(assert {new_smt})\n"));
        for g in &new_p.guards {
            s.push_str(&format!("(assert {g})\n"));
        }
        let old_full = if old_p.guards.is_empty() { old_smt } else { format!("(and {old_smt} {})", old_p.guards.join(" ")) };
        s.push_str(&format!("(assert (not {old_full}))\n(check-sat)\n"));
        s
    } else {
        let mut new_parser = ExprParser {
            tokens: new_expr,
            pos: 0,
            env: &env,
            used: BTreeSet::new(),
            guards: Vec::new(),
            nonlinear: false,
        };
        let Some(new_smt) = new_parser.parse_bool_expr() else {
            return false;
        };
        let mut old_parser = ExprParser {
            tokens: old_expr,
            pos: 0,
            env: &env,
            used: BTreeSet::new(),
            guards: Vec::new(),
            nonlinear: false,
        };
        let Some(old_smt) = old_parser.parse_bool_expr() else {
            return false;
        };
        let logic = if new_parser.nonlinear || old_parser.nonlinear { "QF_NIA" } else { "QF_LIA" };
        let mut s = format!("(set-logic {logic})\n");
        let used: BTreeSet<&String> = new_parser.used.iter().chain(&old_parser.used).collect();
        for name in used {
            let VarType::Scalar(vt) = env[name] else { return false };
            match vt {
                ScalarType::Bool => s.push_str(&format!("(declare-const {name} Bool)\n")),
                _ => {
                    s.push_str(&format!("(declare-const {name} Int)\n"));
                    if let Some((min, max)) = vt.bounds() {
                        s.push_str(&format!("(assert (and (>= {name} {}) (<= {name} {})))\n", smt_int(min), smt_int(max)));
                    }
                }
            }
        }
        s.push_str(&format!("(assert {})\n", new_smt.smt));
        for g in &new_parser.guards {
            s.push_str(&format!("(assert {g})\n"));
        }
        let old_full = if old_parser.guards.is_empty() {
            old_smt.smt
        } else {
            format!("(and {} {})", old_smt.smt, old_parser.guards.join(" "))
        };
        s.push_str(&format!("(assert (not {old_full}))\n(check-sat)\n"));
        s
    };

    if crate::formal::z3::prepare().is_err() {
        return false;
    }

    let Ok(mut child) = crate::formal::z3::command()
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
    else {
        return false;
    };
    if let Some(mut stdin) = child.stdin.take() {
        if stdin.write_all(script.as_bytes()).is_err() {
            let _ = child.kill();
            return false;
        }
    }
    let Ok(output) = child.wait_with_output() else {
        return false;
    };
    if !output.status.success() {
        return false;
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    stdout.lines().map(str::trim).find(|l| !l.is_empty()) == Some("unsat")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_str(src: &str) -> Program {
        crate::parser::parse(crate::lexer::lex(src).unwrap()).unwrap()
    }

    const BASE: &str = r#"
variant bug;
shared x: u8 = 0;
lemma x_small: x <= 10;
invariant x_ok: x <= 10;
proc p {
    if bug { store x = 20; } else { store x = 1; }
}
expect [] => pass;
expect [bug] => violates x_ok;
"#;

    #[test]
    fn unchanged_or_strictly_added_specs_pass() {
        let base = parse_str(BASE);
        // Reformatting + adding a new invariant and a new expect passes.
        let stronger = parse_str(r#"
variant bug;
shared x: u8 = 0;
lemma x_small:   x <= 10;
invariant x_ok:  x  <=  10;
invariant x_nonneg: x >= 0;
proc p {
    if bug { store x = 20; } else { store x = 1; }
}
expect [] => pass;
expect [bug] => violates x_ok;
"#);
        let violations = compare_programs("m.dg", "HEAD", &base, &stronger);
        assert!(violations.is_empty(), "expected no violations, got: {violations:?}");
    }

    #[test]
    fn removed_invariant_fails() {
        let base = parse_str(BASE);
        let curr = parse_str(r#"
variant bug;
shared x: u8 = 0;
lemma x_small: x <= 10;
proc p {
    if bug { store x = 20; } else { store x = 1; }
}
expect [] => pass;
"#);
        let violations = compare_programs("m.dg", "HEAD", &base, &curr);
        assert!(violations.iter().any(|v| v.kind == "removed_invariant" && v.id == "x_ok"), "{violations:?}");
    }

    #[test]
    fn modified_invariant_fails() {
        let base = parse_str(BASE);
        let curr = parse_str(r#"
variant bug;
shared x: u8 = 0;
lemma x_small: x <= 10;
invariant x_ok: x <= 20;
proc p {
    if bug { store x = 20; } else { store x = 1; }
}
expect [] => pass;
expect [bug] => violates x_ok;
"#);
        let violations = compare_programs("m.dg", "HEAD", &base, &curr);
        assert!(violations.iter().any(|v| v.kind == "modified_invariant" && v.id == "x_ok"), "{violations:?}");
    }

    #[test]
    fn added_accept_fails_but_removed_accept_passes() {
        let base = parse_str(BASE);
        let with_accept = parse_str(&format!("{BASE}\naccept overflow: \"ignored\";\n"));
        let violations = compare_programs("m.dg", "HEAD", &base, &with_accept);
        assert!(violations.iter().any(|v| v.kind == "added_accept" && v.id == "overflow"), "{violations:?}");

        // Removing an existing accept is strengthening -> passes.
        let violations_removed = compare_programs("m.dg", "HEAD", &with_accept, &base);
        assert!(violations_removed.is_empty(), "{violations_removed:?}");
    }

    #[test]
    fn removed_or_weakened_expect_fails() {
        let base = parse_str(BASE);
        let removed_expect = parse_str(r#"
variant bug;
shared x: u8 = 0;
lemma x_small: x <= 10;
invariant x_ok: x <= 10;
proc p {
    if bug { store x = 20; } else { store x = 1; }
}
expect [] => pass;
"#);
        let violations = compare_programs("m.dg", "HEAD", &base, &removed_expect);
        assert!(violations.iter().any(|v| v.kind == "removed_expect" && v.id == "[bug]"), "{violations:?}");

        let weakened_expect = parse_str(r#"
variant bug;
shared x: u8 = 0;
lemma x_small: x <= 10;
invariant x_ok: x <= 10;
proc p {
    if bug { store x = 20; } else { store x = 1; }
}
expect [] => pass;
expect [bug] => pass;
"#);
        let violations2 = compare_programs("m.dg", "HEAD", &base, &weakened_expect);
        assert!(violations2.iter().any(|v| v.kind == "modified_expect" && v.id == "[bug]"), "{violations2:?}");
    }

    #[test]
    fn git_integration_passes_and_fails_against_head() {
        static SEQ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("danger-protect-specs-{}-{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let run_git = |args: &[&str]| {
            let out = Command::new("git").current_dir(&dir).args(args).output().unwrap();
            assert!(out.status.success(), "git {args:?} failed: {}", String::from_utf8_lossy(&out.stderr));
        };
        run_git(&["init", "-q"]);
        run_git(&["config", "user.email", "test@example.com"]);
        run_git(&["config", "user.name", "Test"]);

        let file = dir.join("model.dg");
        std::fs::write(&file, BASE).unwrap();
        run_git(&["add", "model.dg"]);
        run_git(&["commit", "-q", "-m", "initial"]);

        // 1. Untouched file passes.
        let rep = check_file(&file, "HEAD").unwrap();
        assert!(rep.is_ok(), "{rep:?}");

        // 2. Adding a new invariant passes.
        std::fs::write(&file, format!("{BASE}\ninvariant extra: x < 200;\n")).unwrap();
        let rep = check_file(&file, "HEAD").unwrap();
        assert!(rep.is_ok(), "{rep:?}");

        // 3. Weakening invariant fails.
        std::fs::write(&file, BASE.replace("x <= 10;", "x <= 100;")).unwrap();
        let rep = check_file(&file, "HEAD").unwrap();
        assert!(!rep.is_ok(), "expected drift");
        assert!(rep.violations.iter().any(|v| v.kind == "modified_invariant" && v.id == "x_ok"), "{rep:?}");

        // 4. Unknown git ref returns Err.
        assert!(check_file(&file, "nonexistent-ref-xyz").is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn semantic_strengthening_passes_protect_specs() {
        let base = parse_str(r#"
shared x: u8 = 0;
invariant x_ok: x <= 10;
proc p { store x = 1; }
"#);
        let stronger = parse_str(r#"
shared x: u8 = 0;
invariant x_ok: x <= 5;
proc p { store x = 1; }
"#);
        let (violations, strengthened) = compare_programs_detailed("m.dg", "HEAD", &base, &stronger);
        assert!(violations.is_empty(), "expected strengthening to pass, got: {violations:?}");
        assert_eq!(strengthened, vec!["x_ok".to_owned()]);
    }

    #[test]
    fn semantic_weakening_fails_protect_specs() {
        let base = parse_str(r#"
shared x: u8 = 0;
invariant x_ok: x <= 5;
proc p { store x = 1; }
"#);
        let weaker = parse_str(r#"
shared x: u8 = 0;
invariant x_ok: x <= 10;
proc p { store x = 1; }
"#);
        let (violations, strengthened) = compare_programs_detailed("m.dg", "HEAD", &base, &weaker);
        assert!(strengthened.is_empty(), "weakening must not be accepted as strengthened");
        assert!(violations.iter().any(|v| v.kind == "modified_invariant" && v.id == "x_ok"), "{violations:?}");
    }

    #[test]
    fn unrelated_invariant_rewrite_fails_protect_specs() {
        let base = parse_str(r#"
shared x: u8 = 0;
shared y: u8 = 0;
invariant bound: x <= 5;
proc p { store x = 1; store y = 1; }
"#);
        let unrelated = parse_str(r#"
shared x: u8 = 0;
shared y: u8 = 0;
invariant bound: y <= 5;
proc p { store x = 1; store y = 1; }
"#);
        let (violations, strengthened) = compare_programs_detailed("m.dg", "HEAD", &base, &unrelated);
        assert!(strengthened.is_empty(), "unrelated rewrite must not be accepted as strengthened");
        assert!(violations.iter().any(|v| v.kind == "modified_invariant" && v.id == "bound"), "{violations:?}");
    }

    #[test]
    fn spec_scoped_semantic_strengthening_and_weakening() {
        let base = parse_str(r#"
spec Counter {
    var x: u8 = 0;
    action inc() when x < 5 { x += 1; }
    invariant bound: x <= 10;
}
"#);
        let stronger = parse_str(r#"
spec Counter {
    var x: u8 = 0;
    action inc() when x < 5 { x += 1; }
    invariant bound: x <= 5;
}
"#);
        let weaker = parse_str(r#"
spec Counter {
    var x: u8 = 0;
    action inc() when x < 5 { x += 1; }
    invariant bound: x <= 20;
}
"#);
        let (v_strong, s_strong) = compare_programs_detailed("m.dg", "HEAD", &base, &stronger);
        assert!(v_strong.is_empty(), "{v_strong:?}");
        assert_eq!(s_strong, vec!["Counter.bound".to_owned()]);

        let (v_weak, s_weak) = compare_programs_detailed("m.dg", "HEAD", &base, &weaker);
        assert!(s_weak.is_empty());
        assert!(v_weak.iter().any(|v| v.kind == "modified_invariant" && v.id == "Counter.bound"), "{v_weak:?}");
    }

    #[test]
    fn bitwise_and_array_semantic_strengthening_and_weakening() {
        let base_bv = parse_str("shared flags: u8 = 0; shared x: u8 = 0; invariant m: (flags & 1) == 0 && x < 4; proc p {}");
        let stronger_bv = parse_str("shared flags: u8 = 0; shared x: u8 = 0; invariant m: (flags & 3) == 0 && (x >> 2) == 0; proc p {}");
        let (v, s) = compare_programs_detailed("m.dg", "HEAD", &base_bv, &stronger_bv);
        assert!(v.is_empty(), "{v:?}");
        assert_eq!(s, vec!["m".to_owned()]);

        let base_bv2 = parse_str("shared x: u8 = 0; invariant m: (x & 0xf) < 8; proc p {}");
        let stronger_bv2 = parse_str("shared x: u8 = 0; invariant m: (x & 0xf) < 4; proc p {}");
        assert!(compare_programs_detailed("m.dg", "HEAD", &base_bv2, &stronger_bv2).0.is_empty());

        let weaker_bv = parse_str("shared flags: u8 = 0; shared x: u8 = 0; invariant m: (flags & 1) == 0; proc p {}");
        let strict_bv = parse_str("shared flags: u8 = 0; shared x: u8 = 0; invariant m: (flags & 3) == 0; proc p {}");
        assert!(!compare_programs_detailed("m.dg", "HEAD", &strict_bv, &weaker_bv).0.is_empty());

        let base_arr = parse_str("shared a: [u8; 4] = [0; 4]; shared i: u8 = 0; invariant bound: a[0] <= 10; invariant dyn: a[i as usize] < 8; invariant mask: (a[0] & 1) == 0; proc p {}");
        let strong_arr = parse_str("shared a: [u8; 4] = [0; 4]; shared i: u8 = 0; invariant bound: a[0] <= 5 && a[1] <= 5; invariant dyn: a[i as usize] < 4; invariant mask: (a[0] & 3) == 0; proc p {}");
        let (va, sa) = compare_programs_detailed("m.dg", "HEAD", &base_arr, &strong_arr);
        assert!(va.is_empty(), "{va:?}");
        assert_eq!(sa.len(), 3, "{sa:?}");

        let weak_arr = parse_str("shared a: [u8; 4] = [0; 4]; invariant bound: a[1] <= 5; proc p {}");
        let orig_arr = parse_str("shared a: [u8; 4] = [0; 4]; invariant bound: a[0] <= 5; proc p {}");
        assert!(!compare_programs_detailed("m.dg", "HEAD", &orig_arr, &weak_arr).0.is_empty());
        let loose_arr = parse_str("shared a: [u8; 4] = [0; 4]; invariant bound: a[0] <= 10; proc p {}");
        assert!(!compare_programs_detailed("m.dg", "HEAD", &orig_arr, &loose_arr).0.is_empty());
    }
}
