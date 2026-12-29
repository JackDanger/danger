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
}

fn norm_temporal(t: &Temporal) -> NormTemporal<'_> {
    match t {
        Temporal::LeadsTo { p, q } => NormTemporal::LeadsTo(norm_tokens(p), norm_tokens(q)),
        Temporal::AlwaysEventually { p } => NormTemporal::AlwaysEventually(norm_tokens(p)),
        Temporal::Eventually { p } => NormTemporal::Eventually(norm_tokens(p)),
        Temporal::EventuallyAlways { p } => NormTemporal::EventuallyAlways(norm_tokens(p)),
        Temporal::Within { formula, steps } => NormTemporal::Within(Box::new(norm_temporal(formula)), norm_tokens(steps)),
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
enum VarType {
    Bool,
    Unsigned(u32),
    Signed(u32),
}

impl VarType {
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
        if let Some(vt) = VarType::parse(&crate::lexer::render(&p.ty)) {
            env.insert(p.name.clone(), vt);
        }
    }
    if let Some(s) = spec {
        for v in &s.vars {
            if let Some(vt) = VarType::parse(&crate::lexer::render(&v.ty)) {
                env.insert(v.name.clone(), vt);
            }
        }
    } else {
        for s in &program.shared {
            if let SharedKind::Atomic { prim } = &s.kind {
                if let Some(vt) = VarType::parse(prim) {
                    env.insert(s.name.clone(), vt);
                }
            }
        }
        for a in &program.auxes {
            if let Some(vt) = VarType::parse(&crate::lexer::render(&a.ty)) {
                env.insert(a.name.clone(), vt);
            }
        }
    }
    env
}

struct SmtExpr {
    smt: String,
    ty: Option<VarType>, // None = untyped integer literal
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
            lhs = SmtExpr { smt: format!("(or {} {})", lhs.smt, rhs.smt), ty: Some(VarType::Bool), is_bool: true };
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
            lhs = SmtExpr { smt: format!("(and {} {})", lhs.smt, rhs.smt), ty: Some(VarType::Bool), is_bool: true };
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
        Some(SmtExpr { smt, ty: Some(VarType::Bool), is_bool: true })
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
            if let Some((min, max)) = ty.and_then(VarType::bounds) {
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
            if let Some((min, max)) = ty.and_then(VarType::bounds) {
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
            return Some(SmtExpr { smt: format!("(not {})", inner.smt), ty: Some(VarType::Bool), is_bool: true });
        }
        if self.eat("-") {
            let inner = self.parse_unary()?;
            if inner.is_bool {
                return None;
            }
            let smt = format!("(- {})", inner.smt);
            if let Some((min, max)) = inner.ty.and_then(VarType::bounds) {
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
                    "true" => Some(SmtExpr { smt: "true".to_owned(), ty: Some(VarType::Bool), is_bool: true }),
                    "false" => Some(SmtExpr { smt: "false".to_owned(), ty: Some(VarType::Bool), is_bool: true }),
                    name => {
                        let &vt = self.env.get(name)?;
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

fn combine_int_types(a: Option<VarType>, b: Option<VarType>) -> Option<Option<VarType>> {
    match (a, b) {
        (Some(ta), Some(tb)) if ta == tb => Some(Some(ta)),
        (Some(_), Some(_)) => None,
        (Some(t), None) | (None, Some(t)) => Some(Some(t)),
        (None, None) => Some(None),
    }
}

fn parse_int_literal(raw: &str) -> Option<(i128, Option<VarType>)> {
    let clean = raw.replace('_', "");
    let suffixes = [
        ("u8", VarType::Unsigned(8)),
        ("u16", VarType::Unsigned(16)),
        ("u32", VarType::Unsigned(32)),
        ("u64", VarType::Unsigned(64)),
        ("usize", VarType::Unsigned(64)),
        ("i8", VarType::Signed(8)),
        ("i16", VarType::Signed(16)),
        ("i32", VarType::Signed(32)),
        ("i64", VarType::Signed(64)),
        ("isize", VarType::Signed(64)),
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

/// Checks via Z3 whether `new_expr => old_expr` holds over all values of the model's shared/param
/// (or spec) scalar state. Returns `true` ONLY when Z3 proves `!(new => old)` is `unsat`.
/// Strictly sound: any untranslatable expression, type mismatch, or solver unavailability returns `false`.
fn implies_via_z3(
    base_prog: &Program,
    curr_prog: &Program,
    spec: Option<(&Spec, &Spec)>,
    new_expr: &Tokens,
    old_expr: &Tokens,
) -> bool {
    let base_env = collect_env(base_prog, spec.map(|(b, _)| b));
    let curr_env = collect_env(curr_prog, spec.map(|(_, c)| c));
    // Require any variable present in both baseline and current to have the same type.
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

    if crate::formal::z3::prepare().is_err() {
        return false;
    }

    let logic = if new_parser.nonlinear || old_parser.nonlinear { "QF_NIA" } else { "QF_LIA" };
    let mut script = format!("(set-logic {logic})\n");
    let used: BTreeSet<&String> = new_parser.used.iter().chain(&old_parser.used).collect();
    for name in used {
        let vt = env[name];
        match vt {
            VarType::Bool => script.push_str(&format!("(declare-const {name} Bool)\n")),
            _ => {
                script.push_str(&format!("(declare-const {name} Int)\n"));
                if let Some((min, max)) = vt.bounds() {
                    script.push_str(&format!("(assert (and (>= {name} {}) (<= {name} {})))\n", smt_int(min), smt_int(max)));
                }
            }
        }
    }
    script.push_str(&format!("(assert {})\n", new_smt.smt));
    for g in &new_parser.guards {
        script.push_str(&format!("(assert {g})\n"));
    }
    let old_full = if old_parser.guards.is_empty() {
        old_smt.smt
    } else {
        format!("(and {} {})", old_smt.smt, old_parser.guards.join(" "))
    };
    script.push_str(&format!("(assert (not {old_full}))\n(check-sat)\n"));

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
}
