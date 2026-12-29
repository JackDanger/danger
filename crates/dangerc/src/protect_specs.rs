//! `--protect-specs <git-ref>`: fail CI if declared specs (`invariant`, `transition`,
//! `property`, `refines`, `lemma`, `expect`, or newly added `accept` gaps) were weakened,
//! modified, or deleted relative to `<git-ref>`.
//!
//! Inspired by `mysticriverx/maracas` and `apenugon/maraca` (Apache-2.0).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::ast::{Expectation, Invariant, Program, Property, Refines, Spec, Temporal, Tokens, Verdict};
use crate::cli::quoted;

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
        return Ok(Report { git_ref: git_ref.to_owned(), violations: Vec::new() });
    };
    let display = file.display().to_string();
    let base_prog = parse_specs(&base_text, file)
        .map_err(|e| format!("--protect-specs: cannot parse `{git_ref}:{display}`: {e}"))?;
    let curr_prog = parse_specs(&current_text, file)
        .map_err(|e| format!("--protect-specs: cannot parse `{display}`: {e}"))?;
    let violations = compare_programs(&display, git_ref, &base_prog, &curr_prog);
    Ok(Report { git_ref: git_ref.to_owned(), violations })
}

/// Compares multiple `.dg` files against `git_ref` and aggregates violations.
pub fn check_files(files: &[PathBuf], git_ref: &str) -> Result<Report, String> {
    let mut violations = Vec::new();
    for file in files {
        let rep = check_file(file, git_ref)?;
        violations.extend(rep.violations);
    }
    Ok(Report { git_ref: git_ref.to_owned(), violations })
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
/// Adding new claims, lemmas, or expectations — or removing `accept` gaps — is allowed.
pub fn compare_programs(file: &str, git_ref: &str, base: &Program, curr: &Program) -> Vec<Violation> {
    let mut out = Vec::new();
    compare_invariants(file, git_ref, ("invariant", "removed_invariant", "modified_invariant"), &base.invariants, &curr.invariants, &mut out);
    compare_invariants(file, git_ref, ("transition", "removed_transition", "modified_transition"), &base.transitions, &curr.transitions, &mut out);
    compare_invariants(file, git_ref, ("lemma", "removed_lemma", "modified_lemma"), &base.lemmas, &curr.lemmas, &mut out);
    compare_properties(file, git_ref, "", &base.properties, &curr.properties, &mut out);
    compare_refinements(file, git_ref, &base.refinements, &curr.refinements, &mut out);
    compare_specs(file, git_ref, &base.specs, &curr.specs, &mut out);
    compare_acceptances(file, git_ref, &base.acceptances, &curr.acceptances, &mut out);
    compare_expectations(file, git_ref, &base.expectations, &curr.expectations, &mut out);
    out
}

fn norm_tokens(tokens: &Tokens) -> Vec<&str> {
    tokens.iter().map(|t| t.text.as_str()).collect()
}

fn first_line(tokens: &Tokens) -> Option<u32> {
    tokens.first().map(|t| t.line).filter(|&l| l > 0)
}

fn compare_invariants(
    file: &str,
    git_ref: &str,
    (noun, removed_kind, modified_kind): (&str, &'static str, &'static str),
    base: &[Invariant],
    curr: &[Invariant],
    out: &mut Vec<Violation>,
) {
    let curr_by_name: BTreeMap<&str, &Invariant> = curr.iter().map(|c| (c.name.as_str(), c)).collect();
    for b in base {
        match curr_by_name.get(b.name.as_str()) {
            None => out.push(Violation {
                kind: removed_kind,
                id: b.name.clone(),
                file: file.to_owned(),
                line: None,
                reason: format!("{noun} `{}` was removed relative to `{git_ref}`", b.name),
                next: format!("restore {noun} `{}` or update the protected baseline", b.name),
            }),
            Some(c) => {
                if norm_tokens(&b.expr) != norm_tokens(&c.expr) || b.when != c.when {
                    out.push(Violation {
                        kind: modified_kind,
                        id: b.name.clone(),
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
                let changed = b.fields.iter().any(|(k, v)| {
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

fn compare_specs(file: &str, git_ref: &str, base: &[Spec], curr: &[Spec], out: &mut Vec<Violation>) {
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
                compare_invariants(file, git_ref, ("spec invariant", "removed_invariant", "modified_invariant"), &b.invariants, &c.invariants, out);
                compare_invariants(file, git_ref, ("spec lemma", "removed_lemma", "modified_lemma"), &b.lemmas, &c.lemmas, out);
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
}
