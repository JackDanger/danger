//! Sound `--release` overflow, bounds and guarded unwrap elision from proved contracts.
//!
//! Backed by the zero-axiom AnTT soundness proof in `proofs/src/ContractElision.antt`
//! (`elided_matches_checked`, `all_calls_match`, `unproved_overflow_diverges`):
//!
//! A contracted function `f` is eligible for `--release` checked-arithmetic elision **only if**:
//! 1. SMT proved `f`'s contract (`requires(x) => !overflow(body, x) && !oob(body, x)`) with
//!    non-vacuous preconditions; AND
//! 2. Either:
//!    - `f` has no `#[requires]` preconditions (overflow-free for all possible inputs), OR
//!    - `f` is module-private (not `pub`) AND every caller of `f` in the program is also in
//!      `report.proved` (so SMT verified `f`'s `#[requires]` at every call site).
//!
//! For primitive array and slice reads the rustc path additionally checks the complete signature
//! and body against the closed set of proved rules in `bounds`. No caller precondition
//! can authorize an unchecked read.
//!
//! Guarded enum projections are rewritten to safe unwrap_or only for immutable
//! scalar parameters, as proved by guarded_unwrap and inverted_guarded_unwrap.

mod bounds;
mod unwrap;

use std::collections::{BTreeMap, BTreeSet};

use super::contracts::{ContractProofMethod, ContractReport, ContractVerdict};
use crate::ast::{Program, RustItem};
use crate::lexer::lex;

/// Restrict to a closed set of plain `fn` (and scalar `const`) items. This rules
/// out aliases shadowing primitives (including `usize` with an overloaded remainder),
/// imported bindings, lint attributes, proc macros, raw strings (`r#"`), `cfg`, and
/// external modules. The tokens must be precisely those the prover saw.
fn plain_module(source: &str, program: &Program) -> bool {
    if !source.is_ascii()
        || source.contains('#')
        || program.rust_items.iter().any(|item| {
            !matches!(item.keyword.as_str(), "fn" | "const") || !item.attrs.is_empty()
        })
    {
        return false;
    }
    let Ok(tokens) = lex(source) else {
        return false;
    };
    tokens.iter().map(|t| &t.text).eq(program
        .rust_items
        .iter()
        .flat_map(|item| &item.body)
        .map(|t| &t.text))
}

fn scalar(ty: &str) -> bool {
    matches!(
        ty,
        "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize" | "bool"
    )
}

fn projection(source: &str, name: &str, program: &Program, allow_unwrap: bool) -> Option<String> {
    if source.contains(['#', '"', '\'']) {
        return None;
    }
    let mut named = program
        .rust_items
        .iter()
        .filter(|item| item.name.as_deref() == Some(name));
    let item = named.next()?;
    if named.next().is_some()
        || !item.contract.requires.is_empty()
        || item.contract.ensures.is_empty()
    {
        return None;
    }
    let tokens = lex(source).ok()?;
    if !tokens
        .iter()
        .map(|t| &t.text)
        .eq(item.body.iter().map(|t| &t.text))
    {
        return None;
    }
    let words: Vec<_> = tokens.iter().map(|t| t.text.as_str()).collect();
    bounds::expression(&words).or_else(|| {
        if allow_unwrap { unwrap::expression(&words) } else { None }
    })
}

/// Result of running release check elision on contract-stripped Rust source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElisionResult {
    pub source: String,
    pub elided_fns: Vec<String>,
    pub elided_ops: usize,
}

/// Computes the exact set of contracted function names that may soundly elide runtime
/// arithmetic overflow checks in `--release` builds.
pub fn eligible_for_elision(program: &Program, report: &ContractReport) -> BTreeSet<String> {
    let smt_proved: BTreeSet<&str> = report
        .results
        .iter()
        .filter_map(|r| match &r.verdict {
            ContractVerdict::Proved {
                vacuous_requires: false,
                method: ContractProofMethod::Smt,
                ..
            } => Some(r.name.as_str()),
            _ => None,
        })
        .collect();
    if smt_proved.is_empty() {
        return BTreeSet::new();
    }

    // Collect every contracted function name referenced by an unproved `fn`, `proc`, or `spec`.
    let mut called_by_unproved: BTreeSet<&str> = BTreeSet::new();
    for item in &program.rust_items {
        if item.keyword != "fn" {
            continue;
        }
        let caller_name = item.name.as_deref().unwrap_or("");
        if report.proved.contains(caller_name) {
            continue;
        }
        for tok in &item.body {
            if tok.text != caller_name && smt_proved.contains(tok.text.as_str()) {
                called_by_unproved.insert(
                    smt_proved
                        .get(tok.text.as_str())
                        .copied()
                        .unwrap_or(""),
                );
            }
        }
    }
    // Any call from a `.dg` process or spec has not been discharged by `contracts::verify` alone,
    // so conservatively treat any `smt_proved` function mentioned in a `proc` or `spec` as having
    // an unverified call site (functions with empty `requires` are still unconditionally eligible).
    if !program.procs.is_empty() || !program.specs.is_empty() {
        for &callee in &smt_proved {
            called_by_unproved.insert(callee);
        }
    }

    let mut eligible = BTreeSet::new();
    for item in program.contracted_fns() {
        let Some(name) = item.name.as_deref() else {
            continue;
        };
        if !smt_proved.contains(name) {
            continue;
        }
        if item.contract.requires.is_empty() {
            // Unconditionally overflow-free for all inputs: safe for every caller.
            eligible.insert(name.to_owned());
        } else if !is_public_fn(item) && !called_by_unproved.contains(name) {
            // Private function whose every caller is also proved: every call site satisfies `requires`.
            eligible.insert(name.to_owned());
        }
    }
    eligible
}

fn is_public_fn(item: &RustItem) -> bool {
    item.body.first().is_some_and(|t| t.is("pub"))
}

/// Which closed-set safe projection rule matches a contracted function, if any.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ProjectionKind {
    Bounds,
    Unwrap,
}

/// Checks whether a precondition-free contracted function matches Danger's closed-set
/// bounds or guarded-unwrap projection rewriter (`bounds.rs` / `unwrap.rs`).
pub(crate) fn fn_projection_elision(item: &RustItem) -> Option<ProjectionKind> {
    if !item.contract.requires.is_empty() || item.contract.ensures.is_empty() {
        return None;
    }
    let words: Vec<&str> = item.body.iter().map(|t| t.text.as_str()).collect();
    if bounds::expression(&words).is_some() {
        return Some(ProjectionKind::Bounds);
    }
    if unwrap::expression(&words).is_some() {
        return Some(ProjectionKind::Unwrap);
    }
    None
}

/// Returns the individual proof-fact lines (`no_overflow`, `unreachable_trap`,
/// `param_range`, `ret_range`, `loop_bound`, ...) emitted for an eligible function.
pub(crate) fn fn_proof_fact_lines(name: &str, item: &RustItem) -> Vec<String> {
    let mut buf = String::new();
    emit_fn_proof_facts(&mut buf, name, item);
    buf.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_owned)
        .collect()
}

/// Lists unproved function/process/spec callers referencing `target` in `program`.
pub(crate) fn unproved_callers_of(
    program: &Program,
    report: &ContractReport,
    target: &str,
) -> Vec<String> {
    let mut callers = BTreeSet::new();
    for item in &program.rust_items {
        if item.keyword != "fn" {
            continue;
        }
        let caller_name = item.name.as_deref().unwrap_or("");
        if caller_name == target || report.proved.contains(caller_name) {
            continue;
        }
        if item.body.iter().any(|tok| tok.text == target) {
            callers.insert(caller_name.to_owned());
        }
    }
    if !program.procs.is_empty() {
        callers.insert("<.dg proc>".to_owned());
    }
    if !program.specs.is_empty() {
        callers.insert("<.dg spec>".to_owned());
    }
    callers.into_iter().collect()
}

/// Lowers checked integer arithmetic (`+`, `-`, `*`, `+=`, `-=`, `*=`) inside eligible
/// proved-no-overflow functions to wrapping operations (`wrapping_add`, `wrapping_sub`,
/// `wrapping_mul`) and annotates each rewritten function with `#[allow(arithmetic_overflow)]`.
///
/// On rustc, also lower complete array and slice readers and guarded scalar enum projections.
/// Expects `source` to already have contract attributes stripped (or strips none itself).
pub fn elide_proved_checks(
    source: &str,
    program: &Program,
    report: &ContractReport,
    rustc: bool,
) -> ElisionResult {
    lower(source, program, &eligible_for_elision(program, report), rustc, true)
}

/// Keep ordinary arithmetic and checked indexing in the MIR input.
/// Format 1 has no per-operation proof that can authorize either change.
pub fn elide_proved_for_mir_llvm(source: &str) -> ElisionResult {
    ElisionResult { source: source.to_owned(), elided_fns: Vec::new(), elided_ops: 0 }
}

/// The workspace linker proved names in a different namespace. Only the
/// closed, precondition-free projection rules can cross that boundary.
pub(crate) fn project_workspace(source: &str, program: &Program, eligible: &BTreeSet<String>) -> ElisionResult {
    lower(source, program, eligible, true, false)
}

fn lower(source: &str, program: &Program, eligible: &BTreeSet<String>, rustc: bool, arithmetic: bool) -> ElisionResult {
    if eligible.is_empty() {
        return ElisionResult {
            source: source.to_owned(),
            elided_fns: Vec::new(),
            elided_ops: 0,
        };
    }

    let spans = find_fn_body_spans(source, eligible);
    if spans.is_empty() {
        return ElisionResult {
            source: source.to_owned(),
            elided_fns: Vec::new(),
            elided_ops: 0,
        };
    }

    let mut out = String::with_capacity(source.len() + spans.len() * 64);
    let mut cursor = 0usize;
    let mut elided_fns = Vec::new();
    let mut total_ops = 0usize;

    let unwraps = rustc && source.contains("unwrap") && !source.contains('!');
    let projections = rustc && (source.contains('[') || unwraps) && plain_module(source, program);
    for span in spans {
        let body_src = &source[span.body_open + 1..span.body_close];
        let candidate = body_src.contains('[') || (unwraps && body_src.contains("unwrap"));
        let replacement = if projections && candidate {
            projection(&source[span.fn_start..=span.body_close], &span.name, program, unwraps)
        } else {
            None
        };
        if let Some(read) = replacement {
            out.push_str(&source[cursor..=span.body_open]);
            out.push_str(&read);
            out.extend(body_src.chars().filter(|&c| c == '\n'));
            total_ops += 1;
        } else {
            if !arithmetic {
                continue;
            }
            // A function-level verdict is not an index witness. In particular
            // the same spelling can denote a shadowed local or a macro argument.
            // Only the exact-token projections above authorize unsafe reads.
            let (rewritten_body, ops) = rewrite_body_arithmetic(body_src);
            if ops == 0 {
                continue;
            }
            out.push_str(&source[cursor..span.fn_start]);
            out.push_str("#[allow(arithmetic_overflow)] ");
            out.push_str(&source[span.fn_start..=span.body_open]);
            out.push_str(&rewritten_body);
            total_ops += ops;
        }
        out.push('}');
        cursor = span.body_close + 1;
        elided_fns.push(span.name);
    }
    out.push_str(&source[cursor..]);

    ElisionResult {
        source: out,
        elided_fns,
        elided_ops: total_ops,
    }
}

/// Format 1 is a diagnostic summary. It carries neither a verified MIR
/// identity nor a derivation for a particular operation. The emitter must
/// not use it to remove traps or change LLVM semantics.
pub fn emit_proof_facts(program: &Program, report: &ContractReport) -> String {
    let eligible = eligible_for_elision(program, report);
    let mut out = String::from("format 1\n");
    if eligible.is_empty() {
        return out;
    }
    for item in program.contracted_fns() {
        let Some(name) = item.name.as_deref() else { continue };
        if !eligible.contains(name) {
            continue;
        }
        emit_fn_proof_facts(&mut out, name, item);
    }
    out
}

/// Format 2 binds each function's proof facts to the canonical 64-hex SHA-256
/// digest of its decoded MIR function (`mir-llvm`'s `ProofFacts::function_mir_sha256`).
/// Only functions present in both `eligible_for_elision(program, report)` and
/// `mir_digests` (with a valid 64-character hex digest) are emitted.
#[allow(dead_code)]
pub fn emit_proof_facts_v2(
    program: &Program,
    report: &ContractReport,
    mir_digests: &BTreeMap<String, String>,
) -> String {
    let eligible = eligible_for_elision(program, report);
    let mut out = String::from("format 2\n");
    if eligible.is_empty() || mir_digests.is_empty() {
        return out;
    }
    for item in program.contracted_fns() {
        let Some(name) = item.name.as_deref() else { continue };
        if !eligible.contains(name) {
            continue;
        }
        let Some((bound_target, digest)) = resolve_mir_digest(name, mir_digests) else {
            continue;
        };
        out.push_str(&format!("bind {bound_target} mir_sha256 {digest}\n"));
        emit_fn_proof_facts(&mut out, &bound_target, item);
    }
    out
}

/// Upgrades a format-1 `.pfacts` document to `format 2` by binding every target
/// that has a valid 64-hex SHA-256 entry in `mir_digests`. Facts for targets
/// without a matching digest are omitted so the result is always fully bound.
#[allow(dead_code)]
pub fn bind_proof_facts_v2(
    pfacts_text: &str,
    mir_digests: &BTreeMap<String, String>,
) -> String {
    let mut out = String::from("format 2\n");
    let mut bound = BTreeSet::new();
    for raw in pfacts_text.lines() {
        let line = raw.trim();
        if line.is_empty()
            || line.starts_with('#')
            || line == "format 1"
            || line == "format 2"
        {
            continue;
        }
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() < 2 || parts[0] == "bind" {
            continue;
        }
        let Some((bound_target, digest)) = resolve_mir_digest(parts[1], mir_digests) else {
            continue;
        };
        if bound.insert(bound_target.clone()) {
            out.push_str(&format!("bind {bound_target} mir_sha256 {digest}\n"));
        }
        out.push_str(parts[0]);
        out.push(' ');
        out.push_str(&bound_target);
        for arg in &parts[2..] {
            out.push(' ');
            out.push_str(arg);
        }
        out.push('\n');
    }
    out
}

/// Returns true iff `text` has a `format 2` `.pfacts` header (skipping blank
/// lines and `#` comments).
pub fn is_format2_pfacts(text: &str) -> bool {
    text.lines()
        .map(str::trim)
        .find(|l| !l.is_empty() && !l.starts_with('#'))
        == Some("format 2")
}

fn is_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

fn resolve_mir_digest(
    target: &str,
    mir_digests: &BTreeMap<String, String>,
) -> Option<(String, String)> {
    if let Some(digest) = mir_digests.get(target) {
        if is_sha256_hex(digest) {
            return Some((target.to_owned(), digest.to_ascii_lowercase()));
        }
        return None;
    }
    let short = target.rsplit("::").next().unwrap_or(target);
    let mut matches = mir_digests
        .iter()
        .filter(|(k, v)| k.rsplit("::").next() == Some(short) && is_sha256_hex(v));
    let (full_key, digest) = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some((full_key.clone(), digest.to_ascii_lowercase()))
}

fn emit_fn_proof_facts(out: &mut String, name: &str, item: &RustItem) {
    out.push_str(&format!("no_overflow {name}\n"));
    out.push_str(&format!("unreachable_trap {name}\n"));

    // Extract scalar parameter names/types and return type from item.body tokens.
    let (params, ret_signed) = parse_fn_sig_types(&item.body);

    // Extract parameter range / nonzero / pow2 facts from `#[requires]`.
    for (p_idx, (p_name, p_signed)) in params.iter().enumerate() {
        let mut lo: Option<i128> = None;
        let mut hi: Option<i128> = None;
        let mut nonzero = false;
        let mut pow2 = false;
        for req in &item.contract.requires {
            let text = render_tokens(&req.expr);
            if text.contains(&format!("({p_name} & ({p_name} - 1)) == 0"))
                || text.contains(&format!("{p_name} & ({p_name} - 1) == 0"))
            {
                pow2 = true;
            }
            for conj in text.split("&&") {
                extract_var_bound(conj.trim(), p_name, &mut lo, &mut hi, &mut nonzero);
            }
        }
        if pow2 {
            out.push_str(&format!("param_pow2 {name} {p_idx}\n"));
        }
        if nonzero {
            out.push_str(&format!("param_nonzero {name} {p_idx}\n"));
        }
        if let (Some(l), Some(h)) = (lo, hi) {
            if l <= h {
                let s = if *p_signed { 's' } else { 'u' };
                out.push_str(&format!("param_range {name} {p_idx} {l} {h} {s}\n"));
            }
        }
    }

    // Extract return value range from `#[ensures]`.
    if let Some(signed) = ret_signed {
        let mut lo: Option<i128> = if signed { None } else { Some(0) };
        let mut hi: Option<i128> = None;
        let mut _nz = false;
        for ens in &item.contract.ensures {
            let text = render_tokens(&ens.expr);
            for conj in text.split("&&") {
                extract_var_bound(conj.trim(), &ens.ret, &mut lo, &mut hi, &mut _nz);
            }
        }
        if let (Some(l), Some(h)) = (lo, hi) {
            if l <= h {
                let s = if signed { 's' } else { 'u' };
                out.push_str(&format!("ret_range {name} {l} {h} {s}\n"));
            }
        }
    }

    // Extract small bounded `while` loop trip count (1..=16) for full unrolling
    // (`proofs/src/ContractElision.antt::loop_bound_unroll_sound`).
    if let Some(bound) = detect_small_loop_bound(&item.body) {
        out.push_str(&format!("loop_bound {name} {bound}\n"));
    }

    // Emit `inbounds_proj` and `param_noalias` for proved safe functions without
    // raw-pointer parameters (`proofs/src/PointerAttributes.antt`).
    let (has_raw_ptr, ref_params) = analyze_sig_ptr_facts(&item.body);
    if !has_raw_ptr {
        out.push_str(&format!("inbounds_proj {name}\n"));
        for p_idx in ref_params {
            out.push_str(&format!("param_noalias {name} {p_idx}\n"));
        }
    }
}

fn analyze_sig_ptr_facts(tokens: &[crate::lexer::Token]) -> (bool, Vec<usize>) {
    let mut i = 0usize;
    while i < tokens.len() && tokens[i].text != "(" {
        i += 1;
    }
    if i >= tokens.len() {
        return (false, Vec::new());
    }
    i += 1;
    let mut depth = 1usize;
    let mut cur: Vec<&str> = Vec::new();
    let mut params: Vec<Vec<&str>> = Vec::new();
    while i < tokens.len() && depth > 0 {
        let t = tokens[i].text.as_str();
        if t == "(" {
            depth += 1;
            cur.push(t);
        } else if t == ")" {
            depth -= 1;
            if depth == 0 {
                break;
            }
            cur.push(t);
        } else if t == "," && depth == 1 {
            if !cur.is_empty() {
                params.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(t);
        }
        i += 1;
    }
    if !cur.is_empty() {
        params.push(cur);
    }

    let mut has_raw_ptr = false;
    let mut ref_params = Vec::new();
    for (idx, p) in params.iter().enumerate() {
        let Some(colon) = p.iter().position(|&t| t == ":") else {
            continue;
        };
        let ty = &p[colon + 1..];
        if ty.windows(2).any(|w| w[0] == "*" && (w[1] == "const" || w[1] == "mut"))
            || ty.contains(&"UnsafeCell")
        {
            has_raw_ptr = true;
        } else if ty.first() == Some(&"&") {
            ref_params.push(idx);
        }
    }
    // Also check body for raw pointer casts or UnsafeCell.
    if tokens
        .windows(2)
        .any(|w| w[0].text == "*" && (w[1].text == "const" || w[1].text == "mut"))
        || tokens.iter().any(|t| t.text == "UnsafeCell")
    {
        has_raw_ptr = true;
    }
    (has_raw_ptr, ref_params)
}

/// Detects a proved function's small bounded `while` loop of the form:
///   `let mut v [: T] = INIT; ... while ... v < K { ... v = v + 1; }`
/// (or `v <= K`, or `v += 1`) with `1 <= max_trips <= 16`.
fn detect_small_loop_bound(tokens: &[crate::lexer::Token]) -> Option<u32> {
    let mut inits: BTreeMap<&str, i128> = BTreeMap::new();
    let mut i = 0usize;
    let mut best: Option<u32> = None;
    while i < tokens.len() {
        // Match `let mut <var> [: <ty>] = <int> ;`
        if tokens[i].text == "let" && i + 4 < tokens.len() && tokens[i + 1].text == "mut" {
            let var = tokens[i + 2].text.as_str();
            let mut j = i + 3;
            while j < tokens.len() && tokens[j].text != "=" && tokens[j].text != ";" {
                j += 1;
            }
            if j + 2 < tokens.len() && tokens[j].text == "=" && tokens[j + 2].text == ";" {
                if let Ok(v) = tokens[j + 1].text.replace('_', "").parse::<i128>() {
                    if (0..=64).contains(&v) {
                        inits.insert(var, v);
                    }
                }
            }
        }
        // Match `while <cond> { <body> }`
        if tokens[i].text == "while" {
            let cond_start = i + 1;
            let mut brace = cond_start;
            while brace < tokens.len() && tokens[brace].text != "{" {
                brace += 1;
            }
            if brace < tokens.len() {
                let mut depth = 1usize;
                let mut body_end = brace + 1;
                while body_end < tokens.len() && depth > 0 {
                    if tokens[body_end].text == "{" {
                        depth += 1;
                    } else if tokens[body_end].text == "}" {
                        depth -= 1;
                    }
                    body_end += 1;
                }
                let cond = &tokens[cond_start..brace];
                let body = &tokens[brace + 1..body_end.saturating_sub(1)];
                for c in 0..cond.len().saturating_sub(2) {
                    let var = cond[c].text.as_str();
                    let op = cond[c + 1].text.as_str();
                    if (op == "<" || op == "<=") && inits.contains_key(var) {
                        if let Ok(limit) = cond[c + 2].text.replace('_', "").parse::<i128>() {
                            let init = inits[var];
                            let trips = if op == "<" { limit - init } else { limit - init + 1 };
                            if (1..=16).contains(&trips) && has_unit_increment(body, var) {
                                let t = trips as u32;
                                best = Some(best.map_or(t, |b| b.min(t)));
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
    best
}

fn has_unit_increment(body: &[crate::lexer::Token], var: &str) -> bool {
    let mut found = false;
    for k in 0..body.len() {
        if body[k].text != var {
            continue;
        }
        // Check `var = var + 1`
        if k + 4 < body.len()
            && body[k + 1].text == "="
            && body[k + 2].text == var
            && body[k + 3].text == "+"
            && body[k + 4].text == "1"
        {
            found = true;
            continue;
        }
        // Check `var += 1`
        if k + 2 < body.len() && body[k + 1].text == "+=" && body[k + 2].text == "1" {
            found = true;
            continue;
        }
        // Reject any other assignment to `var` inside the loop body.
        if k + 1 < body.len() && matches!(body[k + 1].text.as_str(), "=" | "+=" | "-=" | "*=" | "/=") {
            return false;
        }
    }
    found
}

fn render_tokens(tokens: &[crate::lexer::Token]) -> String {
    tokens.iter().map(|t| t.text.as_str()).collect::<Vec<_>>().join(" ")
}

fn parse_fn_sig_types(tokens: &[crate::lexer::Token]) -> (Vec<(String, bool)>, Option<bool>) {
    let mut params = Vec::new();
    let mut i = 0usize;
    while i < tokens.len() && tokens[i].text != "(" {
        i += 1;
    }
    if i >= tokens.len() {
        return (params, None);
    }
    i += 1;
    let mut depth = 1usize;
    let mut cur: Vec<&str> = Vec::new();
    while i < tokens.len() && depth > 0 {
        let t = tokens[i].text.as_str();
        if t == "(" {
            depth += 1;
            cur.push(t);
        } else if t == ")" {
            depth -= 1;
            if depth == 0 {
                break;
            }
            cur.push(t);
        } else if t == "," && depth == 1 {
            if let Some(p) = parse_param_signed(&cur) {
                params.push(p);
            }
            cur.clear();
        } else {
            cur.push(t);
        }
        i += 1;
    }
    if let Some(p) = parse_param_signed(&cur) {
        params.push(p);
    }
    let mut ret_signed = None;
    while i < tokens.len() && tokens[i].text != "{" {
        if tokens[i].text == "->" && i + 1 < tokens.len() {
            ret_signed = int_type_signed(tokens[i + 1].text.as_str());
            break;
        }
        i += 1;
    }
    (params, ret_signed)
}

fn parse_param_signed(toks: &[&str]) -> Option<(String, bool)> {
    let colon = toks.iter().position(|&t| t == ":")?;
    let name = toks[..colon].last()?.to_string();
    let ty = toks.get(colon + 1).copied()?;
    let signed = int_type_signed(ty).unwrap_or(false);
    Some((name, signed))
}

fn int_type_signed(ty: &str) -> Option<bool> {
    match ty {
        "i8" | "i16" | "i32" | "i64" | "isize" => Some(true),
        "u8" | "u16" | "u32" | "u64" | "usize" => Some(false),
        _ => None,
    }
}

fn parse_i128_lit(s: &str) -> Option<i128> {
    let s = s.trim().replace(' ', "");
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        i128::from_str_radix(&hex.replace('_', ""), 16).ok()
    } else {
        s.replace('_', "").parse::<i128>().ok()
    }
}

fn extract_var_bound(
    conj: &str,
    var: &str,
    lo: &mut Option<i128>,
    hi: &mut Option<i128>,
    nonzero: &mut bool,
) {
    let parts: Vec<&str> = conj.split_whitespace().collect();
    // Handle `var OP lit` or `var OP - lit`
    if parts.len() >= 3 && parts[0] == var {
        let op = parts[1];
        let rhs = parts[2..].join("");
        if let Some(v) = parse_i128_lit(&rhs) {
            match op {
                ">=" => *lo = Some(lo.map_or(v, |c| c.max(v))),
                ">" => *lo = Some(lo.map_or(v + 1, |c| c.max(v + 1))),
                "<=" => *hi = Some(hi.map_or(v, |c| c.min(v))),
                "<" => *hi = Some(hi.map_or(v - 1, |c| c.min(v - 1))),
                "==" => {
                    *lo = Some(lo.map_or(v, |c| c.max(v)));
                    *hi = Some(hi.map_or(v, |c| c.min(v)));
                }
                "!=" if v == 0 => *nonzero = true,
                _ => {}
            }
        }
    }
}

struct FnSpan {
    name: String,
    fn_start: usize,
    body_open: usize,
    body_close: usize,
}

/// Scans `source` (skipping comments and string literals) to locate the byte ranges of
/// top-level `fn <name>(...) ... { ... }` items whose names are in `targets`.
fn find_fn_body_spans(source: &str, targets: &BTreeSet<String>) -> Vec<FnSpan> {
    let bytes = source.as_bytes();
    let mut spans = Vec::new();
    let mut i = 0usize;
    let mut brace_depth = 0usize;

    while i < bytes.len() {
        if let Some(next) = skip_comment_or_string(bytes, i) {
            i = next;
            continue;
        }
        let b = bytes[i];
        if b == b'{' {
            brace_depth += 1;
            i += 1;
            continue;
        }
        if b == b'}' {
            brace_depth = brace_depth.saturating_sub(1);
            i += 1;
            continue;
        }
        if brace_depth == 0 && is_ident_start(b) {
            let tok_start = i;
            let tok_end = scan_ident(bytes, i);
            let word = &source[tok_start..tok_end];
            if word == "fn" {
                // Find the function name right after `fn`.
                let mut j = skip_ws_and_comments(bytes, tok_end);
                if j < bytes.len() && is_ident_start(bytes[j]) {
                    let name_start = j;
                    let name_end = scan_ident(bytes, j);
                    let name = &source[name_start..name_end];
                    if targets.contains(name) {
                        // Scan forward to the opening `{` of the body (at paren depth 0).
                        j = name_end;
                        let mut pdepth = 0usize;
                        let mut body_open = None;
                        while j < bytes.len() {
                            if let Some(next) = skip_comment_or_string(bytes, j) {
                                j = next;
                                continue;
                            }
                            match bytes[j] {
                                b'(' | b'[' => pdepth += 1,
                                b')' | b']' => pdepth = pdepth.saturating_sub(1),
                                b'{' if pdepth == 0 => {
                                    body_open = Some(j);
                                    break;
                                }
                                b';' if pdepth == 0 => break,
                                _ => {}
                            }
                            j += 1;
                        }
                        if let Some(open) = body_open {
                            if let Some(close) = find_matching_brace(bytes, open) {
                                // Walk back to include `pub`, `const`, `unsafe` if immediately before `fn`.
                                let fn_start = backtrack_fn_modifiers(source, tok_start);
                                spans.push(FnSpan {
                                    name: name.to_owned(),
                                    fn_start,
                                    body_open: open,
                                    body_close: close,
                                });
                                i = close + 1;
                                continue;
                            }
                        }
                    }
                }
            }
            i = tok_end;
            continue;
        }
        i += 1;
    }
    spans
}

fn backtrack_fn_modifiers(source: &str, mut start: usize) -> usize {
    let bytes = source.as_bytes();
    loop {
        let mut j = start;
        while j > 0 && matches!(bytes[j - 1], b' ' | b'\t') {
            j -= 1;
        }
        if j == 0 || !is_ident_cont(bytes[j - 1]) {
            break;
        }
        let end = j;
        while j > 0 && is_ident_cont(bytes[j - 1]) {
            j -= 1;
        }
        let word = &source[j..end];
        if matches!(word, "pub" | "const" | "unsafe" | "async") {
            start = j;
        } else {
            break;
        }
    }
    start
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn scan_ident(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && is_ident_cont(bytes[i]) {
        i += 1;
    }
    i
}

fn skip_ws_and_comments(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() {
        if bytes[i].is_ascii_whitespace() {
            i += 1;
        } else if let Some(next) = skip_comment_only(bytes, i) {
            i = next;
        } else {
            break;
        }
    }
    i
}

fn skip_comment_only(bytes: &[u8], i: usize) -> Option<usize> {
    if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
        let mut j = i + 2;
        while j < bytes.len() && bytes[j] != b'\n' {
            j += 1;
        }
        return Some(j);
    }
    if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
        let mut j = i + 2;
        let mut depth = 1usize;
        while j + 1 < bytes.len() && depth > 0 {
            if bytes[j] == b'/' && bytes[j + 1] == b'*' {
                depth += 1;
                j += 2;
            } else if bytes[j] == b'*' && bytes[j + 1] == b'/' {
                depth -= 1;
                j += 2;
            } else {
                j += 1;
            }
        }
        return Some(j);
    }
    None
}

fn skip_comment_or_string(bytes: &[u8], i: usize) -> Option<usize> {
    if let Some(next) = skip_comment_only(bytes, i) {
        return Some(next);
    }
    if bytes[i] == b'"' {
        let mut j = i + 1;
        while j < bytes.len() {
            if bytes[j] == b'\\' {
                j += 2;
                continue;
            }
            if bytes[j] == b'"' {
                return Some(j + 1);
            }
            j += 1;
        }
        return Some(bytes.len());
    }
    if bytes[i] == b'\'' {
        // Distinguish char literal `'a'` / `'\n'` from lifetime `'a`.
        if i + 2 < bytes.len() && bytes[i + 1] == b'\\' {
            let mut j = i + 3;
            while j < bytes.len() && bytes[j] != b'\'' && bytes[j] != b'\n' {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'\'' {
                return Some(j + 1);
            }
        } else if i + 2 < bytes.len() && bytes[i + 2] == b'\'' {
            return Some(i + 3);
        }
    }
    None
}

fn find_matching_brace(bytes: &[u8], open: usize) -> Option<usize> {
    let mut i = open + 1;
    let mut depth = 1usize;
    while i < bytes.len() {
        if let Some(next) = skip_comment_or_string(bytes, i) {
            i = next;
            continue;
        }
        match bytes[i] {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

// ---------------------------------------------------------------------------
// Token-level arithmetic rewriter for proved function bodies
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TokKind {
    Ident,
    Number,
    Op,
    Other,
}

#[derive(Debug, Clone)]
struct Piece {
    kind: TokKind,
    text: String,
    ws_before: String,
}

fn tokenize_body(src: &str) -> Vec<Piece> {
    let bytes = src.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut ws = String::new();

    while i < bytes.len() {
        if bytes[i].is_ascii_whitespace() {
            let start = i;
            while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            ws.push_str(&src[start..i]);
            continue;
        }
        if let Some(next) = skip_comment_only(bytes, i) {
            ws.push_str(&src[i..next]);
            i = next;
            continue;
        }
        if let Some(next) = skip_comment_or_string(bytes, i) {
            out.push(Piece {
                kind: TokKind::Other,
                text: src[i..next].to_owned(),
                ws_before: std::mem::take(&mut ws),
            });
            i = next;
            continue;
        }
        let b = bytes[i];
        if is_ident_start(b) {
            let end = scan_ident(bytes, i);
            out.push(Piece {
                kind: TokKind::Ident,
                text: src[i..end].to_owned(),
                ws_before: std::mem::take(&mut ws),
            });
            i = end;
        } else if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(Piece {
                kind: TokKind::Number,
                text: src[start..i].to_owned(),
                ws_before: std::mem::take(&mut ws),
            });
        } else {
            // Multi-char operators first.
            let two = src.get(i..i + 2);
            let len = match two {
                Some("+=" | "-=" | "*=" | "/=" | "%=" | "==" | "!=" | "<=" | ">=" | "&&"
                    | "||" | "<<" | ">>" | "->" | "=>" | "::" | "..") => 2,
                _ => 1,
            };
            let text = src[i..i + len].to_owned();
            let kind = if matches!(text.as_str(), "+" | "-" | "*" | "+=" | "-=" | "*=") {
                TokKind::Op
            } else {
                TokKind::Other
            };
            out.push(Piece {
                kind,
                text,
                ws_before: std::mem::take(&mut ws),
            });
            i += len;
        }
    }
    if !ws.is_empty() {
        out.push(Piece {
            kind: TokKind::Other,
            text: String::new(),
            ws_before: ws,
        });
    }
    out
}

/// Rewrites binary `+`, `-`, `*` and compound `+=`, `-=`, `*=` inside a proved function body
/// into `.wrapping_add(...)`, `.wrapping_sub(...)`, `.wrapping_mul(...)`, preserving comments
/// and operator precedence (`*` tighter than `+`/`-`).
fn rewrite_body_arithmetic(body: &str) -> (String, usize) {
    let pieces = tokenize_body(body);
    let mut ops = 0usize;
    let rewritten = rewrite_slice(&pieces, &mut ops);
    (rewritten, ops)
}

fn render_pieces(pieces: &[Piece]) -> String {
    let mut s = String::new();
    for p in pieces {
        s.push_str(&p.ws_before);
        s.push_str(&p.text);
    }
    s
}

/// Returns true if the token at `idx` can be the end of an operand expression (so a following
/// `+`, `-`, `*` is binary rather than unary `-` or deref `*`).
fn ends_operand(p: &Piece) -> bool {
    match p.kind {
        TokKind::Number => true,
        TokKind::Ident => !matches!(
            p.text.as_str(),
            "return" | "if" | "else" | "while" | "for" | "in" | "match" | "let" | "mut" | "as"
        ),
        TokKind::Other => {
            p.text.ends_with(')') || p.text.ends_with(']') || p.text.ends_with('}')
        }
        TokKind::Op => false,
    }
}

fn starts_operand(p: &Piece) -> bool {
    match p.kind {
        TokKind::Number => true,
        TokKind::Ident => !matches!(p.text.as_str(), "else" | "as"),
        TokKind::Other => p.text.starts_with('(') || p.text.starts_with('['),
        TokKind::Op => false,
    }
}

/// Scans a single atomic/postfix operand ending at `end` (exclusive), returning its start index.
fn scan_operand_backward(pieces: &[Piece], end: usize) -> Option<usize> {
    if end == 0 {
        return None;
    }
    let last = &pieces[end - 1];
    if !ends_operand(last) {
        return None;
    }
    let mut idx = end - 1;
    loop {
        // Collapsed call/index group `(...)` or `[...]`: include preceding callee/receiver if any.
        if pieces[idx].kind == TokKind::Other
            && (pieces[idx].text.starts_with('(') || pieces[idx].text.starts_with('['))
            && idx > 0
            && (pieces[idx - 1].kind == TokKind::Ident || ends_operand(&pieces[idx - 1]))
        {
            idx -= 1;
            continue;
        }
        // Handle `.field` or `::path` chains.
        if idx >= 2 && matches!(pieces[idx - 1].text.as_str(), "." | "::") {
            idx -= 2;
            continue;
        }
        break;
    }
    Some(idx)
}

/// Scans a single atomic/postfix operand starting at `start`, returning its end index (exclusive).
fn scan_operand_forward(pieces: &[Piece], start: usize) -> Option<usize> {
    if start >= pieces.len() || !starts_operand(&pieces[start]) {
        return None;
    }
    let mut idx = start + 1;
    loop {
        // Continue across postfix `(args)`, `[idx]`, `.method`, `::item`.
        if idx < pieces.len() {
            if pieces[idx].kind == TokKind::Other
                && (pieces[idx].text.starts_with('(') || pieces[idx].text.starts_with('['))
            {
                idx += 1;
                continue;
            }
            if matches!(pieces[idx].text.as_str(), "." | "::") && idx + 1 < pieces.len() {
                idx += 2;
                continue;
            }
        }
        break;
    }
    Some(idx)
}

/// Rewrites a token slice, recursively descending into `(...)`, `[...]`, `{...}` first,
/// then lowering `*`, then `+`/`-`, then compound `+=`/`-=`/`*=`.
fn rewrite_slice(pieces: &[Piece], ops: &mut usize) -> String {
    // 1. Recursively rewrite inside balanced `(...)`, `[...]`, `{...}` groups into collapsed pieces.
    let mut flat: Vec<Piece> = Vec::with_capacity(pieces.len());
    let mut i = 0usize;
    while i < pieces.len() {
        let t = pieces[i].text.as_str();
        if matches!(t, "(" | "[" | "{") {
            let close = match t {
                "(" => ")",
                "[" => "]",
                "{" => "}",
                _ => unreachable!(),
            };
            let start = i;
            let mut depth = 1usize;
            i += 1;
            while i < pieces.len() && depth > 0 {
                if pieces[i].text == t {
                    depth += 1;
                } else if pieces[i].text == close {
                    depth -= 1;
                }
                i += 1;
            }
            if depth == 0 {
                let inner = rewrite_slice(&pieces[start + 1..i - 1], ops);
                let mut combined = String::new();
                combined.push_str(t);
                combined.push_str(&inner);
                combined.push_str(&pieces[i - 1].ws_before);
                combined.push_str(close);
                flat.push(Piece {
                    kind: TokKind::Other,
                    text: combined,
                    ws_before: pieces[start].ws_before.clone(),
                });
                continue;
            } else {
                flat.push(pieces[start].clone());
                i = start + 1;
                continue;
            }
        }
        flat.push(pieces[i].clone());
        i += 1;
    }

    // 2. Rewrite multiplicative `*` left-to-right.
    let flat = fold_binary_ops(flat, &["*"], ops);
    // 3. Rewrite additive `+`, `-` left-to-right.
    let flat = fold_binary_ops(flat, &["+", "-"], ops);
    // 4. Rewrite compound `+=`, `-=`, `*=` statements (up to `;`).
    let flat = fold_compound_ops(flat, ops);

    render_pieces(&flat)
}

fn fold_binary_ops(mut pieces: Vec<Piece>, target_ops: &[&str], ops: &mut usize) -> Vec<Piece> {
    let mut i = 1usize;
    while i + 1 < pieces.len() {
        let op_str = pieces[i].text.as_str();
        if pieces[i].kind == TokKind::Op && target_ops.contains(&op_str) {
            if let (Some(lhs_start), Some(rhs_end)) = (
                scan_operand_backward(&pieces, i),
                scan_operand_forward(&pieces, i + 1),
            ) {
                let method = match op_str {
                    "+" => "wrapping_add",
                    "-" => "wrapping_sub",
                    "*" => "wrapping_mul",
                    _ => unreachable!(),
                };
                let ws_before = pieces[lhs_start].ws_before.clone();
                let mut lhs_pieces = pieces[lhs_start..i].to_vec();
                lhs_pieces[0].ws_before.clear();
                let mut rhs_pieces = pieces[i + 1..rhs_end].to_vec();
                rhs_pieces[0].ws_before.clear();
                let lhs_text = render_pieces(&lhs_pieces);
                let rhs_text = render_pieces(&rhs_pieces);
                let combined = format!("({lhs_text}).{method}({rhs_text})");
                pieces.splice(
                    lhs_start..rhs_end,
                    std::iter::once(Piece {
                        kind: TokKind::Other,
                        text: combined,
                        ws_before,
                    }),
                );
                *ops += 1;
                i = lhs_start + 1;
                continue;
            }
        }
        i += 1;
    }
    pieces
}

fn fold_compound_ops(mut pieces: Vec<Piece>, ops: &mut usize) -> Vec<Piece> {
    let mut i = 1usize;
    while i + 1 < pieces.len() {
        let op_str = pieces[i].text.as_str();
        if pieces[i].kind == TokKind::Op && matches!(op_str, "+=" | "-=" | "*=") {
            if let Some(lhs_start) = scan_operand_backward(&pieces, i) {
                // Scan RHS up to `;` or end of slice.
                let mut rhs_end = i + 1;
                while rhs_end < pieces.len() && pieces[rhs_end].text != ";" {
                    rhs_end += 1;
                }
                if rhs_end > i + 1 {
                    let method = match op_str {
                        "+=" => "wrapping_add",
                        "-=" => "wrapping_sub",
                        "*=" => "wrapping_mul",
                        _ => unreachable!(),
                    };
                    let ws_before = pieces[lhs_start].ws_before.clone();
                    let mut lhs_pieces = pieces[lhs_start..i].to_vec();
                    lhs_pieces[0].ws_before.clear();
                    let mut rhs_pieces = pieces[i + 1..rhs_end].to_vec();
                    rhs_pieces[0].ws_before.clear();
                    let lhs_text = render_pieces(&lhs_pieces);
                    let rhs_text = render_pieces(&rhs_pieces);
                    let combined = format!("{lhs_text} = ({lhs_text}).{method}({rhs_text})");
                    pieces.splice(
                        lhs_start..rhs_end,
                        std::iter::once(Piece {
                            kind: TokKind::Other,
                            text: combined,
                            ws_before,
                        }),
                    );
                    *ops += 1;
                    i = lhs_start + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    pieces
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formal::control::contracts;

    fn parse_prog(src: &str) -> Program {
        crate::parser::parse(crate::lexer::lex(src).expect("lex")).expect("parse")
    }

    #[test]
    fn elides_unconditionally_proved_fn_and_private_verified_callee() {
        let src = r#"
#[requires(a <= 1000)]
#[requires(b <= 1000)]
#[ensures(|r| r == a + b)]
fn add_small(a: u64, b: u64) -> u64 {
    a + b
}

#[requires(x <= 500)]
#[ensures(|r| r == x * 2 + 1)]
fn verified_caller(x: u64) -> u64 {
    add_small(x * 2, 1)
}

#[ensures(|r| r == (x as u16) + 1)]
pub fn always_safe(x: u8) -> u16 {
    (x as u16) + 1
}
"#;
        let prog = parse_prog(src);
        let report = contracts::verify("elide_test", &prog, &[]);
        assert!(report.proved.contains("add_small"), "{:?}", report.results);
        assert!(report.proved.contains("verified_caller"), "{:?}", report.results);
        assert!(report.proved.contains("always_safe"), "{:?}", report.results);

        let stripped = contracts::strip_contract_attrs(src).expect("strip");
        let res = elide_proved_checks(&stripped, &prog, &report, true);

        assert!(res.elided_fns.contains(&"add_small".to_owned()), "{res:?}");
        assert!(res.elided_fns.contains(&"verified_caller".to_owned()), "{res:?}");
        assert!(res.elided_fns.contains(&"always_safe".to_owned()), "{res:?}");
        assert!(res.elided_ops >= 3, "expected >=3 elided ops, got {}", res.elided_ops);
        assert!(res.source.contains("wrapping_add"), "{}", res.source);
        assert!(res.source.contains("wrapping_mul"), "{}", res.source);
        assert!(res.source.contains("#[allow(arithmetic_overflow)]"), "{}", res.source);
    }

    #[test]
    fn refuses_elision_when_contract_is_broken_or_caller_is_unproved() {
        let src = r#"
#[requires(a <= 100)]
#[ensures(|r| r == a + 1)]
fn has_unproved_caller(a: u8) -> u8 {
    a + 1
}

#[requires(a <= 100)]
#[ensures(|r| r == a + 1)]
pub fn public_with_requires(a: u8) -> u8 {
    a + 1
}

#[ensures(|r| r >= x)]
fn broken_overflow(x: u8) -> u8 {
    x + 1
}

fn unverified_main(v: u8) -> u8 {
    has_unproved_caller(v)
}
"#;
        let prog = parse_prog(src);
        let report = contracts::verify("elide_unsound_test", &prog, &[]);
        assert!(report.proved.contains("has_unproved_caller"));
        assert!(report.proved.contains("public_with_requires"));
        assert!(!report.proved.contains("broken_overflow"));

        let stripped = contracts::strip_contract_attrs(src).expect("strip");
        let res = elide_proved_checks(&stripped, &prog, &report, true);

        // None of the three may be elided:
        // - `has_unproved_caller` is called by `unverified_main` (unproved caller!)
        // - `public_with_requires` is `pub` with `#[requires]` (external callers unverified!)
        // - `broken_overflow` failed contract verification!
        assert!(
            res.elided_fns.is_empty(),
            "must never elide when any caller or contract is unproved: {:?}",
            res.elided_fns
        );
        assert_eq!(res.elided_ops, 0);
        assert_eq!(res.source, stripped);
    }

    #[test]
    fn guarded_unwraps_use_the_same_value_and_a_copy_fallback() {
        let src = r#"
#[ensures(|r| v.is_some() || r == d)]
pub fn opt(v: Option<u8>, d: u8) -> u8 {
    if v.is_some() { v.unwrap() } else { d }
}

#[ensures(|r| v.is_ok() || r == 0)]
pub fn res(v: Result<u8, u16>) -> u8 {
    if v.is_err() { 0 } else { v.unwrap() }
}
"#;
        let prog = parse_prog(src);
        let report = contracts::verify("guarded", &prog, &[]);
        let stripped = contracts::strip_contract_attrs(src).unwrap();
        let result = elide_proved_checks(&stripped, &prog, &report, true);
        assert_eq!(result.elided_ops, 2, "{result:?} {:?}", report.results);
        assert!(result.source.contains("v.unwrap_or(d)"));
        assert!(result.source.contains("v.unwrap_or(0)"));
        assert!(!result.source.contains("unsafe"));
        assert!(!result.source.contains(".unwrap()"));
        assert_eq!(result.source.lines().count(), stripped.lines().count());
        assert_eq!(elide_proved_checks(&stripped, &prog, &report, false).source, stripped);
        assert_eq!(elide_proved_checks(&stripped, &prog, &ContractReport::default(), true).source, stripped);

        let main = r#"
fn main() {
    for i in u8::MIN..=u8::MAX {
        assert_eq!(opt(Some(i), !i), i);
        assert_eq!(opt(None, i), i);
        assert_eq!(res(Ok(i)), i);
        assert_eq!(res(Err(i.into())), 0);
    }
}
"#;
        run_rewritten("unwraps", result.source, main);
    }

    #[test]
    fn early_exit_projections_keep_the_fallthrough_condition() {
        let src = r#"
#[ensures(|r| v.is_some() || r == d)]
pub fn opt(v: Option<u8>, d: u8) -> u8 {
    if v.is_none() { return d; }
    v.unwrap()
}
#[ensures(|r| v.is_ok() || r == 0)]
pub fn res(v: Result<u8, u16>) -> u8 {
    if v.is_err() { return 0; }
    v.unwrap()
}
#[ensures(|r| i >= 3 || r == a[i])]
pub fn prefix(a: &[u8; 4], i: usize) -> u8 {
    if i >= 3 { return 0; }
    a[i]
}
#[ensures(|r| i >= 4 || r == a[i])]
pub fn at(a: &[u8; 4], i: usize) -> u8 {
    if i < 4 { return a[i]; }
    0
}
"#;
        let prog = parse_prog(src);
        let report = contracts::verify("early", &prog, &[]);
        let stripped = contracts::strip_contract_attrs(src).unwrap();
        let result = elide_proved_checks(&stripped, &prog, &report, true);
        assert_eq!(result.elided_ops, 4, "{result:?} {:?}", report.results);
        assert_eq!(result.source.matches(".unwrap_or(").count(), 2);
        assert_eq!(result.source.matches("get_unchecked").count(), 2);
        assert_eq!(result.source.lines().count(), stripped.lines().count());
        run_rewritten("early", result.source, r#"
fn main() {
    for x in 0..=u8::MAX {
        assert_eq!(opt(Some(x), !x), x);
        assert_eq!(opt(None, x), x);
        assert_eq!(res(Ok(x)), x);
        assert_eq!(res(Err(x.into())), 0);
    }
    let a = [1, 2, 3, 4];
    for i in [0, 1, 2, 3, 4, usize::MAX] {
        assert_eq!(prefix(&a, i), a[..3].get(i).copied().unwrap_or(0));
        assert_eq!(at(&a, i), a.get(i).copied().unwrap_or(0));
    }
}
"#);
        for bad in [
            "fn f(v: Option<u8>) -> u8 { if v.is_some() { return 0; } v.unwrap() }",
            "fn f(mut v: Result<u8,u8>) -> u8 { if v.is_err() { return 0; } v = Err(1); v.unwrap() }",
            "fn f(v: Option<u8>) -> u8 { if v.is_none() { return 0; } let v = None; v.unwrap() }",
            "fn f(v: Result<u8,u8>) -> u8 { if v.is_err() { return v.unwrap(); } 0 }",
            "fn f(a: &[u8; 4], i: usize) -> u8 { if i > 4 { return 0; } a[i] }",
            "fn f(a: &[u8; 4], i: usize) -> u8 { if i >= 5 { return 0; } a[i] }",
            "fn f(a: &[u8; 4], i: usize) -> u8 { if i >= 4 { return 0; } let i = 4; a[i] }",
        ] {
            let prog = parse_prog(&format!("#[ensures(|r| r == 0)] {bad}"));
            assert!(projection(bad, "f", &prog, true).is_none(), "{bad}");
        }
    }

    #[test]
    fn real_slice_lengths_guard_only_the_matching_read() {
        let src = r#"
#[ensures(|r| i >= a.len() || r == a[i])]
pub fn maybe(a: &[u8], i: usize) -> u8 {
    if i >= a.len() { return 0; }
    a[i]
}
#[ensures(|r| i < a.len() || r == 0)]
pub fn guarded(a: &[i16], i: usize) -> i16 {
    if i < a.len() { a[i] } else { 0 }
}
#[ensures(|r| i >= a.len() || r == a[i])]
pub fn wrong(a: &[u8], i: usize) -> u8 {
    if i > a.len() { return 0; }
    a[i]
}
#[ensures(|r| i >= a.len() || r == a[i])]
pub fn unrelated(a: &[u8], b: &[u8], i: usize) -> u8 {
    if i >= b.len() { return 0; }
    a[i]
}
"#;
        let prog = parse_prog(src);
        let report = contracts::verify("slice", &prog, &[]);
        let stripped = contracts::strip_contract_attrs(src).unwrap();
        let result = elide_proved_checks(&stripped, &prog, &report, true);
        assert_eq!(result.elided_fns, ["maybe", "guarded"], "{:?}", report.results);
        assert_eq!(result.source.matches("get_unchecked").count(), 2);
        for bad in ["wrong", "unrelated"] {
            assert!(report.results.iter().any(|r|
                r.name == bad && matches!(r.verdict, ContractVerdict::Broken { .. })
            ), "{:?}", report.results);
        }
        for bad in [
            "fn f(a: &[u8], i: usize) -> u8 { if i > a.len() { return 0; } a[i] }",
            "fn f(a: &[u8], i: usize) -> u8 { if i >= a.len() { return 0; } let a = &[]; a[i] }",
            "fn f(a: &[u8], i: usize) -> u8 { if i >= a.len() { return 0; } let i = 9; a[i] }",
            "fn f(a: &[u8], i: usize) -> u8 { if i >= b.len() { return 0; } a[i] }",
            "fn f(a: &mut [u8], i: usize) -> u8 { if i >= a.len() { return 0; } a[i] }",
        ] {
            let prog = parse_prog(&format!("#[ensures(|r| r == 0)] {bad}"));
            assert!(projection(bad, "f", &prog, true).is_none(), "{bad}");
        }
        run_rewritten("slices", result.source, r#"
fn main() {
    for n in 0..=4 {
        let a = &[1, 2, 3, 4][..n];
        let b = &[-1, 2, -3, 4][..n];
        for i in [0, 1, 2, 3, 4, usize::MAX] {
            assert_eq!(maybe(a, i), a.get(i).copied().unwrap_or(0));
            assert_eq!(guarded(b, i), b.get(i).copied().unwrap_or(0));
        }
    }
}
"#);
    }

    #[test]
    fn real_slice_lengths_guard_only_the_matching_mut_write() {
        let src = r#"
#[ensures(a.len() == old(a.len()))]
#[ensures(i >= a.len() || a[i] == v)]
#[ensures(i == 0 || i >= a.len() || a[0] == old(a[0]))]
pub fn set_byte(a: &mut [u8], i: usize, v: u8) {
    if i < a.len() { a[i] = v; }
}
#[ensures(a.len() == old(a.len()))]
#[ensures(i >= a.len() || a[i] == v)]
pub fn set_byte_early(a: &mut [u8], i: usize, v: u8) {
    if i >= a.len() { return; }
    a[i] = v;
}
#[ensures(|ok| ok == (i < a.len()))]
#[ensures(a.len() == old(a.len()))]
#[ensures(i >= a.len() || a[i] == v)]
pub fn try_set_byte(a: &mut [u8], i: usize, v: u8) -> bool {
    if i < a.len() { a[i] = v; true } else { false }
}
"#;
        let prog = parse_prog(src);
        let report = contracts::verify("slice-mut", &prog, &[]);
        let stripped = contracts::strip_contract_attrs(src).unwrap();
        let result = elide_proved_checks(&stripped, &prog, &report, true);
        assert_eq!(result.elided_fns, ["set_byte", "set_byte_early", "try_set_byte"], "{:?}", report.results);
        assert_eq!(result.source.matches("get_unchecked_mut").count(), 3, "{}", result.source);
        for bad in [
            "fn f(a: &mut [u8], i: usize, v: u8) { if i > a.len() { return; } a[i] = v; }",
            "fn f(a: &mut [u8], i: usize, v: u8) { if i < a.len() { let a: &mut [u8] = &mut []; a[i] = v; } }",
            "fn f(a: &mut [u8], i: usize, v: u8) { if i < a.len() { let i = 9; a[i] = v; } }",
            "fn f(a: &mut [u8], b: &mut [u8], i: usize, v: u8) { if i < b.len() { a[i] = v; } }",
        ] {
            let prog = parse_prog(&format!("#[ensures(a.len() == old(a.len()))] {bad}"));
            assert!(projection(bad, "f", &prog, true).is_none(), "{bad}");
        }
        run_rewritten("slice_mut_writes", result.source, r#"
fn main() {
    for n in 0..=4 {
        let base = vec![10u8, 20, 30, 40][..n].to_vec();
        for i in [0, 1, 2, 3, 4, usize::MAX] {
            let mut expected = base.clone();
            if i < expected.len() { expected[i] = 99; }
            let mut a = base.clone();
            set_byte(&mut a, i, 99);
            assert_eq!(a.len(), base.len());
            assert_eq!(a, expected);
            let mut b = base.clone();
            set_byte_early(&mut b, i, 99);
            assert_eq!(b, expected);
            let mut c = base.clone();
            assert_eq!(try_set_byte(&mut c, i, 99), i < base.len());
            assert_eq!(c, expected);
        }
    }
}
"#);
    }

    #[test]
    fn a_function_verdict_does_not_license_unrelated_slice_reads() {
        let src = "#[ensures(|r| i >= a.len() || r == a[i])] fn f(a: &[u8], i: usize) -> u8 { if i >= a.len() { return 0; } a[i] }";
        let prog = parse_prog(src);
        let report = contracts::verify("closed", &prog, &[]);
        assert!(report.proved.contains("f"));
        let stripped = contracts::strip_contract_attrs(src).unwrap();
        for changed in [
            stripped.replace("i >=", "i >"),
            stripped.replace("a[i]", "let a: &[u8] = &[]; a[i]"),
            stripped.replace("a[i]", "let i = a.len(); a[i]"),
            stripped.replace("a[i]", "consume!(a[i])"),
            format!("#![forbid(unsafe_code)]\n{stripped}"),
        ] {
            for rustc in [false, true] {
                let result = elide_proved_checks(&changed, &prog, &report, rustc);
                assert_eq!(result.source, changed);
                assert_eq!(result.elided_ops, 0);
            }
        }
    }

    fn run_rewritten(name: &str, source: String, main: &str) {
        let file = std::env::temp_dir().join(format!("danger_{name}_{}.rs", std::process::id()));
        let exe = file.with_extension(std::env::consts::EXE_EXTENSION);
        std::fs::write(&file, source + main).unwrap();
        let compiled = std::process::Command::new("rustc")
            .args(["--edition=2021", "-O", "-o"]).arg(&exe).arg(&file).status().unwrap();
        let passed = compiled.success() && std::process::Command::new(&exe).status().unwrap().success();
        let _ = std::fs::remove_file(file);
        let _ = std::fs::remove_file(exe);
        assert!(passed);
    }

    #[test]
    fn unwraps_need_the_right_guard_and_an_effect_free_fallback() {
        for src in [
            "fn f(v: Option<u8>) -> u8 { v.unwrap() }",
            "fn f(v: Option<u8>) -> u8 { if v.is_none() { v.unwrap() } else { 0 } }",
            "fn f(v: Option<u8>) -> u8 { if v.is_some() { other.unwrap() } else { 0 } }",
            "fn f(v: Option<u8>) -> u8 { if v.is_some() { v.unwrap() } else { fail() } }",
            "fn f(v: Option<u8>) -> u8 { if v.is_some() { let v = None; v.unwrap() } else { 0 } }",
            "fn f(v: &Option<u8>) -> u8 { if v.is_some() { v.unwrap() } else { 0 } }",
            "fn f(v: Result<u8, E>) -> u8 { if v.is_ok() { v.unwrap() } else { 0 } }",
            "fn f(v: Result<u8, u8>) -> u8 { if v.is_ok() { 0 } else { v.unwrap() } }",
        ] {
            let prog = parse_prog(&format!("#[ensures(|r| r == 0)]\n{src}"));
            assert!(projection(src, "f", &prog, true).is_none(), "{src}");
        }

        let reader = "fn f(v: Option<u8>) -> u8 { if v.is_some() { v.unwrap() } else { 0 } }";
        let conditional = parse_prog(&format!(
            "#[requires(v.is_some())] #[ensures(|r| r == v.unwrap())] {reader}"
        ));
        assert!(projection(reader, "f", &conditional, true).is_none());
        for prefix in ["type Option<T> = Custom<T>;", "use custom::Option;", "#[cfg(test)]"] {
            let shadowed = format!("{prefix} {reader}");
            assert!(!plain_module(&shadowed, &parse_prog(&shadowed)), "{shadowed}");
        }

        let src = r#"
#[ensures(|r| v.is_none() || r == v.unwrap())]
fn opt(v: Option<u8>) -> u8 { if v.is_none() { 0 } else { v.unwrap() } }
#[ensures(|r| v.is_err() || r == v.unwrap())]
fn res(v: Result<u8, u16>, d: u8) -> u8 { if v.is_ok() { v.unwrap() } else { d } }
#[ensures(|r| r == 0)]
fn bad(v: Result<u8, u16>) -> u8 { v.unwrap() }
"#;
        let prog = parse_prog(src);
        let report = contracts::verify("unwraps", &prog, &[]);
        let stripped = contracts::strip_contract_attrs(src).unwrap();
        let result = elide_proved_checks(&stripped, &prog, &report, true);
        assert_eq!(result.elided_fns, ["opt", "res"], "{:?}", report.results);
        assert_eq!(result.source.matches(".unwrap()").count(), 1);
        assert!(report.results.iter().any(|r|
            r.name == "bad" && matches!(r.verdict, ContractVerdict::Broken { .. })
        ));
        for changed in [
            stripped.replace("v.is_ok()", "v.is_err()"),
            format!("#[cfg(test)]\n{stripped}"),
            format!("use custom::Option;\n{stripped}"),
            format!("type Result<T,E> = Custom<T,E>;\n{stripped}"),
            format!("fn g() {{ custom!(); }}\n{stripped}"),
        ] {
            assert_eq!(elide_proved_checks(&changed, &prog, &report, true).source, changed);
        }
    }

    #[test]
    fn reads_are_safe_for_all_callers_and_keep_the_guard() {
        let src = r#"
#[ensures(|r| r == a[2])]
pub fn third(a: &[u64; 4]) -> u64 { a[2] }

#[ensures(|r| r == a[i % 3])]
pub fn ring(a: &[u64; 4], i: usize) -> u64 { a[i % 3] }

#[ensures(|r| i >= 4 || r == a[i])]
pub fn guarded(a: &[u64; 4], i: usize) -> u64 {
    if i < 4 { a[i] } else { 0 }
}
"#;
        let prog = parse_prog(src);
        let report = contracts::verify("readers", &prog, &[]);
        let stripped = contracts::strip_contract_attrs(src).unwrap();
        let result = elide_proved_checks(&stripped, &prog, &report, true);
        assert_eq!(result.elided_ops, 3, "{result:?} {:?}", report.results);
        assert_eq!(result.source.matches("get_unchecked").count(), 3);
        assert_eq!(result.source.lines().count(), stripped.lines().count());
        assert_eq!(elide_proved_checks(&stripped, &prog, &report, false).source, stripped);
        assert_eq!(elide_proved_checks(&stripped, &prog, &ContractReport::default(), true).source, stripped);

        // A verified name alone never licenses a read in a different body or context.
        for changed in [
            stripped.replace("i % 3", "i % 5"),
            stripped.replace("a[2]", "a[4]"),
            stripped.replace("if i < 4", "if i <= 4"),
            format!("#![forbid(unsafe_code)]\n{stripped}"),
            format!("type usize = MyIndex;\n{stripped}"),
        ] {
            assert_eq!(elide_proved_checks(&changed, &prog, &report, true).source, changed);
        }

        let main = r#"
fn main() {
    let a = [17, 23, 42, 50];
    assert_eq!(third(&a), 42);
    for i in [0, 1, 2, 3, 4, 5, usize::MAX] {
        assert_eq!(ring(&a, i), a[i % 3]);
        assert_eq!(guarded(&a, i), a.get(i).copied().unwrap_or(0));
    }
}
"#;
        run_rewritten("readers", result.source, main);
    }

    #[test]
    fn unchecked_reads_need_a_local_bound_even_with_a_proved_name() {
        for src in [
            "fn f(a: &[u8; 4]) -> u8 { a[4] }",
            "fn f(a: &[u8; 0]) -> u8 { a[0] }",
            "fn f(a: &[u8; 4]) -> u8 { let a = [0u8]; a[1] }",
            "fn f(a: &[u8; 4], i: usize) -> u8 { a[i] }",
            "fn f(a: &[u8; 4], i: usize) -> u8 { a[i % 0] }",
            "fn f(a: &[u8; 4], i: usize) -> u8 { a[i % 5] }",
            "fn f(a: &[u8; 4], i: usize) -> u8 { if i < 5 { a[i] } else { 0 } }",
            "fn f(a: &[u8; 4], i: usize) -> u8 { if i < 4 { a[j] } else { 0 } }",
            "fn f(a: &[u8], i: usize) -> u8 { a[i % 2] }",
            "fn f(a: &[u8; 4], i: MyIndex) -> u8 { a[i % 2] }",
        ] {
            let prog = parse_prog(&format!("#[ensures(|r| r == 0)]\n{src}"));
            assert!(projection(src, "f", &prog, false).is_none(), "{src}");
        }
        let proved = parse_prog("#[ensures(|r| r == a[0])] fn f(a: &[u8; 4]) -> u8 { a[0] }");
        let changed = "unsafe fn f(a: &[u8; 4]) -> u8 { a[0] }";
        assert!(projection(changed, "f", &proved, false).is_none());
        assert!(!plain_module(changed, &proved));
    }

    #[test]
    fn elided_rust_compiles_cleanly_with_rustc() {
        let src = r#"
#[requires(a <= 1000)]
#[requires(b >= 1 && b <= 1000)]
#[ensures(|r| r == a * 2 + b - 1)]
fn calc(a: u64, b: u64) -> u64 {
    let mut acc = a * 2 + b;
    acc -= 1;
    acc
}

#[ensures(|r| r == (x as u16) + 1)]
pub fn bump(x: u8) -> u16 {
    (x as u16) + 1
}
"#;
        let prog = parse_prog(src);
        let report = contracts::verify("compile_test", &prog, &[]);
        assert!(report.proved.contains("calc"), "{:?}", report.results);
        assert!(report.proved.contains("bump"), "{:?}", report.results);

        let stripped = contracts::strip_contract_attrs(src).expect("strip");
        let res = elide_proved_checks(&stripped, &prog, &report, true);
        assert!(res.elided_fns.contains(&"calc".to_owned()));
        assert!(res.elided_fns.contains(&"bump".to_owned()));

        let tmp = std::env::temp_dir().join(format!("danger-elide-test-{}.rs", std::process::id()));
        let rlib = tmp.with_extension("rlib");
        std::fs::write(&tmp, &res.source).expect("write temp rs");
        let status = std::process::Command::new("rustc")
            .args(["--edition=2021", "--crate-type=lib", "-O", "-o"])
            .arg(&rlib)
            .arg(&tmp)
            .status()
            .expect("run rustc");
        let _ = std::fs::remove_file(&tmp);
        let _ = std::fs::remove_file(&rlib);
        assert!(status.success(), "elided Rust must compile cleanly:\n{}", res.source);
    }

    #[test]
    fn emit_proof_facts_v2_binds_mir_sha256_and_skips_unbound() {
        let src = r#"
#[ensures(|r| r == (x as u16) + 1)]
pub fn bump(x: u8) -> u16 {
    (x as u16) + 1
}

#[ensures(|r| r == (x as u16) + 2)]
pub fn other(x: u8) -> u16 {
    (x as u16) + 2
}
"#;
        let prog = parse_prog(src);
        let report = contracts::verify("v2_test", &prog, &[]);
        let digest = "a".repeat(64);
        let mut digests = BTreeMap::new();
        digests.insert("app::bump".to_owned(), digest.clone());
        digests.insert("app::other".to_owned(), "not-a-sha256".to_owned());

        let v2 = emit_proof_facts_v2(&prog, &report, &digests);
        assert!(is_format2_pfacts(&v2), "{v2}");
        assert!(v2.contains(&format!("bind app::bump mir_sha256 {digest}\n")), "{v2}");
        assert!(v2.contains("no_overflow app::bump\n"), "{v2}");
        assert!(!v2.contains("other"), "invalid digest must not be bound: {v2}");

        let v1 = emit_proof_facts(&prog, &report);
        assert!(!is_format2_pfacts(&v1), "{v1}");
        let upgraded = bind_proof_facts_v2(&v1, &digests);
        assert!(is_format2_pfacts(&upgraded), "{upgraded}");
        assert!(upgraded.contains(&format!("bind app::bump mir_sha256 {digest}\n")), "{upgraded}");
        assert!(upgraded.contains("no_overflow app::bump\n"), "{upgraded}");
        assert!(!upgraded.contains("other"), "{upgraded}");
    }
}
