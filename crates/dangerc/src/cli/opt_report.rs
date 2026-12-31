//! `danger opt-report`: proof-guided optimization diagnostic report.
//!
//! Reports for every function in a `.rs` or `.dg` file exactly which runtime checks and
//! LLVM optimization attributes (overflow checks, bounds checks, guarded unwraps,
//! unreachable traps, parameter/return value ranges, loop unroll bounds, pointer
//! `noalias`/`inbounds`, and atomic orderings) are **proved and elided** vs **kept**,
//! together with concrete hints showing what contract, guard, or type change unlocks
//! each remaining optimization.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use crate::ast::{Program, RustItem};
use crate::formal::control::contracts::{
    self, ContractProofMethod, ContractReport, ContractVerdict,
};
use crate::formal::control::elide::{
    self, fn_projection_elision, fn_proof_fact_lines, unproved_callers_of, ProjectionKind,
};
use crate::lexer::{self, Token};
use crate::parser;

const USAGE: &str = "usage: danger opt-report FILE.{rs,dg} [--json] [--brief] [--pfacts FILE] [--strict]";

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct OptSite {
    pub line: u32,
    pub kind: &'static str,
    pub status: &'static str,
    pub detail: String,
    pub provenance: Option<String>,
    pub hint: Option<String>,
}

#[derive(Debug, Clone)]
pub(crate) struct FnOptReport {
    pub name: String,
    pub line: u32,
    pub public: bool,
    pub has_contract: bool,
    pub contract_status: &'static str,
    pub eligible_for_elision: bool,
    pub ineligible_reason: Option<String>,
    pub proof_facts: Vec<String>,
    pub sites: Vec<OptSite>,
}

#[derive(Debug, Clone)]
pub(crate) struct PfactsSummary {
    pub path: String,
    pub format_version: Option<u8>,
    pub bound_targets: usize,
    pub unbound_targets: usize,
    pub fact_count: usize,
    pub warning: Option<String>,
}

#[derive(Debug, Clone)]
pub(crate) struct FileOptReport {
    pub file: String,
    pub outcome: &'static str,
    pub functions: Vec<FnOptReport>,
    pub pfacts: Option<PfactsSummary>,
}

impl FileOptReport {
    pub fn total_elided(&self) -> usize {
        self.functions
            .iter()
            .flat_map(|f| &f.sites)
            .filter(|s| s.status == "elided")
            .count()
    }

    pub fn total_kept(&self) -> usize {
        self.functions
            .iter()
            .flat_map(|f| &f.sites)
            .filter(|s| s.status == "kept")
            .count()
    }

    pub fn proved_fns(&self) -> usize {
        self.functions
            .iter()
            .filter(|f| f.contract_status == "proved")
            .count()
    }

    pub fn contracted_fns(&self) -> usize {
        self.functions.iter().filter(|f| f.has_contract).count()
    }

    pub fn broken_fns(&self) -> usize {
        self.functions
            .iter()
            .filter(|f| f.contract_status == "broken")
            .count()
    }

    pub fn undecided_fns(&self) -> usize {
        self.functions
            .iter()
            .filter(|f| f.contract_status == "undecided")
            .count()
    }
}

pub(crate) fn run(args: &[OsString]) -> Result<ExitCode, String> {
    let mut file: Option<PathBuf> = None;
    let mut json = false;
    let mut brief = false;
    let mut strict = false;
    let mut pfacts_path: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].to_str().ok_or("non-UTF-8 argument")?;
        match arg {
            "--json" => json = true,
            "--brief" => brief = true,
            "--strict" => strict = true,
            "--pfacts" => {
                i += 1;
                let path = args
                    .get(i)
                    .and_then(|s| s.to_str())
                    .ok_or("--pfacts requires a file path")?;
                pfacts_path = Some(PathBuf::from(path));
            }
            s if s.starts_with("--pfacts=") => {
                pfacts_path = Some(PathBuf::from(&s["--pfacts=".len()..]));
            }
            s if s.starts_with('-') => return Err(format!("unknown option `{s}`. {USAGE}")),
            _ => {
                if file.is_some() {
                    return Err(format!("unexpected argument `{arg}`. {USAGE}"));
                }
                file = Some(PathBuf::from(arg));
            }
        }
        i += 1;
    }

    let file = file.ok_or_else(|| USAGE.to_owned())?;
    let report = analyze_file(&file, pfacts_path.as_deref())?;

    if brief {
        println!("{}", format_brief(&report, &file));
    } else if json {
        println!("{}", format_json(&report));
    } else {
        print!("{}", format_human(&report));
    }

    if report.broken_fns() > 0 {
        Ok(ExitCode::from(1))
    } else if report.undecided_fns() > 0 {
        Ok(ExitCode::from(2))
    } else if strict && report.total_kept() > 0 {
        Ok(ExitCode::from(1))
    } else {
        Ok(ExitCode::SUCCESS)
    }
}

pub(crate) fn analyze_file(
    file: &Path,
    pfacts_path: Option<&Path>,
) -> Result<FileOptReport, String> {
    let text = std::fs::read_to_string(file)
        .map_err(|e| format!("cannot read {}: {e}", file.display()))?;
    let tokens = lexer::lex(&text)
        .map_err(|e| format!("{}:{}: {}", file.display(), e.line, e.message))?;
    let program = parser::parse(tokens)
        .map_err(|e| format!("{}:{}: {}", file.display(), e.line, e.message))?;

    let stem = file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");
    let contract_report = contracts::verify_at(stem, file, &program, &[]);
    let pfacts = match pfacts_path {
        Some(path) => Some(inspect_pfacts(path)?),
        None => None,
    };
    Ok(build_report(
        &file.display().to_string(),
        &program,
        &contract_report,
        pfacts,
    ))
}

pub(crate) fn build_report(
    file_display: &str,
    program: &Program,
    contract_report: &ContractReport,
    pfacts: Option<PfactsSummary>,
) -> FileOptReport {
    let eligible = elide::eligible_for_elision(program, contract_report);
    let verdicts: BTreeMap<&str, &ContractVerdict> = contract_report
        .results
        .iter()
        .map(|r| (r.name.as_str(), &r.verdict))
        .collect();

    let mut functions = Vec::new();
    for item in &program.rust_items {
        if item.keyword != "fn" {
            continue;
        }
        let Some(name) = item.name.as_deref() else {
            continue;
        };
        if item
            .attrs
            .windows(4)
            .any(|w| w[0].is("cfg") && w[1].is("(") && w[2].is("test") && w[3].is(")"))
        {
            continue;
        }
        functions.push(analyze_fn(
            name,
            item,
            program,
            contract_report,
            &eligible,
            verdicts.get(name).copied(),
        ));
    }

    let broken = functions
        .iter()
        .filter(|f| f.contract_status == "broken")
        .count();
    let undecided = functions
        .iter()
        .filter(|f| f.contract_status == "undecided")
        .count();
    let outcome = if broken > 0 {
        "broken"
    } else if undecided > 0 {
        "undecided"
    } else {
        "ok"
    };

    FileOptReport {
        file: file_display.to_owned(),
        outcome,
        functions,
        pfacts,
    }
}

fn analyze_fn(
    name: &str,
    item: &RustItem,
    program: &Program,
    contract_report: &ContractReport,
    eligible: &BTreeSet<String>,
    verdict: Option<&ContractVerdict>,
) -> FnOptReport {
    let line = item.body.first().map_or(1, |t| t.line);
    let public = item.body.first().is_some_and(|t| t.is("pub"));
    let has_contract = !item.contract.is_empty();
    let is_eligible = eligible.contains(name);

    let (contract_status, ineligible_reason) = match verdict {
        Some(ContractVerdict::Proved {
            vacuous_requires,
            method,
            ..
        }) => {
            let reason = if is_eligible {
                None
            } else if *vacuous_requires {
                Some("vacuous #[requires] preconditions (unsatisfiable)".into())
            } else if !matches!(method, ContractProofMethod::Smt) {
                Some("proved via external AnTT theorem without SMT elision witness".into())
            } else if public && !item.contract.requires.is_empty() {
                Some(
                    "public function with #[requires]: external callers are unverified".into(),
                )
            } else if !item.contract.requires.is_empty() {
                let callers = unproved_callers_of(program, contract_report, name);
                if callers.is_empty() {
                    Some("private function with unverified call site".into())
                } else {
                    Some(format!(
                        "called by unproved caller(s): {}",
                        callers.join(", ")
                    ))
                }
            } else {
                None
            };
            ("proved", reason)
        }
        Some(ContractVerdict::Broken {
            kind,
            line: fail_line,
            reason,
            ..
        }) => (
            "broken",
            Some(format!("contract broken ({kind} at line {fail_line}): {reason}")),
        ),
        Some(ContractVerdict::Undecided { reason, .. }) => {
            ("undecided", Some(format!("contract undecided: {reason}")))
        }
        None => ("none", Some("no #[requires]/#[ensures] contract".into())),
    };

    let proof_facts = if is_eligible {
        fn_proof_fact_lines(name, item)
    } else {
        Vec::new()
    };

    let mut sites = Vec::new();

    // 1. Inspect function signature parameters for slice/reference/raw-pointer aliasing & inbounds.
    analyze_signature_pointers(&item.body, is_eligible, &mut sites);

    // 2. Inspect emitted proof facts (ranges, pow2, nonzero, loop unroll, unreachable trap).
    if is_eligible {
        for fact in &proof_facts {
            let parts: Vec<&str> = fact.split_whitespace().collect();
            match parts.first().copied() {
                Some("unreachable_trap") => sites.push(OptSite {
                    line,
                    kind: "trap",
                    status: "elided",
                    detail: "panic/abort paths lowered to LLVM `unreachable`".into(),
                    provenance: Some(
                        "SMT contract + proofs/src/ContractElision.antt::elided_matches_checked"
                            .into(),
                    ),
                    hint: None,
                }),
                Some("param_range") if parts.len() == 6 => sites.push(OptSite {
                    line,
                    kind: "range",
                    status: "elided",
                    detail: format!(
                        "param #{} range [{}, {}] ({}) emitted as `llvm.assume`",
                        parts[2], parts[3], parts[4], parts[5]
                    ),
                    provenance: Some("SMT proved #[requires]".into()),
                    hint: None,
                }),
                Some("param_nonzero") if parts.len() == 3 => sites.push(OptSite {
                    line,
                    kind: "range",
                    status: "elided",
                    detail: format!("param #{} non-zero emitted as `llvm.assume`", parts[2]),
                    provenance: Some("SMT proved #[requires]".into()),
                    hint: None,
                }),
                Some("param_pow2") if parts.len() == 3 => sites.push(OptSite {
                    line,
                    kind: "range",
                    status: "elided",
                    detail: format!(
                        "param #{} power-of-two emitted as `llvm.assume` (unlocks mask/shift strength reduction)",
                        parts[2]
                    ),
                    provenance: Some("SMT proved #[requires]".into()),
                    hint: None,
                }),
                Some("ret_range") if parts.len() == 5 => sites.push(OptSite {
                    line,
                    kind: "range",
                    status: "elided",
                    detail: format!(
                        "return range [{}, {}] ({}) emitted as `llvm.assume`",
                        parts[2], parts[3], parts[4]
                    ),
                    provenance: Some("SMT proved #[ensures]".into()),
                    hint: None,
                }),
                Some("loop_bound") if parts.len() == 3 => sites.push(OptSite {
                    line,
                    kind: "loop_unroll",
                    status: "elided",
                    detail: format!(
                        "bounded loop (<= {} trips) eligible for full unrolling",
                        parts[2]
                    ),
                    provenance: Some(
                        "SMT contract + proofs/src/ContractElision.antt::loop_bound_unroll_sound"
                            .into(),
                    ),
                    hint: None,
                }),
                Some("inbounds_proj") => sites.push(OptSite {
                    line,
                    kind: "pointer_attr",
                    status: "elided",
                    detail: "MIR field/element projections proved in-allocation (`gep inbounds`)"
                        .into(),
                    provenance: Some(
                        "SMT contract + proofs/src/PointerAttributes.antt::proj_inbounds_sound"
                            .into(),
                    ),
                    hint: None,
                }),
                Some("param_noalias") if parts.len() == 3 => sites.push(OptSite {
                    line,
                    kind: "pointer_attr",
                    status: "elided",
                    detail: format!(
                        "param #{} proved disjoint (`noalias` on indirect/pointer parameter)",
                        parts[2]
                    ),
                    provenance: Some(
                        "proofs/src/PointerAttributes.antt::disjoint_args_noalias_sound".into(),
                    ),
                    hint: None,
                }),
                _ => {}
            }
        }
    }

    // 3. Inspect body tokens for arithmetic ops, indexing, unwrap/expect, and SeqCst atomics.
    let proj_kind = if is_eligible {
        fn_projection_elision(item)
    } else {
        None
    };
    let overflow_hint = overflow_hint_for(
        name,
        public,
        has_contract,
        contract_status,
        ineligible_reason.as_deref(),
    );

    if let Some(body_start) = find_body_open(&item.body) {
        let body = &item.body[body_start + 1..item.body.len().saturating_sub(1)];
        analyze_body_tokens(
            body,
            is_eligible,
            proj_kind,
            &overflow_hint,
            &mut sites,
        );
    }

    FnOptReport {
        name: name.to_owned(),
        line,
        public,
        has_contract,
        contract_status,
        eligible_for_elision: is_eligible,
        ineligible_reason,
        proof_facts,
        sites,
    }
}

fn overflow_hint_for(
    name: &str,
    public: bool,
    has_contract: bool,
    contract_status: &str,
    reason: Option<&str>,
) -> String {
    if !has_contract {
        return format!(
            "add `#[requires(...)]` / `#[ensures(...)]` on `{name}` so Danger can prove overflow-freedom"
        );
    }
    if contract_status == "broken" {
        return format!(
            "fix `{name}` or strengthen its `#[requires]` preconditions until `danger check --prove` passes"
        );
    }
    if contract_status == "undecided" {
        return format!(
            "simplify `{name}` or add helper invariants / `#[antt_proof(...)]` so the contract proves"
        );
    }
    if public {
        return format!(
            "make `{name}` private (so every caller is verified) or guard/clamp inputs so `{name}` needs no `#[requires]`"
        );
    }
    if let Some(r) = reason {
        if r.starts_with("called by unproved caller") {
            return format!(
                "add and prove contracts on the unproved callers ({r}) so `{name}`'s preconditions are discharged at every call site"
            );
        }
    }
    format!("discharge `{name}`'s preconditions at all call sites to unlock overflow elision")
}

fn find_body_open(tokens: &[Token]) -> Option<usize> {
    let mut paren = 0usize;
    for (idx, tok) in tokens.iter().enumerate() {
        match tok.text.as_str() {
            "(" => paren += 1,
            ")" => paren = paren.saturating_sub(1),
            "{" if paren == 0 => return Some(idx),
            _ => {}
        }
    }
    None
}

fn analyze_signature_pointers(tokens: &[Token], is_eligible: bool, sites: &mut Vec<OptSite>) {
    let Some(open) = tokens.iter().position(|t| t.text == "(") else {
        return;
    };
    let mut depth = 1usize;
    let mut i = open + 1;
    let mut cur: Vec<&Token> = Vec::new();
    let mut params: Vec<Vec<&Token>> = Vec::new();
    while i < tokens.len() && depth > 0 {
        match tokens[i].text.as_str() {
            "(" => {
                depth += 1;
                cur.push(&tokens[i]);
            }
            ")" => {
                depth -= 1;
                if depth == 0 {
                    break;
                }
                cur.push(&tokens[i]);
            }
            "," if depth == 1 => {
                if !cur.is_empty() {
                    params.push(std::mem::take(&mut cur));
                }
            }
            _ => cur.push(&tokens[i]),
        }
        i += 1;
    }
    if !cur.is_empty() {
        params.push(cur);
    }

    for param in params {
        let Some(colon) = param.iter().position(|t| t.text == ":") else {
            continue;
        };
        let p_name = param[..colon].last().map_or("_", |t| t.text.as_str());
        let ty_tokens = &param[colon + 1..];
        let Some(first) = ty_tokens.first() else {
            continue;
        };
        let line = first.line;
        let ty_text: String = ty_tokens.iter().map(|t| t.text.as_str()).collect::<Vec<_>>().join(" ");
        let is_raw_ptr = ty_tokens.first().is_some_and(|t| t.text == "*")
            && ty_tokens
                .get(1)
                .is_some_and(|t| t.text == "const" || t.text == "mut");
        let is_mut_slice = ty_tokens.len() >= 3
            && ty_tokens[0].text == "&"
            && ty_tokens[1].text == "mut"
            && ty_tokens[2].text == "[";
        let is_ref_slice = ty_tokens.len() >= 2
            && ty_tokens[0].text == "&"
            && ty_tokens[1].text == "[";

        if is_mut_slice {
            sites.push(OptSite {
                line,
                kind: "pointer_attr",
                status: "elided",
                detail: format!(
                    "parameter `{p_name}: {ty_text}` lowered with `noalias nonnull noundef` + `inbounds` iterator steps"
                ),
                provenance: Some(
                    "Rust aliasing rules + proofs/src/SplitFirstMutInbounds.antt".into(),
                ),
                hint: None,
            });
        } else if is_ref_slice {
            sites.push(OptSite {
                line,
                kind: "pointer_attr",
                status: "elided",
                detail: format!(
                    "parameter `{p_name}: {ty_text}` lowered with `noalias readonly nonnull noundef` (when Freeze)"
                ),
                provenance: Some("Rust shared-reference Freeze rules (mir-llvm SlicePass)".into()),
                hint: None,
            });
        } else if is_raw_ptr {
            let _ = is_eligible;
            sites.push(OptSite {
                line,
                kind: "pointer_attr",
                status: "kept",
                detail: format!(
                    "raw pointer parameter `{p_name}: {ty_text}` omits `noalias` and `inbounds` (soundness: before-allocation counterexample)"
                ),
                provenance: None,
                hint: Some(format!(
                    "prefer `&[T]`/`&mut [T]` over `{ty_text}`, or attach a format-2 `param_noalias` + `inbounds_proj` proof witness (see docs/proof-track.md)"
                )),
            });
        }
    }
}

fn analyze_body_tokens(
    body: &[Token],
    is_eligible: bool,
    proj_kind: Option<ProjectionKind>,
    overflow_hint: &str,
    sites: &mut Vec<OptSite>,
) {
    let mut i = 0usize;
    while i < body.len() {
        let tok = &body[i];
        let text = tok.text.as_str();

        // Checked arithmetic operators: +, -, *, +=, -=, *=
        // Skip unary `-` and unary `*` (dereference) heuristically by checking previous token.
        if matches!(text, "+" | "-" | "*" | "+=" | "-=" | "*=") {
            let is_binary = if matches!(text, "-" | "*") {
                i > 0
                    && matches!(
                        body[i - 1].text.as_str(),
                        ")" | "]" | _ if is_value_end(&body[i - 1].text)
                    )
            } else {
                true
            };
            // Skip pointer types like `*const` / `*mut` inside casts.
            let is_ptr_type = text == "*"
                && body
                    .get(i + 1)
                    .is_some_and(|t| t.text == "const" || t.text == "mut");
            if is_binary && !is_ptr_type {
                if is_eligible {
                    sites.push(OptSite {
                        line: tok.line,
                        kind: "overflow",
                        status: "elided",
                        detail: format!(
                            "checked `{text}` lowered without overflow trap (`wrapping_*` / LLVM `nsw`/`nuw`)"
                        ),
                        provenance: Some(
                            "SMT contract + proofs/src/ContractElision.antt::elided_matches_checked"
                                .into(),
                        ),
                        hint: None,
                    });
                } else {
                    sites.push(OptSite {
                        line: tok.line,
                        kind: "overflow",
                        status: "kept",
                        detail: format!("checked `{text}` keeps runtime overflow check"),
                        provenance: None,
                        hint: Some(overflow_hint.to_owned()),
                    });
                }
            }
        }

        // Indexing `expr[...]` (distinguish from array literals `[a, b]` and type `[T; N]`):
        if text == "[" && i > 0 && is_index_receiver(&body[i - 1].text) {
            let receiver = &body[i - 1].text;
            if proj_kind == Some(ProjectionKind::Bounds) {
                sites.push(OptSite {
                    line: tok.line,
                    kind: "bounds",
                    status: "elided",
                    detail: format!(
                        "index `{receiver}[..]` lowered to unchecked slice/array access"
                    ),
                    provenance: Some(
                        "SMT contract + proofs/src/ContractElision.antt::{literal_index,guarded_index,remainder_index}"
                            .into(),
                    ),
                    hint: None,
                });
            } else {
                sites.push(OptSite {
                    line: tok.line,
                    kind: "bounds",
                    status: "kept",
                    detail: format!("index `{receiver}[..]` keeps runtime bounds check"),
                    provenance: None,
                    hint: Some(format!(
                        "guard `{receiver}[i]` with `if i < {receiver}.len()` or `i % N` and prove a precondition-free `#[ensures]` (or iterate with `.iter()` / `.iter_mut()`)"
                    )),
                });
            }
        }

        // `.unwrap()` / `.expect(...)`
        if text == "."
            && body
                .get(i + 1)
                .is_some_and(|t| t.text == "unwrap" || t.text == "expect")
            && body.get(i + 2).is_some_and(|t| t.text == "(")
        {
            let method = &body[i + 1].text;
            if proj_kind == Some(ProjectionKind::Unwrap) && method == "unwrap" {
                sites.push(OptSite {
                    line: body[i + 1].line,
                    kind: "unwrap",
                    status: "elided",
                    detail: "guarded `.unwrap()` lowered to panic-free `unwrap_or`".into(),
                    provenance: Some(
                        "SMT contract + proofs/src/ContractElision.antt::guarded_unwrap".into(),
                    ),
                    hint: None,
                });
            } else {
                sites.push(OptSite {
                    line: body[i + 1].line,
                    kind: "unwrap",
                    status: "kept",
                    detail: format!("`.{method}()` keeps panic branch"),
                    provenance: None,
                    hint: Some(
                        "guard with `if x.is_some()` / `match` or `unwrap_or(...)` to eliminate panic branch"
                            .into(),
                    ),
                });
            }
        }

        // `Ordering::SeqCst`
        if text == "SeqCst" {
            sites.push(OptSite {
                line: tok.line,
                kind: "atomic_order",
                status: "kept",
                detail: "`Ordering::SeqCst` emits full memory barrier (`volatile` / `ldar`+`stlr` / `mfence`)".into(),
                provenance: None,
                hint: Some(
                    "verify weak ordering with `danger check --arch arm64` / `danger prove` if `Acquire`/`Release`/`Relaxed` suffices"
                        .into(),
                ),
            });
        }

        i += 1;
    }
}

fn is_value_end(tok: &str) -> bool {
    if matches!(tok, ")" | "]") {
        return true;
    }
    let Some(first) = tok.chars().next() else {
        return false;
    };
    if first.is_ascii_digit() {
        return true;
    }
    if (first.is_ascii_alphabetic() || first == '_')
        && !matches!(
            tok,
            "return"
                | "let"
                | "mut"
                | "if"
                | "else"
                | "while"
                | "for"
                | "in"
                | "match"
                | "as"
                | "ref"
                | "const"
                | "fn"
                | "pub"
                | "unsafe"
        )
    {
        return true;
    }
    false
}

fn is_index_receiver(tok: &str) -> bool {
    if matches!(tok, ")" | "]") {
        return true;
    }
    let Some(first) = tok.chars().next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && !matches!(
            tok,
            "return"
                | "let"
                | "mut"
                | "if"
                | "else"
                | "while"
                | "for"
                | "in"
                | "match"
                | "as"
                | "const"
                | "pub"
                | "fn"
                | "type"
                | "struct"
                | "enum"
                | "impl"
                | "where"
        )
}

pub(crate) fn inspect_pfacts(path: &Path) -> Result<PfactsSummary, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let mut lines = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'));
    let format_version = match lines.next() {
        Some("format 1") => Some(1),
        Some("format 2") => Some(2),
        _ => None,
    };
    let mut targets: BTreeSet<String> = BTreeSet::new();
    let mut bound: BTreeSet<String> = BTreeSet::new();
    let mut fact_count = 0usize;
    for line in lines {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() < 2 {
            continue;
        }
        let target = parts[1].to_owned();
        targets.insert(target.clone());
        if parts[0] == "bind" && parts.len() == 4 && parts[2] == "mir_sha256" {
            bound.insert(target);
        } else {
            fact_count += 1;
        }
    }
    let bound_targets = bound.len();
    let unbound_targets = targets.len().saturating_sub(bound_targets);
    let warning = match format_version {
        Some(1) => Some(
            "format 1 `.pfacts` is a diagnostic summary only; `mir-llvm` refuses unbound format 1 files (upgrade to `format 2` with `bind <fn> mir_sha256 <hex>`)"
                .into(),
        ),
        Some(2) if unbound_targets > 0 => Some(format!(
            "{unbound_targets} target(s) lack a `mir_sha256` binding and will be rejected by `mir-llvm`"
        )),
        None => Some("missing `format 1` or `format 2` header".into()),
        _ => None,
    };
    Ok(PfactsSummary {
        path: path.display().to_string(),
        format_version,
        bound_targets,
        unbound_targets,
        fact_count,
        warning,
    })
}

pub(crate) fn format_human(report: &FileOptReport) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "Optimization Report: {}", report.file);
    let _ = writeln!(
        out,
        "Summary: {} functions ({} contracted, {} proved) | {} elided, {} kept",
        report.functions.len(),
        report.contracted_fns(),
        report.proved_fns(),
        report.total_elided(),
        report.total_kept(),
    );

    if let Some(pf) = &report.pfacts {
        let ver = pf
            .format_version
            .map_or_else(|| "unknown".into(), |v| format!("format {v}"));
        let _ = writeln!(
            out,
            "Proof facts ({}): {ver}, {} facts, {} bound target(s), {} unbound",
            pf.path, pf.fact_count, pf.bound_targets, pf.unbound_targets
        );
        if let Some(warn) = &pf.warning {
            let _ = writeln!(out, "  warning: {warn}");
        }
    }

    for f in &report.functions {
        let elided = f.sites.iter().filter(|s| s.status == "elided").count();
        let kept = f.sites.iter().filter(|s| s.status == "kept").count();
        let vis = if f.public { "pub fn" } else { "fn" };
        let _ = writeln!(
            out,
            "\n{vis} {} (line {}) — contract: {}, eligible: {}, {} elided / {} kept",
            f.name,
            f.line,
            f.contract_status,
            if f.eligible_for_elision { "yes" } else { "no" },
            elided,
            kept
        );
        if let Some(reason) = &f.ineligible_reason {
            let _ = writeln!(out, "  status: {reason}");
        }
        for site in &f.sites {
            let tag = if site.status == "elided" {
                "ELIDED"
            } else {
                "KEPT  "
            };
            let _ = writeln!(
                out,
                "  [{tag}] line {:>4} {:<12} {}",
                site.line, site.kind, site.detail
            );
            if let Some(prov) = &site.provenance {
                let _ = writeln!(out, "           proof: {prov}");
            }
            if let Some(hint) = &site.hint {
                let _ = writeln!(out, "           hint:  {hint}");
            }
        }
    }
    out
}

pub(crate) fn format_json(report: &FileOptReport) -> String {
    let q = super::quoted;
    let mut out = String::new();
    out.push('{');
    let _ = write!(
        out,
        "\"schema\":\"danger-opt-report/v1\",\"file\":{},\"outcome\":{},\"summary\":{{\"functions\":{},\"contracted\":{},\"proved\":{},\"broken\":{},\"undecided\":{},\"elided\":{},\"kept\":{}}}",
        q(&report.file),
        q(report.outcome),
        report.functions.len(),
        report.contracted_fns(),
        report.proved_fns(),
        report.broken_fns(),
        report.undecided_fns(),
        report.total_elided(),
        report.total_kept(),
    );
    if let Some(pf) = &report.pfacts {
        let ver = pf
            .format_version
            .map_or_else(|| "null".into(), |v| v.to_string());
        let warn = pf.warning.as_deref().map_or_else(|| "null".into(), q);
        let _ = write!(
            out,
            ",\"pfacts\":{{\"path\":{},\"format\":{ver},\"facts\":{},\"bound_targets\":{},\"unbound_targets\":{},\"warning\":{warn}}}",
            q(&pf.path),
            pf.fact_count,
            pf.bound_targets,
            pf.unbound_targets,
        );
    }
    out.push_str(",\"functions\":[");
    for (fi, f) in report.functions.iter().enumerate() {
        if fi > 0 {
            out.push(',');
        }
        let reason = f
            .ineligible_reason
            .as_deref()
            .map_or_else(|| "null".into(), q);
        let _ = write!(
            out,
            "{{\"name\":{},\"line\":{},\"public\":{},\"has_contract\":{},\"contract_status\":{},\"eligible_for_elision\":{},\"ineligible_reason\":{reason},\"proof_facts\":[",
            q(&f.name),
            f.line,
            f.public,
            f.has_contract,
            q(f.contract_status),
            f.eligible_for_elision,
        );
        for (pi, pf) in f.proof_facts.iter().enumerate() {
            if pi > 0 {
                out.push(',');
            }
            out.push_str(&q(pf));
        }
        out.push_str("],\"sites\":[");
        for (si, s) in f.sites.iter().enumerate() {
            if si > 0 {
                out.push(',');
            }
            let prov = s.provenance.as_deref().map_or_else(|| "null".into(), q);
            let hint = s.hint.as_deref().map_or_else(|| "null".into(), q);
            let _ = write!(
                out,
                "{{\"line\":{},\"kind\":{},\"status\":{},\"detail\":{},\"provenance\":{prov},\"hint\":{hint}}}",
                s.line,
                q(s.kind),
                q(s.status),
                q(&s.detail),
            );
        }
        out.push_str("]}");
    }
    out.push_str("]}");
    out
}

pub(crate) fn format_brief(report: &FileOptReport, file: &Path) -> String {
    let q = super::quoted;
    let mut hints = Vec::new();
    let mut seen = BTreeSet::new();
    for f in &report.functions {
        for s in &f.sites {
            if s.status == "kept" {
                if let Some(hint) = &s.hint {
                    let key = (f.name.as_str(), s.kind, hint.as_str());
                    if seen.insert(key) {
                        hints.push(format!("{} (line {}, {}): {}", f.name, s.line, s.kind, hint));
                        if hints.len() >= 8 {
                            break;
                        }
                    }
                }
            }
        }
        if hints.len() >= 8 {
            break;
        }
    }
    let full_cmd = format!("danger opt-report {} --json", file.display());
    let mut out = String::new();
    let _ = write!(
        out,
        "{{\"schema\":\"danger-opt-report-brief/v1\",\"outcome\":{},\"file\":{},\"functions\":{},\"proved_fns\":{},\"elided\":{},\"kept\":{},\"top_hints\":[",
        q(report.outcome),
        q(&report.file),
        report.functions.len(),
        report.proved_fns(),
        report.total_elided(),
        report.total_kept(),
    );
    for (i, h) in hints.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&q(h));
    }
    let _ = write!(out, "],\"full\":{}}}", q(&full_cmd));
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write as _;

    fn analyze_src(src: &str) -> FileOptReport {
        let tokens = lexer::lex(src).unwrap();
        let program = parser::parse(tokens).unwrap();
        let contract_report = contracts::verify("test", &program, &[]);
        build_report("test.rs", &program, &contract_report, None)
    }

    #[test]
    fn reports_elided_checks_for_proved_contracted_fn_and_hints_for_uncontracted_fn() {
        let src = r#"
#[ensures(|r| r <= 100)]
fn proved_inc(x: u32) -> u32 {
    if x < 100 { x + 1 } else { 100 }
}

pub fn uncontracted_add(a: u32, b: u32) -> u32 {
    a + b
}

pub fn raw_ptr_sum(p: *const u32, n: usize) -> u32 {
    let mut s = 0u32;
    let mut i = 0usize;
    while i < n {
        s += 1;
        i += 1;
    }
    s
}
"#;
        let report = analyze_src(src);
        assert_eq!(report.outcome, "ok");
        assert_eq!(report.functions.len(), 3);

        let f_inc = report.functions.iter().find(|f| f.name == "proved_inc").unwrap();
        assert_eq!(f_inc.contract_status, "proved");
        assert!(f_inc.eligible_for_elision);
        assert!(
            f_inc
                .sites
                .iter()
                .any(|s| s.kind == "overflow" && s.status == "elided"),
            "expected elided overflow site in proved_inc, got: {:?}",
            f_inc.sites
        );
        assert!(
            f_inc
                .sites
                .iter()
                .any(|s| s.kind == "trap" && s.status == "elided"),
            "expected elided trap site in proved_inc"
        );

        let f_add = report
            .functions
            .iter()
            .find(|f| f.name == "uncontracted_add")
            .unwrap();
        assert_eq!(f_add.contract_status, "none");
        assert!(!f_add.eligible_for_elision);
        assert!(
            f_add
                .sites
                .iter()
                .any(|s| s.kind == "overflow" && s.status == "kept" && s.hint.is_some()),
            "expected kept overflow site with hint in uncontracted_add, got: {:?}",
            f_add.sites
        );

        let f_raw = report
            .functions
            .iter()
            .find(|f| f.name == "raw_ptr_sum")
            .unwrap();
        assert!(
            f_raw
                .sites
                .iter()
                .any(|s| s.kind == "pointer_attr" && s.status == "kept" && s.hint.is_some()),
            "expected kept raw-pointer attribute hint in raw_ptr_sum, got: {:?}",
            f_raw.sites
        );

        // JSON and brief formats must be valid structured text containing expected keys.
        let json = format_json(&report);
        assert!(json.contains("\"schema\":\"danger-opt-report/v1\""));
        assert!(json.contains("\"name\":\"proved_inc\""));
        assert!(json.contains("\"status\":\"elided\""));
        assert!(json.contains("\"status\":\"kept\""));

        let brief = format_brief(&report, Path::new("test.rs"));
        assert!(brief.contains("\"schema\":\"danger-opt-report-brief/v1\""));
        assert!(brief.contains("\"top_hints\":["));
    }

    #[test]
    fn explains_why_public_fn_with_requires_keeps_checks() {
        let src = r#"
#[requires(x < 100)]
#[ensures(|r| r == x + 1)]
pub fn pub_inc(x: u32) -> u32 {
    x + 1
}
"#;
        let report = analyze_src(src);
        assert_eq!(report.outcome, "ok");
        let f = &report.functions[0];
        assert_eq!(f.contract_status, "proved");
        assert!(!f.eligible_for_elision);
        assert!(
            f.ineligible_reason
                .as_deref()
                .is_some_and(|r| r.contains("public function with #[requires]")),
            "unexpected reason: {:?}",
            f.ineligible_reason
        );
        assert!(
            f.sites
                .iter()
                .any(|s| s.kind == "overflow" && s.status == "kept"),
            "expected kept overflow site on pub fn with requires"
        );
    }

    #[test]
    fn reports_elided_bounds_and_slice_pointer_attributes() {
        let src = r#"
#[ensures(|r| r == if i < a.len() { a[i] } else { 0 })]
pub fn safe_get(a: &[u32], i: usize) -> u32 {
    if i < a.len() { a[i] } else { 0 }
}
"#;
        let report = analyze_src(src);
        assert_eq!(report.outcome, "ok");
        let f = &report.functions[0];
        assert!(
            f.sites
                .iter()
                .any(|s| s.kind == "pointer_attr" && s.status == "elided"),
            "expected slice noalias/readonly site: {:?}",
            f.sites
        );
        assert!(
            f.sites
                .iter()
                .any(|s| s.kind == "bounds" && s.status == "elided"),
            "expected bounds elision site: {:?}",
            f.sites
        );
    }

    #[test]
    fn inspects_pfacts_format1_warning_and_format2_bindings() {
        let tmp1 = std::env::temp_dir().join(format!("opt_report_v1_{}.pfacts", std::process::id()));
        let mut f1 = std::fs::File::create(&tmp1).unwrap();
        writeln!(f1, "format 1\nno_overflow foo\n").unwrap();
        let s1 = inspect_pfacts(&tmp1).unwrap();
        assert_eq!(s1.format_version, Some(1));
        assert_eq!(s1.fact_count, 1);
        assert!(s1.warning.as_deref().is_some_and(|w| w.contains("format 1")));
        let _ = std::fs::remove_file(&tmp1);

        let tmp2 = std::env::temp_dir().join(format!("opt_report_v2_{}.pfacts", std::process::id()));
        let mut f2 = std::fs::File::create(&tmp2).unwrap();
        let hex = "0".repeat(64);
        writeln!(f2, "format 2\nbind app::foo mir_sha256 {hex}\nno_overflow app::foo\n").unwrap();
        let s2 = inspect_pfacts(&tmp2).unwrap();
        assert_eq!(s2.format_version, Some(2));
        assert_eq!(s2.bound_targets, 1);
        assert_eq!(s2.unbound_targets, 0);
        assert_eq!(s2.fact_count, 1);
        assert!(s2.warning.is_none());
        let _ = std::fs::remove_file(&tmp2);
    }
}
