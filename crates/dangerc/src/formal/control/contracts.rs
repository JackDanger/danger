//! Automated SMT-backed per-function functional contracts (`#[requires]`, `#[ensures]`, `#[decreases]`).
//!
//! For each ordinary Rust/Danger `fn` carrying contract attributes, lowers its parameters,
//! preconditions, body, call-site obligations, and postconditions into [`Terms`] via [`Eval`] and
//! discharges them with Z3 (recording every `unsat` query for optional independent second-solver
//! confirmation via `--solver cvc5`).
//!
//! When a contract is proved, callers (both other functions and `.dg` processes) can verify the
//! callee's `#[requires]` at call sites and use its proved `#[ensures]` as a sound modular summary
//! without inlining the callee's body. When a contract fails, a concrete counterexample input (and
//! return value, when applicable) is extracted from the Z3 model.

mod audit;
mod subtyping;
#[cfg(test)]
mod tests;

pub use self::audit::{audit, ContractAudit, ContractAuditStatus};
pub(crate) use self::audit::probe_cheats;

use crate::formal::control::vals::Vals;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

use danger_rt::claims::{Cause, Kind as ClaimKind};

use super::eval::induction::Search;
use super::eval::{ActiveContract, Eval, Function, Kind as SiteKind, State, Ty, Val};
use super::solver::{self, number, Ask, Halt, Meter, Solver, Verdict};
use super::steps::populate_world;
use super::term::{signed, Set, Terms, T};
use crate::ast::{AnttProofRef, ContractClause, FnContract, Program};
use crate::formal::antt::{self, ProofBridgeResult};
use crate::formal::claims::Subject;
use crate::formal::{Arithmetic, Certificate, Engine, Finding, MemoryOrder, ParamScope};
use crate::lexer::render;

/// Work budget per contracted function, in Z3 rlimit units.
const FN_WORK: u64 = 40_000_000;

thread_local! {
    /// Names of functions whose contracts have been proved in the current verification pass,
    /// enabling sound modular summaries during step lowering in `steps::items`.
    static PROVED: RefCell<BTreeSet<String>> = const { RefCell::new(BTreeSet::new()) };
}

/// Runs `f` with `proved` active as the set of functions eligible for modular contract summaries.
pub(super) fn with_proved<R>(proved: &BTreeSet<String>, f: impl FnOnce() -> R) -> R {
    let prev = PROVED.with(|cell| cell.replace(proved.clone()));
    let out = f();
    PROVED.with(|cell| *cell.borrow_mut() = prev);
    out
}

/// The functions whose contracts are proved in the current verification pass.
pub(super) fn proved() -> BTreeSet<String> {
    PROVED.with(|cell| cell.borrow().clone())
}

/// Whether `name` has a proved functional contract in the current verification pass.
pub(super) fn is_proved(name: &str) -> bool {
    PROVED.with(|cell| cell.borrow().contains(name))
}

/// How a contracted function was proved.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContractProofMethod {
    Smt,
    AnTT {
        file: String,
        theorem: String,
        kernel_checked: bool,
    },
}

/// Outcome of verifying a single contracted function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContractVerdict {
    Proved {
        requires: usize,
        ensures: usize,
        decreases: usize,
        vacuous_requires: bool,
        inferred: Vec<(u32, String)>,
        method: ContractProofMethod,
    },
    Broken {
        kind: &'static str,
        line: u32,
        reason: String,
        counterexample: String,
    },
    Undecided {
        reason: String,
        cause: Option<Cause>,
    },
}

/// Structured result for one contracted function.
#[derive(Debug, Clone)]
pub struct FnContractResult {
    pub name: String,
    pub line: u32,
    pub verdict: ContractVerdict,
}

/// Combined result of verifying all contracted functions in a program.
#[derive(Debug, Default)]
pub struct ContractReport {
    pub proved: BTreeSet<String>,
    pub results: Vec<FnContractResult>,
    pub findings: Vec<Finding>,
}

/// Verifies every `fn` in `program` carrying `#[requires]`, `#[ensures]`, `#[decreases]`,
/// or `#[antt_proof]`.
pub fn verify(module: &str, program: &Program, selected: &[String]) -> ContractReport {
    verify_at(module, Path::new(""), program, selected)
}

/// Verifies every contracted `fn` in `program`, resolving relative `#[antt_proof("...")]` paths
/// against `source_path`.
pub fn verify_at(
    module: &str,
    source_path: &Path,
    program: &Program,
    selected: &[String],
) -> ContractReport {
    let mut report = ContractReport::default();
    let verified_traits = if subtyping::present(program) {
        subtyping::check(module, program, selected, &mut report)
    } else {
        subtyping::VerifiedTraits::default()
    };
    let contracted: Vec<(String, u32)> = ordered_contracted_fns(program);
    if contracted.is_empty() {
        return report;
    }

    let guard = Instant::now() + solver::hang_guard();
    let mut z3 = match Solver::start(guard) {
        Ok(z3) => Some(z3),
        Err(halt) => {
            let reason = halt.to_string();
            for (name, line) in contracted {
                if let Some(proof_ref) = fn_antt_proof(program, &name) {
                    let contract = fn_contract(program, &name);
                    let verdict = verify_antt_fallback(source_path, &contract, &proof_ref);
                    record_verdict(&mut report, module, program, selected, name, line, verdict);
                    continue;
                }
                let id = claim_id(&name);
                report.findings.push(
                    Finding::warn(module, "contract", Some(line), format!("contract `{name}` is undecided: {reason}"))
                        .about(Subject {
                            kind: ClaimKind::Contract,
                            id,
                            reason: reason.clone(),
                            stuck: None,
                            elsewhere: false,
                            run: None,
                            movers: Vec::new(),
                            taken: false,
                            declined: true,
                            cause: None,
                            trace: None,
                            next: "ensure Z3 is available (`danger doctor`)".into(),
                        }),
                );
                report.results.push(FnContractResult {
                    name,
                    line,
                    verdict: ContractVerdict::Undecided { reason: reason.clone(), cause: None },
                });
            }
            return report;
        }
    };

    for (name, line) in contracted {
        let verdict = solver::labelled(&format!("contract-{name}"), || {
            verify_one(
                source_path,
                program,
                selected,
                &name,
                line,
                &report.proved,
                &verified_traits,
                z3.as_mut().expect("z3 started"),
                guard,
            )
        });
        record_verdict(&mut report, module, program, selected, name, line, verdict);
    }

    report
}

fn record_verdict(
    report: &mut ContractReport,
    module: &str,
    program: &Program,
    selected: &[String],
    name: String,
    line: u32,
    verdict: ContractVerdict,
) {
    let id = claim_id(&name);
    match &verdict {
        ContractVerdict::Proved { requires, ensures, decreases, vacuous_requires, inferred, method } => {
            report.proved.insert(name.clone());
            let mut clauses = Vec::new();
            if *requires > 0 {
                clauses.push(format!("{requires} requires"));
            }
            if *ensures > 0 {
                clauses.push(format!("{ensures} ensures"));
            }
            if *decreases > 0 {
                clauses.push(format!("{decreases} decreases"));
            }
            clauses.extend(inferred.iter().map(|(line, fact)| format!("inferred {fact} at line {line}")));
            let summary = if clauses.is_empty() {
                "0 clauses".to_owned()
            } else {
                clauses.join(", ")
            };
            let msg = match method {
                ContractProofMethod::Smt => {
                    format!("contract `{name}`: proved for all inputs ({summary})")
                }
                ContractProofMethod::AnTT { file, theorem, kernel_checked } => {
                    let badge = if *kernel_checked {
                        "proved via AnTT (0 axioms, 0 holes, kernel-checked)"
                    } else {
                        "proved via AnTT (0 axioms, 0 holes)"
                    };
                    format!("contract `{name}`: {badge} [`{file}::{theorem}`] ({summary})")
                }
            };
            report.findings.push(Finding {
                module: module.to_owned(),
                analysis: "contract",
                severity: crate::formal::Severity::Pass,
                line: Some(line),
                message: msg,
                certificate: Some(Certificate {
                    kind: ClaimKind::Contract,
                    invariant: id,
                    engine: Engine::Control,
                    variants: selected.to_vec(),
                    params: program.params.iter().map(|p| (p.name.clone(), ParamScope::Every)).collect(),
                    assumptions: Vec::new(),
                    bounds: Vec::new(),
                    order: MemoryOrder::SequentiallyConsistent,
                    arithmetic: Arithmetic::Wraps,
                    outlives_panics: true,
                    given: Vec::new(),
                }),
                subject: None,
            });
            if *vacuous_requires {
                report.findings.push(Finding::warn(
                    module,
                    "contract",
                    Some(line),
                    format!("contract `{name}`: `#[requires]` preconditions are unsatisfiable (vacuously true for all inputs)"),
                ));
            }
        }
        ContractVerdict::Broken { kind, line: fail_line, reason, counterexample } => {
            let full_msg = format!("contract `{name}` broken ({kind} at line {fail_line}): {reason}; counterexample: {counterexample}");
            report.findings.push(
                Finding::error(module, "contract", Some(*fail_line), full_msg).about(Subject {
                    kind: ClaimKind::Contract,
                    id,
                    reason: format!("{reason} (counterexample: {counterexample})"),
                    stuck: None,
                    elsewhere: false,
                    run: None,
                    movers: Vec::new(),
                    taken: true,
                    declined: false,
                    cause: None,
                    trace: Some(counterexample.clone()),
                    next: format!("fix `{name}` or strengthen its `#[requires]` preconditions"),
                }),
            );
        }
        ContractVerdict::Undecided { reason, cause } => {
            report.findings.push(
                Finding::warn(module, "contract", Some(line), format!("contract `{name}` is undecided: {reason}")).about(Subject {
                    kind: ClaimKind::Contract,
                    id,
                    reason: reason.clone(),
                    stuck: None,
                    elsewhere: false,
                    run: None,
                    movers: Vec::new(),
                    taken: false,
                    declined: true,
                    cause: *cause,
                    trace: None,
                    next: format!("simplify `{name}`, add helper contracts, or attach `#[antt_proof(\"path/to/File.antt::theorem\")]`"),
                }),
            );
        }
    }
    report.results.push(FnContractResult { name, line, verdict });
}

pub(super) fn inherent_impl_fns(program: &Program) -> Vec<(String, u32, crate::ast::RustItem)> {
    let mut out = Vec::new();
    for item in &program.rust_items {
        if item.attrs.windows(4).any(|w| w[0].is("cfg") && w[1].is("(") && w[2].is("test") && w[3].is(")"))
            || item.only == Some(crate::ast::Only::Native)
        {
            continue;
        }
        let Some((ty, open, close)) = super::steps::inherent_impl_ty(item) else {
            continue;
        };
        let Ok(parsed) = crate::parser::parse_linked(item.body[open + 1..close].to_vec()) else {
            continue;
        };
        for m in parsed.rust_items {
            if m.attrs.windows(4).any(|w| w[0].is("cfg") && w[1].is("(") && w[2].is("test") && w[3].is(")"))
                || m.only == Some(crate::ast::Only::Native)
                || m.keyword != "fn"
                || m.contract.is_empty()
            {
                continue;
            }
            let Some(method_name) = m.name.as_deref() else { continue };
            let line = m.body.first().map_or(1, |t| t.line);
            out.push((format!("{ty}::{method_name}"), line, m));
        }
    }
    out
}

pub(super) fn find_contracted_item(program: &Program, name: &str) -> Option<crate::ast::RustItem> {
    if let Some(item) = program
        .rust_items
        .iter()
        .find(|i| i.keyword == "fn" && i.name.as_deref() == Some(name))
    {
        return Some(item.clone());
    }
    inherent_impl_fns(program)
        .into_iter()
        .find(|(qname, _, _)| qname == name)
        .map(|(_, _, item)| item)
}

fn fn_contract(program: &Program, name: &str) -> FnContract {
    find_contracted_item(program, name)
        .map(|i| i.contract)
        .expect("contracted fn exists")
}

fn fn_antt_proof(program: &Program, name: &str) -> Option<AnttProofRef> {
    find_contracted_item(program, name).and_then(|i| i.contract.antt_proof)
}

fn verify_antt_fallback(
    source_path: &Path,
    contract: &FnContract,
    proof_ref: &AnttProofRef,
) -> ContractVerdict {
    match antt::verify_contract_proof(source_path, &proof_ref.path, &proof_ref.theorem) {
        ProofBridgeResult::Verified { kernel_checked, file, theorem } => ContractVerdict::Proved {
            requires: contract.requires.len(),
            ensures: contract.ensures.len(),
            decreases: contract.decreases.len(),
            vacuous_requires: false,
            inferred: Vec::new(),
            method: ContractProofMethod::AnTT {
                file: file.display().to_string(),
                theorem,
                kernel_checked,
            },
        },
        ProofBridgeResult::Rejected { reason } => ContractVerdict::Broken {
            kind: "antt_proof",
            line: proof_ref.line,
            reason,
            counterexample: format!("{}::{}", proof_ref.path, proof_ref.theorem),
        },
    }
}

pub fn claim_id(fn_name: &str) -> String {
    format!("contract::{fn_name}")
}

/// Orders contracted functions so callees appear before callers where acyclic, preserving
/// declaration order otherwise.
fn ordered_contracted_fns(program: &Program) -> Vec<(String, u32)> {
    let mut entries: Vec<(String, u32, String, Vec<crate::lexer::Token>)> = Vec::new();
    for item in program.contracted_fns() {
        let Some(name) = item.name.clone() else { continue };
        let line = item.body.first().map_or(1, |t| t.line);
        entries.push((name.clone(), line, name, item.body.clone()));
    }
    for (qname, line, item) in inherent_impl_fns(program) {
        let short = qname.rsplit("::").next().unwrap_or(&qname).to_owned();
        entries.push((qname, line, short, item.body));
    }
    let names: Vec<(String, String)> = entries.iter().map(|(q, _, s, _)| (q.clone(), s.clone())).collect();
    let mut fns: Vec<(String, u32, BTreeSet<String>)> = Vec::with_capacity(entries.len());
    for (qname, line, _, body) in entries {
        let mut deps = BTreeSet::new();
        for tok in &body {
            for (other_q, other_short) in &names {
                if *other_q != qname && tok.text == *other_short {
                    deps.insert(other_q.clone());
                }
            }
        }
        fns.push((qname, line, deps));
    }
    let mut out = Vec::with_capacity(fns.len());
    let mut placed = BTreeSet::new();
    while out.len() < fns.len() {
        let next = fns
            .iter()
            .position(|(n, _, deps)| !placed.contains(n) && deps.iter().all(|d| placed.contains(d)))
            .or_else(|| fns.iter().position(|(n, _, _)| !placed.contains(n)));
        let Some(idx) = next else { break };
        let (name, line, _) = &fns[idx];
        placed.insert(name.clone());
        out.push((name.clone(), *line));
    }
    out
}

/// Scalar leaf terms to query from Z3 for concrete counterexample extraction.
#[derive(Clone)]
struct Leaf {
    label: String,
    term: T,
    kind: LeafKind,
}

#[derive(Clone, Copy)]
enum LeafKind {
    Bool,
    Int { width: u32, signed: bool },
}

fn collect_leaves(label: &str, val: &Val, terms: &Terms, out: &mut Vec<Leaf>) {
    match val {
        Val::Bool(t) => out.push(Leaf { label: label.to_owned(), term: *t, kind: LeafKind::Bool }),
        Val::Int { signed, t } => out.push(Leaf {
            label: label.to_owned(),
            term: *t,
            kind: LeafKind::Int { width: terms.width(*t), signed: *signed },
        }),
        Val::Slice { len, .. } => out.push(Leaf {
            label: format!("{label}.len()"), term: *len,
            kind: LeafKind::Int { width: 64, signed: false },
        }),
        Val::Array(parts) => {
            for (i, p) in parts.iter().enumerate() {
                collect_leaves(&format!("{label}[{i}]"), p, terms, out);
            }
        }
        Val::Tuple(parts) => {
            for (i, p) in parts.iter().enumerate() {
                collect_leaves(&format!("{label}.{i}"), p, terms, out);
            }
        }
        Val::Struct(_, fields) => {
            for (k, v) in fields {
                collect_leaves(&format!("{label}.{k}"), v, terms, out);
            }
        }
        Val::Option { some, inner } => {
            out.push(Leaf { label: format!("{label}.is_some"), term: *some, kind: LeafKind::Bool });
            collect_leaves(&format!("{label}.Some"), inner, terms, out);
        }
        Val::Result { ok, good, bad } => {
            out.push(Leaf { label: format!("{label}.is_ok"), term: *ok, kind: LeafKind::Bool });
            collect_leaves(&format!("{label}.Ok"), good, terms, out);
            collect_leaves(&format!("{label}.Err"), bad, terms, out);
        }
        _ => {}
    }
}

fn format_leaf_value(kind: LeafKind, raw: &str) -> String {
    match kind {
        LeafKind::Bool => raw.trim().to_owned(),
        LeafKind::Int { width, signed: is_signed } => match number(raw) {
            Some(v) if is_signed => signed(width, v).to_string(),
            Some(v) => v.to_string(),
            None => raw.trim().to_owned(),
        },
    }
}

fn extract_counterexample(
    z3: &mut Solver,
    terms: &Terms,
    param_leaves: &[Leaf],
    extra_leaves: &[Leaf],
    post_leaves: &[Leaf],
    ret_leaves: Option<&[Leaf]>,
) -> String {
    let mut query_terms: Vec<String> = param_leaves
        .iter()
        .chain(extra_leaves)
        .chain(post_leaves)
        .map(|l| terms.text(l.term))
        .collect();
    if let Some(ret) = ret_leaves {
        query_terms.extend(ret.iter().map(|l| terms.text(l.term)));
    }
    if query_terms.is_empty() {
        return "()".to_owned();
    }
    let Ok(vals) = z3.values(&query_terms) else {
        return "<model unavailable>".to_owned();
    };
    let mut offset = 0;
    let mut input_parts = Vec::new();
    for (leaf, raw) in param_leaves.iter().chain(extra_leaves).zip(vals.iter()) {
        input_parts.push(format!("{} = {}", leaf.label, format_leaf_value(leaf.kind, raw)));
        offset += 1;
    }
    let mut out = if input_parts.is_empty() {
        "()".to_owned()
    } else {
        input_parts.join(", ")
    };
    if !post_leaves.is_empty() {
        let post_vals = &vals[offset..offset + post_leaves.len()];
        offset += post_leaves.len();
        let post_parts: Vec<String> = post_leaves
            .iter()
            .zip(post_vals.iter())
            .map(|(leaf, raw)| format!("{} = {}", leaf.label, format_leaf_value(leaf.kind, raw)))
            .collect();
        out.push_str(&format!(" => after: {}", post_parts.join(", ")));
    }
    if let Some(ret) = ret_leaves {
        if !ret.is_empty() {
            let ret_vals = &vals[offset..];
            let ret_parts: Vec<String> = ret
                .iter()
                .zip(ret_vals.iter())
                .map(|(leaf, raw)| {
                    if ret.len() == 1 && leaf.label == "result" {
                        format_leaf_value(leaf.kind, raw)
                    } else {
                        format!("{} = {}", leaf.label, format_leaf_value(leaf.kind, raw))
                    }
                })
                .collect();
            out.push_str(&format!(" => returns {}", ret_parts.join(", ")));
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn verify_one(
    source_path: &Path,
    program: &Program,
    selected: &[String],
    name: &str,
    fn_line: u32,
    proved: &BTreeSet<String>,
    verified_traits: &subtyping::VerifiedTraits,
    z3: &mut Solver,
    guard: Instant,
) -> ContractVerdict {
    let mut terms = Terms::default();
    let mut world = populate_world(program, selected, proved, &mut terms);
    world.trait_methods = verified_traits.trait_methods.clone();
    world.impl_methods = verified_traits.impl_methods.clone();
    for (tname, fields) in &verified_traits.trait_fields {
        world.structs.insert(format!("__trait::{tname}"), fields.clone());
    }
    let smt_verdict = match world.functions.get(name).cloned() {
        Some(mut f) => {
            if !f.type_params.is_empty() {
                let mut resolved = BTreeMap::new();
                for (tp, raw_bound) in &f.type_params {
                    let clean = raw_bound.strip_prefix("crate::").or_else(|| raw_bound.strip_prefix("self::")).unwrap_or(raw_bound);
                    let canon = if verified_traits.trait_fields.contains_key(clean) {
                        clean.to_owned()
                    } else if let Some(a) = verified_traits.aliases.get(clean) {
                        a.clone()
                    } else {
                        return ContractVerdict::Undecided {
                            reason: format!("trait `{raw_bound}` has no verified contract summary"),
                            cause: None,
                        };
                    };
                    resolved.insert(tp.clone(), canon);
                }
                for (_, _, ty) in &mut f.params {
                    if let Ty::Struct(s) = ty {
                        if let Some(raw_bound) = s.strip_prefix("__trait::") {
                            let clean = raw_bound.strip_prefix("crate::").or_else(|| raw_bound.strip_prefix("self::")).unwrap_or(raw_bound);
                            let canon = if verified_traits.trait_fields.contains_key(clean) {
                                clean.to_owned()
                            } else if let Some(a) = verified_traits.aliases.get(clean) {
                                a.clone()
                            } else {
                                clean.to_owned()
                            };
                            *s = format!("__trait::{canon}");
                        }
                    }
                }
                f.type_params = resolved;
            }
            verify_fn(&world, &f, name, fn_line, &mut terms, z3, guard)
        }
        None => ContractVerdict::Undecided {
            reason: format!("function `{name}` uses unsupported signature syntax (e.g. generics)"),
            cause: None,
        },
    };
    if matches!(smt_verdict, ContractVerdict::Undecided { .. }) {
        if let Some(proof_ref) = fn_antt_proof(program, name) {
            let contract = fn_contract(program, name);
            return verify_antt_fallback(source_path, &contract, &proof_ref);
        }
    }
    smt_verdict
}

fn verify_fn(
    world: &super::eval::World,
    f: &Function,
    name: &str,
    fn_line: u32,
    terms: &mut Terms,
    z3: &mut Solver,
    guard: Instant,
) -> ContractVerdict {
    // Houdini: regenerate the VCs after each refuted candidate. This removes
    // the candidate from *every* hypothesis, even at subsequent loops, before
    // trusting any proof. All rounds share the function's original budget.
    let meter = Meter::new(solver::scale(FN_WORK), guard);
    let mut search = Search::default();
    for _ in 0..=8 {
        search.selected.clear();
        search.relations.clear();
        let old = search.rejected.len();
        let mut verdict = verify_attempt(world, f, name, fn_line, terms, z3, &meter, Some(&mut search));
        if matches!(verdict, ContractVerdict::Proved { .. }) {
            // Houdini also retains true but unnecessary relations. Try a
            // bounded deletion pass under the same meter. Keep a deletion only
            // after reproving the whole function with precisely the other facts.
            for fact in search.relations.into_iter().take(4) {
                let mut trial = Search { rejected: search.rejected.clone(), ..Search::default() };
                trial.rejected.insert(fact.clone());
                let smaller = verify_attempt(world, f, name, fn_line, terms, z3, &meter, Some(&mut trial));
                if matches!(smaller, ContractVerdict::Proved { .. })
                    && trial.selected.iter().eq(search.selected.iter().filter(|id| **id != fact))
                {
                    search.rejected = trial.rejected;
                    search.selected = trial.selected;
                    verdict = smaller;
                }
            }
            return verdict;
        }
        if search.selected.is_empty() {
            return verdict;
        }
        if search.rejected.len() == old {
            break;
        }
    }
    // A witness against an inferred loop head may be unreachable. Use
    // ordinary unrolling to distinguish a real bug from a weak invariant.
    verify_attempt(world, f, name, fn_line, terms, z3, &meter, None)
}

#[allow(clippy::too_many_arguments)]
fn verify_attempt(
    world: &super::eval::World,
    f: &Function,
    name: &str,
    fn_line: u32,
    terms: &mut Terms,
    z3: &mut Solver,
    meter: &Meter,
    search: Option<&mut Search>,
) -> ContractVerdict {
    let mut fresh_names = BTreeSet::new();
    for (fname, fline) in &f.contract.fresh {
        let Some((_, _, ty)) = f.params.iter().find(|(p, _, _)| p == fname) else {
            return ContractVerdict::Broken {
                kind: "fresh_handle",
                line: *fline,
                reason: format!("`#[opaque({fname})]` must name a parameter of `{name}`"),
                counterexample: fname.clone(),
            };
        };
        let is_handle = matches!(ty, Ty::Int(..)) || matches!(ty, Ty::Option(inner) if matches!(**inner, Ty::Int(..)));
        if !is_handle {
            return ContractVerdict::Broken {
                kind: "fresh_handle",
                line: *fline,
                reason: format!("`#[opaque({fname})]` must name an integer handle parameter"),
                counterexample: fname.clone(),
            };
        }
        fresh_names.insert(fname.clone());
    }
    let mut eval = Eval::new(world, terms, State::default());
    eval.type_params = f.type_params.clone();
    let mut param_scope = Vals::new();
    let mut param_leaves = Vec::new();
    for (param_name, _by_ref, ty) in &f.params {
        if matches!(ty, Ty::Unknown(_)) {
            return ContractVerdict::Undecided {
                reason: format!("parameter `{param_name}` has an unsupported type"),
                cause: None,
            };
        }
        let val = eval.fresh(ty, param_name);
        if fresh_names.contains(param_name) {
            match &val {
                Val::Int { t, .. } => {
                    eval.fresh_handles.insert(*t, param_name.clone());
                }
                Val::Option { inner, .. } => {
                    if let Val::Int { t, .. } = **inner {
                        eval.fresh_handles.insert(t, param_name.clone());
                    }
                }
                _ => {}
            }
        }
        collect_leaves(param_name, &val, eval.terms, &mut param_leaves);
        param_scope.insert(param_name.clone(), val);
    }

    // 1. Evaluate `#[requires]` clauses in parameter scope.
    let mut req_terms = Vec::new();
    for req in &f.contract.requires {
        match eval.eval_clause_bool(&req.expr, param_scope.clone(), req.line) {
            Ok(t) => req_terms.push(t),
            Err(why) => return ContractVerdict::Undecided { reason: format!("line {}: {}", why.line, why.what), cause: None },
        }
    }
    let pre = if req_terms.is_empty() {
        eval.terms.bool(true)
    } else {
        eval.terms.and(&req_terms)
    };
    // Clear sites from evaluating `requires` itself; we evaluate the body under `pre`.
    let req_sites = std::mem::take(&mut eval.sites);

    // 2. Evaluate `#[decreases]` entry measures (if any) before running the body.
    let mut entry_measures = Vec::new();
    for dec in &f.contract.decreases {
        match eval.eval_clause_val(&dec.expr, param_scope.clone(), dec.line) {
            Ok(val) => entry_measures.push((val, dec.line)),
            Err(why) => return ContractVerdict::Undecided { reason: format!("line {}: {}", why.line, why.what), cause: None },
        }
    }
    if !entry_measures.is_empty() {
        eval.active_contract = Some(ActiveContract {
            name: name.to_owned(),
            entry_measures: entry_measures.clone(),
        });
    } else {
        // Still set active_contract with empty measures so self-recursion without `#[decreases]` is refused.
        eval.active_contract = Some(ActiveContract {
            name: name.to_owned(),
            entry_measures: Vec::new(),
        });
    }

    // 3. Evaluate body under `pre`.
    eval.search = search;
    eval.path.push(pre);
    let (ret_val, exit_scope, final_assumed) = match eval.eval_fn_body(f, param_scope.clone(), fn_line) {
        Ok(v) => v,
        Err(why) => return ContractVerdict::Undecided { reason: format!("line {}: {}", why.line, why.what), cause: None },
    };
    eval.active_contract = None;
    let mut search = eval.search.take();

    let body_sites = std::mem::take(&mut eval.sites);
    let call_obligations = std::mem::take(&mut eval.call_obligations);
    let body_facts = std::mem::take(&mut eval.facts);

    let mut mut_exit_leaves = Vec::new();
    for (param_name, by_ref, _) in &f.params {
        if *by_ref {
            if let Some(v) = exit_scope.get(param_name) {
                collect_leaves(&format!("*{param_name}"), v, eval.terms, &mut mut_exit_leaves);
            }
        }
    }

    let mut ret_leaves = Vec::new();
    collect_leaves("result", &ret_val, eval.terms, &mut ret_leaves);

    // 4. Evaluate `#[ensures]` clauses in exit parameter scope + return binder, with `old(...)`
    //    resolving in entry `param_scope`.
    eval.old_scope = Some(param_scope.clone());
    let mut ensures_terms: Vec<(u32, String, T)> = Vec::new();
    for ens in &f.contract.ensures {
        let mut ens_scope = exit_scope.clone();
        ens_scope.insert(ens.ret.clone(), ret_val.clone());
        match eval.eval_clause_bool(&ens.expr, ens_scope, ens.line) {
            Ok(t) => ensures_terms.push((ens.line, render(&ens.expr), t)),
            Err(why) => {
                eval.old_scope = None;
                return ContractVerdict::Undecided { reason: format!("line {}: {}", why.line, why.what), cause: None };
            }
        }
    }
    eval.old_scope = None;
    let ens_sites = std::mem::take(&mut eval.sites);

    // Check if `#[requires]` is vacuously unsatisfiable.
    let vacuous_requires = if !f.contract.requires.is_empty() {
        matches!(
            ask_sat(eval.terms, z3, &[pre], None, &param_leaves, &[], meter),
            Ok(Verdict::Unsat)
        )
    } else {
        false
    };

    // Build base assumptions: `pre` + `body_facts`.
    let mut base_assumptions = vec![pre];
    base_assumptions.extend(body_facts.iter().copied());

    // 5a. Check call-site and loop contract obligations (callee `#[requires]`, recursive/loop
    //     `#[decreases]`, and loop `#[invariant]` entry/preservation).
    for ob in &call_obligations {
        let mut extra_leaves = Vec::new();
        for (label, val) in &ob.extra_leaves {
            collect_leaves(label, val, eval.terms, &mut extra_leaves);
        }
        let mut all_leaves = param_leaves.clone();
        all_leaves.extend(extra_leaves.iter().cloned());
        match ask_sat(eval.terms, z3, &base_assumptions, Some(ob.when), &all_leaves, &ret_leaves, meter) {
            Ok(Verdict::Unsat) => {}
            Ok(Verdict::Sat) => {
                if let (Some(id), Some(search)) = (&ob.candidate, &mut search) {
                    search.rejected.insert(id.clone());
                    return ContractVerdict::Undecided { reason: format!("discarded candidate {} at line {}", id.1, id.0), cause: None };
                }
                let cex = extract_counterexample(z3, eval.terms, &param_leaves, &extra_leaves, &[], None);
                return ContractVerdict::Broken {
                    kind: ob.kind,
                    line: ob.line,
                    reason: ob.detail.clone(),
                    counterexample: cex,
                };
            }
            Ok(Verdict::Unknown) => {
                return ContractVerdict::Undecided {
                    reason: format!("solver gave up on {} (line {})", ob.detail, ob.line),
                    cause: Some(Cause::GaveUp),
                };
            }
            Err(halt) => return ContractVerdict::Undecided {
                cause: matches!(halt, Halt::Work).then_some(Cause::WorkLimit),
                reason: halt.to_string(),
            },
        }
    }

    // 5b. Check body overflow and panic sites (excluding sites already covered by call_obligations).
    let obligation_whens: BTreeSet<T> = call_obligations.iter().map(|o| o.when).collect();
    for site in req_sites.iter().chain(&body_sites).chain(&ens_sites) {
        if !site.kind.ends() || obligation_whens.contains(&site.when) {
            continue;
        }
        let check_when = eval.terms.and(&[pre, site.when]);
        match ask_sat(eval.terms, z3, &base_assumptions, Some(check_when), &param_leaves, &ret_leaves, meter) {
            Ok(Verdict::Unsat) => {}
            Ok(Verdict::Sat) => {
                let cex = extract_counterexample(z3, eval.terms, &param_leaves, &[], &[], None);
                let kind = if site.kind == SiteKind::Overflow { "overflow" } else { "panic" };
                let verb = if site.kind == SiteKind::Overflow { "integer overflow" } else { "panic or assertion failure" };
                return ContractVerdict::Broken {
                    kind,
                    line: site.line,
                    reason: format!("possible {verb} in `{name}` under its `#[requires]` preconditions"),
                    counterexample: cex,
                };
            }
            Ok(Verdict::Unknown) => {
                return ContractVerdict::Undecided {
                    reason: format!("solver gave up checking safety at line {}", site.line),
                    cause: Some(Cause::GaveUp),
                };
            }
            Err(halt) => return ContractVerdict::Undecided {
                cause: matches!(halt, Halt::Work).then_some(Cause::WorkLimit),
                reason: halt.to_string(),
            },
        }
    }

    // 5c. Check every `#[ensures]` postcondition: `pre && final_assumed && body_facts => ens_t`.
    let mut ens_assumptions = base_assumptions;
    if eval.terms.as_bool(final_assumed) != Some(true) {
        ens_assumptions.push(final_assumed);
    }
    let mut post_and_ret_leaves = mut_exit_leaves.clone();
    post_and_ret_leaves.extend(ret_leaves.iter().cloned());
    for (ens_line, ens_text, ens_t) in &ensures_terms {
        let violated = eval.terms.not(*ens_t);
        match ask_sat(eval.terms, z3, &ens_assumptions, Some(violated), &param_leaves, &post_and_ret_leaves, meter) {
            Ok(Verdict::Unsat) => {}
            Ok(Verdict::Sat) => {
                let cex = extract_counterexample(z3, eval.terms, &param_leaves, &[], &mut_exit_leaves, Some(&ret_leaves));
                return ContractVerdict::Broken {
                    kind: "ensures",
                    line: *ens_line,
                    reason: format!("postcondition `{ens_text}` fails"),
                    counterexample: cex,
                };
            }
            Ok(Verdict::Unknown) => {
                return ContractVerdict::Undecided {
                    reason: format!("solver gave up on postcondition `{ens_text}` (line {ens_line})"),
                    cause: Some(Cause::GaveUp),
                };
            }
            Err(halt) => return ContractVerdict::Undecided {
                cause: matches!(halt, Halt::Work).then_some(Cause::WorkLimit),
                reason: halt.to_string(),
            },
        }
    }

    ContractVerdict::Proved {
        requires: f.contract.requires.len(),
        ensures: f.contract.ensures.len(),
        decreases: f.contract.decreases.len(),
        vacuous_requires,
        inferred: search.map(|s| s.selected.clone()).unwrap_or_default(),
        method: ContractProofMethod::Smt,
    }
}

fn ask_sat(
    terms: &Terms,
    z3: &mut Solver,
    assumptions: &[T],
    goal: Option<T>,
    param_leaves: &[Leaf],
    ret_leaves: &[Leaf],
    meter: &Meter,
) -> Result<Verdict, Halt> {
    if let Some(g) = goal {
        if terms.as_bool(g) == Some(false) {
            return Ok(Verdict::Unsat);
        }
    }
    z3.reset()?;
    let mut declared = Set::default();
    let mut script = String::new();
    for leaf in param_leaves.iter().chain(ret_leaves) {
        terms.declare(leaf.term, &mut declared, &mut script);
    }
    for &a in assumptions {
        terms.declare(a, &mut declared, &mut script);
    }
    if let Some(g) = goal {
        terms.declare(g, &mut declared, &mut script);
    }
    for &a in assumptions {
        script.push_str(&format!("(assert {})\n", terms.text(a)));
    }
    if let Some(g) = goal {
        script.push_str(&format!("(assert {})\n", terms.text(g)));
    }
    z3.send(&script)?;
    z3.check_alone(Ask::Full, meter)
}

/// Blanks out `#[requires(...)]`, `#[ensures(...)]`, `#[decreases(...)]`, `#[invariant(...)]`,
/// and `#[antt_proof(...)]`
/// attributes from raw Rust source text while preserving exact line numbers. Returns `None` if no
/// such attributes exist.
pub fn strip_contract_attrs(source: &str) -> Option<String> {
    if !source.contains("requires(")
        && !source.contains("ensures(")
        && !source.contains("decreases(")
        && !source.contains("antt_proof(")
        && !source.contains("invariant(")
    {
        return None;
    }
    let bytes = source.as_bytes();
    let mut out = bytes.to_vec();
    let mut changed = false;
    let mut i = 0;
    while i + 2 < bytes.len() {
        if bytes[i] == b'#' && bytes[i + 1] == b'[' {
            let mut j = i + 2;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            let kw_start = j;
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            let kw = &source[kw_start..j];
            if matches!(kw, "requires" | "ensures" | "decreases" | "invariant" | "antt_proof") {
                // Scan balanced `[ ... ]`.
                let mut depth = 1usize;
                let mut k = i + 2;
                let mut in_str = false;
                while k < bytes.len() && depth > 0 {
                    let b = bytes[k];
                    if b == b'"' && (k == 0 || bytes[k - 1] != b'\\') {
                        in_str = !in_str;
                    } else if !in_str {
                        if b == b'[' {
                            depth += 1;
                        } else if b == b']' {
                            depth -= 1;
                        }
                    }
                    k += 1;
                }
                if depth == 0 {
                    for slot in &mut out[i..k] {
                        if *slot != b'\n' {
                            *slot = b' ';
                        }
                    }
                    changed = true;
                    i = k;
                    continue;
                }
            }
        }
        i += 1;
    }
    changed.then(|| String::from_utf8(out).expect("ASCII whitespace preserves UTF-8"))
}

/// Why a file without contracts gets no answer: nothing of it would have been proved.
pub fn none_in(file: &str) -> String {
    format!("{file} has no function with a contract, so there is nothing to prove. State one with #[requires(..)], #[ensures(..)] or #[decreases(..)]")
}

/// A deterministic SMT-LIB2 proof obligation exported for a contracted function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ContractObligation {
    pub name: String,
    pub smt2: String,
}

/// Counts contracted free functions and inherent `impl` methods in `program`.
pub(crate) fn contracted_fn_count(program: &Program) -> usize {
    ordered_contracted_fns(program).len()
}

fn format_obligation_smt2(terms: &Terms, assumptions: &[T], goal: T) -> String {
    if terms.as_bool(goal) == Some(false) {
        return "(set-logic QF_ABV)\n(assert false)\n(check-sat)\n".to_owned();
    }
    let mut declared = Set::default();
    let mut script = String::from("(set-logic QF_ABV)\n");
    for &a in assumptions {
        terms.declare(a, &mut declared, &mut script);
    }
    terms.declare(goal, &mut declared, &mut script);
    for &a in assumptions {
        script.push_str(&format!("(assert {})\n", terms.text(a)));
    }
    script.push_str(&format!("(assert {})\n(check-sat)\n", terms.text(goal)));
    script
}

/// Exports deterministic SMT-LIB2 (`QF_ABV`) obligations for every contracted function in Rust source text.
pub(crate) fn obligations(source: &str) -> Result<Vec<ContractObligation>, String> {
    let tokens = crate::lexer::lex(source).map_err(|e| e.to_string())?;
    let program = crate::parser::parse(tokens).map_err(|e| e.to_string())?;
    obligations_of_program(&program)
}

/// Exports deterministic SMT-LIB2 (`QF_ABV`) obligations for every contracted function in `program`.
pub(crate) fn obligations_of_program(program: &Program) -> Result<Vec<ContractObligation>, String> {
    if !program.procs.is_empty()
        || !program.invariants.is_empty()
        || !program.transitions.is_empty()
        || !program.properties.is_empty()
        || !program.specs.is_empty()
    {
        return Err("RUP contract certificates support contract-only Rust files without model blocks".into());
    }
    if subtyping::present_traits(program) {
        return Err("RUP contract certificates do not yet support trait contract summaries".into());
    }
    let contracted = ordered_contracted_fns(program);
    if contracted.is_empty() {
        return Err("expected at least one contracted function".into());
    }
    let mut proved = BTreeSet::new();
    let mut out = Vec::new();
    for (name, fn_line) in contracted {
        if fn_antt_proof(program, &name).is_some() {
            return Err(format!("contract `{name}` uses #[antt_proof], which cannot be exported as a RUP certificate"));
        }
        let mut terms = Terms::default();
        let world = populate_world(program, &[], &proved, &mut terms);
        let Some(f) = world.functions.get(&name).cloned() else {
            return Err(format!("function `{name}` uses unsupported signature syntax (e.g. generics)"));
        };
        if !f.type_params.is_empty() {
            return Err(format!("contract `{name}` uses generic trait bounds, which are unsupported for RUP certificates"));
        }
        let start_len = out.len();
        collect_fn_obligations(&world, &f, &name, fn_line, &mut terms, &mut out)?;
        if out.len() == start_len {
            out.push(ContractObligation {
                name: format!("{name}::safe@{fn_line}"),
                smt2: "(set-logic QF_ABV)\n(assert false)\n(check-sat)\n".to_owned(),
            });
        }
        proved.insert(name);
    }
    Ok(out)
}

fn collect_fn_obligations(
    world: &super::eval::World,
    f: &Function,
    name: &str,
    fn_line: u32,
    terms: &mut Terms,
    out: &mut Vec<ContractObligation>,
) -> Result<(), String> {
    let mut fresh_names = BTreeSet::new();
    for (fname, fline) in &f.contract.fresh {
        let Some((_, _, ty)) = f.params.iter().find(|(p, _, _)| p == fname) else {
            return Err(format!("line {fline}: `#[opaque({fname})]` must name a parameter of `{name}`"));
        };
        let is_handle = matches!(ty, Ty::Int(..)) || matches!(ty, Ty::Option(inner) if matches!(**inner, Ty::Int(..)));
        if !is_handle {
            return Err(format!("line {fline}: `#[opaque({fname})]` must name an integer handle parameter"));
        }
        fresh_names.insert(fname.clone());
    }
    let mut eval = Eval::new(world, terms, State::default());
    eval.type_params = f.type_params.clone();
    let mut param_scope = Vals::new();
    for (param_name, _by_ref, ty) in &f.params {
        if matches!(ty, Ty::Unknown(_)) {
            return Err(format!("parameter `{param_name}` in `{name}` has an unsupported type"));
        }
        let val = eval.fresh(ty, param_name);
        if fresh_names.contains(param_name) {
            match &val {
                Val::Int { t, .. } => {
                    eval.fresh_handles.insert(*t, param_name.clone());
                }
                Val::Option { inner, .. } => {
                    if let Val::Int { t, .. } = **inner {
                        eval.fresh_handles.insert(t, param_name.clone());
                    }
                }
                _ => {}
            }
        }
        param_scope.insert(param_name.clone(), val);
    }

    let mut req_terms = Vec::new();
    for req in &f.contract.requires {
        let t = eval.eval_clause_bool(&req.expr, param_scope.clone(), req.line).map_err(|why| format!("line {}: {}", why.line, why.what))?;
        req_terms.push(t);
    }
    let pre = if req_terms.is_empty() {
        eval.terms.bool(true)
    } else {
        eval.terms.and(&req_terms)
    };
    let req_sites = std::mem::take(&mut eval.sites);

    let mut entry_measures = Vec::new();
    for dec in &f.contract.decreases {
        let val = eval.eval_clause_val(&dec.expr, param_scope.clone(), dec.line).map_err(|why| format!("line {}: {}", why.line, why.what))?;
        entry_measures.push((val, dec.line));
    }
    eval.active_contract = Some(ActiveContract {
        name: name.to_owned(),
        entry_measures,
    });

    eval.search = None;
    eval.path.push(pre);
    let (ret_val, exit_scope, final_assumed) = eval.eval_fn_body(f, param_scope.clone(), fn_line).map_err(|why| format!("line {}: {}", why.line, why.what))?;
    eval.active_contract = None;

    let body_sites = std::mem::take(&mut eval.sites);
    let call_obligations = std::mem::take(&mut eval.call_obligations);
    let body_facts = std::mem::take(&mut eval.facts);

    eval.old_scope = Some(param_scope);
    let mut ensures_terms = Vec::new();
    for ens in &f.contract.ensures {
        let mut ens_scope = exit_scope.clone();
        ens_scope.insert(ens.ret.clone(), ret_val.clone());
        let t = eval.eval_clause_bool(&ens.expr, ens_scope, ens.line).map_err(|why| {
            eval.old_scope = None;
            format!("line {}: {}", why.line, why.what)
        })?;
        ensures_terms.push((ens.line, t));
    }
    eval.old_scope = None;
    let ens_sites = std::mem::take(&mut eval.sites);

    let mut base_assumptions = vec![pre];
    base_assumptions.extend(body_facts.iter().copied());

    for (idx, ob) in call_obligations.iter().enumerate() {
        out.push(ContractObligation {
            name: format!("{name}::call[{idx}]@{}::{}", ob.line, ob.kind),
            smt2: format_obligation_smt2(eval.terms, &base_assumptions, ob.when),
        });
    }

    let obligation_whens: BTreeSet<T> = call_obligations.iter().map(|o| o.when).collect();
    let mut site_idx = 0usize;
    for site in req_sites.iter().chain(&body_sites).chain(&ens_sites) {
        if !site.kind.ends() || obligation_whens.contains(&site.when) {
            continue;
        }
        let check_when = eval.terms.and(&[pre, site.when]);
        let kind = if site.kind == SiteKind::Overflow { "overflow" } else { "panic" };
        out.push(ContractObligation {
            name: format!("{name}::{kind}[{site_idx}]@{}", site.line),
            smt2: format_obligation_smt2(eval.terms, &base_assumptions, check_when),
        });
        site_idx += 1;
    }

    let mut ens_assumptions = base_assumptions;
    if eval.terms.as_bool(final_assumed) != Some(true) {
        ens_assumptions.push(final_assumed);
    }
    for (idx, (ens_line, ens_t)) in ensures_terms.iter().enumerate() {
        let violated = eval.terms.not(*ens_t);
        out.push(ContractObligation {
            name: format!("{name}::ensures[{idx}]@{ens_line}"),
            smt2: format_obligation_smt2(eval.terms, &ens_assumptions, violated),
        });
    }
    Ok(())
}

/// Checks if a program has any contracted functions (convenience helper for callers).
pub fn has_contracts(program: &Program) -> bool {
    program.contracted_fns().next().is_some()
        || !inherent_impl_fns(program).is_empty()
        || subtyping::present(program)
}

/// Helper to render a `ContractClause` expression for diagnostics.
#[allow(dead_code)]
pub(crate) fn clause_text(c: &ContractClause) -> String {
    render(&c.expr)
}

