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

mod subtyping;

use crate::formal::control::vals::Vals;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

use danger_rt::claims::Kind as ClaimKind;

use super::eval::induction::Search;
use super::eval::{ActiveContract, Eval, Function, Kind as SiteKind, State, Ty, Val};
use super::solver::{self, number, Ask, Halt, Meter, Solver, Verdict};
use super::steps::populate_world;
use super::term::{signed, Set, Terms, T};
use crate::ast::{AnttProofRef, ContractClause, EnsuresClause, FnContract, Program};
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
    if subtyping::present(program) {
        subtyping::check(module, program, selected, &mut report);
    }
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
                    let verdict = verify_antt_fallback(source_path, contract, proof_ref);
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
                            trace: None,
                            next: "ensure Z3 is available (`danger doctor`)".into(),
                        }),
                );
                report.results.push(FnContractResult {
                    name,
                    line,
                    verdict: ContractVerdict::Undecided { reason: reason.clone() },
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
                    trace: Some(counterexample.clone()),
                    next: format!("fix `{name}` or strengthen its `#[requires]` preconditions"),
                }),
            );
        }
        ContractVerdict::Undecided { reason } => {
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
                    trace: None,
                    next: format!("simplify `{name}`, add helper contracts, or attach `#[antt_proof(\"path/to/File.antt::theorem\")]`"),
                }),
            );
        }
    }
    report.results.push(FnContractResult { name, line, verdict });
}

fn fn_contract<'a>(program: &'a Program, name: &str) -> &'a FnContract {
    program
        .rust_items
        .iter()
        .find(|i| i.keyword == "fn" && i.name.as_deref() == Some(name))
        .map(|i| &i.contract)
        .expect("contracted fn exists")
}

fn fn_antt_proof<'a>(program: &'a Program, name: &str) -> Option<&'a AnttProofRef> {
    program
        .rust_items
        .iter()
        .find(|i| i.keyword == "fn" && i.name.as_deref() == Some(name))
        .and_then(|i| i.contract.antt_proof.as_ref())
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
    let mut fns: Vec<(String, u32, BTreeSet<String>)> = Vec::new();
    let names: BTreeSet<String> = program
        .contracted_fns()
        .filter_map(|i| i.name.clone())
        .collect();
    for item in program.contracted_fns() {
        let Some(name) = item.name.clone() else { continue };
        let line = item.body.first().map_or(1, |t| t.line);
        let mut deps = BTreeSet::new();
        for tok in &item.body {
            if tok.text != name && names.contains(&tok.text) {
                deps.insert(tok.text.clone());
            }
        }
        fns.push((name, line, deps));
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
    z3: &mut Solver,
    guard: Instant,
) -> ContractVerdict {
    let mut terms = Terms::default();
    let world = populate_world(program, selected, proved, &mut terms);
    let smt_verdict = match world.functions.get(name) {
        Some(f) => verify_fn(&world, f, name, fn_line, &mut terms, z3, guard),
        None => ContractVerdict::Undecided {
            reason: format!("function `{name}` uses unsupported signature syntax (e.g. generics)"),
        },
    };
    if matches!(smt_verdict, ContractVerdict::Undecided { .. }) {
        if let Some(proof_ref) = fn_antt_proof(program, name) {
            let contract = fn_contract(program, name);
            return verify_antt_fallback(source_path, contract, proof_ref);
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
    let mut eval = Eval::new(world, terms, State::default());
    let mut param_scope = Vals::new();
    let mut param_leaves = Vec::new();
    for (param_name, _by_ref, ty) in &f.params {
        if matches!(ty, Ty::Unknown(_)) {
            return ContractVerdict::Undecided {
                reason: format!("parameter `{param_name}` has an unsupported type"),
            };
        }
        let val = eval.fresh(ty, param_name);
        collect_leaves(param_name, &val, eval.terms, &mut param_leaves);
        param_scope.insert(param_name.clone(), val);
    }

    // 1. Evaluate `#[requires]` clauses in parameter scope.
    let mut req_terms = Vec::new();
    for req in &f.contract.requires {
        match eval.eval_clause_bool(&req.expr, param_scope.clone(), req.line) {
            Ok(t) => req_terms.push(t),
            Err(why) => return ContractVerdict::Undecided { reason: format!("line {}: {}", why.line, why.what) },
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
            Err(why) => return ContractVerdict::Undecided { reason: format!("line {}: {}", why.line, why.what) },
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
        Err(why) => return ContractVerdict::Undecided { reason: format!("line {}: {}", why.line, why.what) },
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
                return ContractVerdict::Undecided { reason: format!("line {}: {}", why.line, why.what) };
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
                    return ContractVerdict::Undecided { reason: format!("discarded candidate {} at line {}", id.1, id.0) };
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
                };
            }
            Err(halt) => return ContractVerdict::Undecided { reason: halt.to_string() },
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
                };
            }
            Err(halt) => return ContractVerdict::Undecided { reason: halt.to_string() },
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
                };
            }
            Err(halt) => return ContractVerdict::Undecided { reason: halt.to_string() },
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

// ---------------------------------------------------------------------------
// Contract Auditing: precondition ablation & tautological postcondition check
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContractAuditStatus {
    LoadBearing,
    Redundant,
    Tautological,
    Undecided,
}

impl ContractAuditStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::LoadBearing => "load_bearing",
            Self::Redundant => "redundant",
            Self::Tautological => "tautological",
            Self::Undecided => "undecided",
        }
    }
}

#[derive(Debug, Clone)]
pub struct ContractAudit {
    pub fn_name: String,
    pub clause_kind: &'static str,
    pub expr: String,
    pub line: u32,
    pub status: ContractAuditStatus,
    pub reason: String,
}

/// Audits every contracted function in `program`:
/// 1. **Precondition ablation**: drops each `#[requires]` clause one at a time from a baseline-proved
///    function and checks if the contract still proves without it (detecting redundant preconditions).
/// 2. **Tautological postcondition check**: checks if an `#[ensures]` clause holds for every possible
///    return value ignoring the function body (detecting trivially weak postconditions).
pub fn audit(program: &Program, selected: &[String]) -> Vec<ContractAudit> {
    let contracted = ordered_contracted_fns(program);
    if contracted.is_empty() {
        return Vec::new();
    }
    let guard = Instant::now() + solver::hang_guard();
    let Ok(mut z3) = Solver::start(guard) else {
        return Vec::new();
    };

    let baseline = verify("audit", program, selected);
    let mut results = Vec::new();

    for (fn_name, fn_line) in contracted {
        if !baseline.proved.contains(&fn_name) {
            continue;
        }
        let Some(item_idx) = program
            .rust_items
            .iter()
            .position(|i| i.keyword == "fn" && i.name.as_deref() == Some(fn_name.as_str()))
        else {
            continue;
        };
        let contract = &program.rust_items[item_idx].contract;

        // 1. Precondition ablation
        for (req_idx, req) in contract.requires.iter().enumerate() {
            let mut ablated = program.clone();
            ablated.rust_items[item_idx].contract.requires.remove(req_idx);
            let expr_text = render(&req.expr);
            let without = verify_one(Path::new(""), &ablated, selected, &fn_name, fn_line, &baseline.proved, &mut z3, guard);
            match without {
                ContractVerdict::Proved { .. } => {
                    results.push(ContractAudit {
                        fn_name: fn_name.clone(),
                        clause_kind: "requires",
                        expr: expr_text.clone(),
                        line: req.line,
                        status: ContractAuditStatus::Redundant,
                        reason: format!("`{fn_name}` still proves without `#[requires({expr_text})]`"),
                    });
                }
                ContractVerdict::Broken { reason, .. } => {
                    results.push(ContractAudit {
                        fn_name: fn_name.clone(),
                        clause_kind: "requires",
                        expr: expr_text,
                        line: req.line,
                        status: ContractAuditStatus::LoadBearing,
                        reason: format!("load-bearing: dropping this precondition fails ({reason})"),
                    });
                }
                ContractVerdict::Undecided { reason } => {
                    results.push(ContractAudit {
                        fn_name: fn_name.clone(),
                        clause_kind: "requires",
                        expr: expr_text,
                        line: req.line,
                        status: ContractAuditStatus::Undecided,
                        reason,
                    });
                }
            }
        }

        // 2. Tautological postcondition check (does `ensures` hold for an arbitrary return value?)
        for ens in &contract.ensures {
            if let Some(true) = is_tautological_ensures(program, selected, &fn_name, ens, &baseline.proved, &mut z3, guard) {
                let expr_text = render(&ens.expr);
                results.push(ContractAudit {
                    fn_name: fn_name.clone(),
                    clause_kind: "ensures",
                    expr: expr_text.clone(),
                    line: ens.line,
                    status: ContractAuditStatus::Tautological,
                    reason: format!("`#[ensures({expr_text})]` holds for every possible return value regardless of `{fn_name}`'s body"),
                });
            }
        }
    }

    results
}

fn is_tautological_ensures(
    program: &Program,
    selected: &[String],
    fn_name: &str,
    ens: &EnsuresClause,
    proved: &BTreeSet<String>,
    z3: &mut Solver,
    guard: Instant,
) -> Option<bool> {
    let mut terms = Terms::default();
    let world = populate_world(program, selected, proved, &mut terms);
    let f = world.functions.get(fn_name)?;
    let mut eval = Eval::new(&world, &mut terms, State::default());
    let mut entry_scope = Vals::new();
    let mut exit_scope = Vals::new();
    let mut param_leaves = Vec::new();
    for (p, by_ref, ty) in &f.params {
        if matches!(ty, Ty::Unknown(_)) {
            return None;
        }
        let val = eval.fresh(ty, p);
        collect_leaves(p, &val, eval.terms, &mut param_leaves);
        entry_scope.insert(p.clone(), val.clone());
        if *by_ref {
            let post_val = eval.fresh(ty, &format!("__arb_post_{p}"));
            exit_scope.insert(p.clone(), post_val);
        } else {
            exit_scope.insert(p.clone(), val);
        }
    }
    let mut reqs = Vec::new();
    for r in &f.contract.requires {
        reqs.push(eval.eval_clause_bool(&r.expr, entry_scope.clone(), r.line).ok()?);
    }
    let pre = if reqs.is_empty() { eval.terms.bool(true) } else { eval.terms.and(&reqs) };
    let arb_ret = eval.fresh(&f.result, "__arb_ret");
    exit_scope.insert(ens.ret.clone(), arb_ret);
    eval.old_scope = Some(entry_scope);
    let ens_t = eval.eval_clause_bool(&ens.expr, exit_scope, ens.line).ok()?;
    eval.old_scope = None;
    let violated = eval.terms.not(ens_t);
    let meter = Meter::new(solver::scale(FN_WORK / 4), guard);
    // If `pre && !ens(arb_ret)` is UNSAT, then `ens` holds for EVERY possible return value!
    matches!(ask_sat(eval.terms, z3, &[pre], Some(violated), &param_leaves, &[], &meter), Ok(Verdict::Unsat)).then_some(true)
}

/// Result of probing trivial adversarial "cheat" bodies against a contracted function.
#[derive(Debug, Clone)]
pub(crate) struct CheatProbeResult {
    pub fn_name: String,
    pub line: u32,
    pub ensures_exprs: Vec<String>,
    /// Trivial cheat bodies (e.g. `"return 0"`, `"return x"`) that satisfy `#[requires] => #[ensures]`
    /// while being semantically distinct from the actual function body.
    pub accepted_cheats: Vec<String>,
    /// Actionable `#[ensures(...)]` clauses verified in Z3 to hold on the actual function body
    /// while ruling out accepted trivial cheats (for `danger audit --suggest`).
    pub suggestions: Vec<String>,
    pub tested_candidates: usize,
}

fn val_eq(terms: &mut Terms, a: &Val, b: &Val) -> Option<T> {
    match (a, b) {
        (Val::Bool(x), Val::Bool(y)) => Some(terms.eq(*x, *y)),
        (Val::Int { t: x, .. }, Val::Int { t: y, .. }) => Some(terms.eq(*x, *y)),
        (
            Val::Option { some: sa, inner: ia },
            Val::Option { some: sb, inner: ib },
        ) => {
            let same_tag = terms.eq(*sa, *sb);
            let inner_eq = val_eq(terms, ia, ib)?;
            let not_sa = terms.not(*sa);
            let both_none_or_inner = terms.or(&[not_sa, inner_eq]);
            Some(terms.and(&[same_tag, both_none_or_inner]))
        }
        _ => None,
    }
}

fn single_expr_body(program: &Program, fn_name: &str) -> Option<String> {
    let item = program
        .rust_items
        .iter()
        .find(|i| i.keyword == "fn" && i.name.as_deref() == Some(fn_name))?;
    let open = item.body.iter().position(|t| t.is("{"))?;
    let inner = &item.body[open + 1..item.body.len().saturating_sub(1)];
    let rendered = render(inner);
    let trimmed = rendered.trim().trim_end_matches(';').trim();
    if trimmed.is_empty()
        || trimmed.len() > 60
        || trimmed.contains(';')
        || trimmed.contains('\n')
        || trimmed.contains("if ")
        || trimmed.contains("while ")
        || trimmed.contains("loop ")
        || trimmed.contains("match ")
    {
        return None;
    }
    Some(trimmed.to_string())
}

#[allow(clippy::too_many_arguments)]
fn suggest_for_cheat(
    terms: &mut Terms,
    z3: &mut Solver,
    program: &Program,
    fn_name: &str,
    ret_name: &str,
    raw_expr: &str,
    cheat_val: &Val,
    actual_ret: Option<&Val>,
    pre: T,
    body_assumptions: &[T],
    param_scope: &BTreeMap<String, Val>,
    param_leaves: &[Leaf],
    meter: &Meter,
) -> Option<String> {
    let mut templates: Vec<(String, T, T)> = Vec::new();
    if let Some(act) = actual_ret {
        // 1. Direct inequality: `ret != <cheat>`
        if let Some(eq_act) = val_eq(terms, act, cheat_val) {
            let act_ne = terms.not(eq_act);
            let cheat_ne = terms.bool(false);
            templates.push((format!("{ret_name} != {raw_expr}"), act_ne, cheat_ne));
        }
        // 2. Integer ordering & guarded non-triviality templates.
        if let (Val::Int { signed, t: act_t }, Val::Int { t: cheat_t, .. }) = (act, cheat_val) {
            let lt_op = if *signed { "bvslt" } else { "bvult" };
            let gt_act = terms.cmp(lt_op, *cheat_t, *act_t);
            let gt_cheat = terms.bool(false);
            templates.push((format!("{ret_name} > {raw_expr}"), gt_act, gt_cheat));

            let lt_act = terms.cmp(lt_op, *act_t, *cheat_t);
            let lt_cheat = terms.bool(false);
            templates.push((format!("{ret_name} < {raw_expr}"), lt_act, lt_cheat));

            for (p_name, p_val) in param_scope {
                if let Val::Int { signed: ps, t: pt } = p_val {
                    let pw = terms.width(*pt);
                    let p_lt_op = if *ps { "bvslt" } else { "bvult" };
                    let zero = terms.bv(pw, 0);
                    let p_eq_0 = terms.eq(*pt, zero);
                    if let Some(eq_act) = val_eq(terms, act, cheat_val) {
                        let act_ne = terms.not(eq_act);
                        let guard_act = terms.or(&[p_eq_0, act_ne]);
                        let guard_cheat = p_eq_0;
                        templates.push((format!("{p_name} == 0 || {ret_name} != {raw_expr}"), guard_act, guard_cheat));
                    }
                    if raw_expr == "0" {
                        let two = terms.bv(pw, 2);
                        let p_lt_2 = terms.cmp(p_lt_op, *pt, two);
                        let aw = terms.width(*act_t);
                        let azero = terms.bv(aw, 0);
                        let act_gt_0 = terms.cmp(lt_op, azero, *act_t);
                        let guard_act = terms.or(&[p_lt_2, act_gt_0]);
                        let guard_cheat = p_lt_2;
                        templates.push((format!("{p_name} < 2 || {ret_name} > 0"), guard_act, guard_cheat));
                    }
                }
            }
        }
    }

    for (clause, act_holds, cheat_holds) in templates {
        let act_violated = terms.not(act_holds);
        let cheat_violated = terms.not(cheat_holds);
        let holds_for_actual = matches!(
            ask_sat(terms, z3, body_assumptions, Some(act_violated), param_leaves, &[], meter),
            Ok(Verdict::Unsat)
        );
        if !holds_for_actual {
            continue;
        }
        let kills_cheat = matches!(
            ask_sat(terms, z3, &[pre], Some(cheat_violated), param_leaves, &[], meter),
            Ok(Verdict::Sat)
        );
        if kills_cheat {
            return Some(format!("#[ensures(|{ret_name}| {clause})]"));
        }
    }

    if let Some(body_expr) = single_expr_body(program, fn_name) {
        return Some(format!("#[ensures(|{ret_name}| {ret_name} == {body_expr})]"));
    }
    Some(format!("#[ensures(|{ret_name}| {ret_name} != {raw_expr})]"))
}

fn body_is_trivial_literal(program: &Program, fn_name: &str, cheat_expr: &str) -> bool {
    let Some(item) = program
        .rust_items
        .iter()
        .find(|i| i.keyword == "fn" && i.name.as_deref() == Some(fn_name))
    else {
        return false;
    };
    let Some(open) = item.body.iter().position(|t| t.is("{")) else {
        return false;
    };
    let inner = &item.body[open + 1..item.body.len().saturating_sub(1)];
    let rendered = render(inner);
    let trimmed = rendered.trim().trim_end_matches(';').trim();
    trimmed == cheat_expr || trimmed == format!("return {cheat_expr}")
}

/// Probes trivial constant and identity "cheat" return bodies against every contracted function's
/// `#[requires] => #[ensures]` specification in Z3.
pub(crate) fn probe_cheats(program: &Program, selected: &[String]) -> Vec<CheatProbeResult> {
    let contracted = ordered_contracted_fns(program);
    if contracted.is_empty() {
        return Vec::new();
    }
    let guard = Instant::now() + solver::hang_guard();
    let Ok(mut z3) = Solver::start(guard) else {
        return Vec::new();
    };
    let proved = BTreeSet::new();
    let mut out = Vec::new();

    for (fn_name, fn_line) in contracted {
        let mut terms = Terms::default();
        let world = populate_world(program, selected, &proved, &mut terms);
        let Some(f) = world.functions.get(&fn_name) else {
            continue;
        };
        if f.contract.ensures.is_empty() {
            continue;
        }
        let ensures_exprs: Vec<String> = f.contract.ensures.iter().map(|e| render(&e.expr)).collect();

        let mut eval = Eval::new(&world, &mut terms, State::default());
        let mut param_scope = Vals::new();
        let mut param_leaves = Vec::new();
        let mut supported = true;
        for (p, by_ref, ty) in &f.params {
            if *by_ref || matches!(ty, Ty::Unknown(_)) {
                supported = false;
                break;
            }
            let val = eval.fresh(ty, p);
            collect_leaves(p, &val, eval.terms, &mut param_leaves);
            param_scope.insert(p.clone(), val);
        }
        if !supported {
            continue;
        }

        let mut req_terms = Vec::new();
        for r in &f.contract.requires {
            let Ok(t) = eval.eval_clause_bool(&r.expr, param_scope.clone(), r.line) else {
                supported = false;
                break;
            };
            req_terms.push(t);
        }
        if !supported {
            continue;
        }
        let pre = if req_terms.is_empty() {
            eval.terms.bool(true)
        } else {
            eval.terms.and(&req_terms)
        };
        let _ = std::mem::take(&mut eval.sites);

        let meter = Meter::new(solver::scale(FN_WORK / 4), guard);
        // Skip functions with unsatisfiable preconditions (already flagged as vacuous).
        if !matches!(ask_sat(eval.terms, &mut z3, &[pre], None, &param_leaves, &[], &meter), Ok(Verdict::Sat)) {
            continue;
        }

        // Try evaluating the real body so we can filter out cheats that are semantically identical to it.
        eval.active_contract = Some(ActiveContract {
            name: fn_name.clone(),
            entry_measures: Vec::new(),
        });
        eval.path.push(pre);
        let actual_ret = eval.eval_fn_body(f, param_scope.clone(), fn_line).ok().map(|(v, _, _)| v);
        let body_facts = std::mem::take(&mut eval.facts);
        eval.active_contract = None;
        eval.path.clear();
        eval.sites.clear();
        eval.call_obligations.clear();

        let mut body_assumptions = vec![pre];
        body_assumptions.extend(body_facts);

        // Build candidate trivial cheat bodies matching `f.result`.
        let mut candidates: Vec<(String, String, Val)> = Vec::new();
        match &f.result {
            Ty::Int(width, is_signed) => {
                candidates.push(("return 0".into(), "0".into(), Val::Int { signed: *is_signed, t: eval.terms.bv(*width, 0) }));
                candidates.push(("return 1".into(), "1".into(), Val::Int { signed: *is_signed, t: eval.terms.bv(*width, 1) }));
                if *is_signed {
                    candidates.push(("return -1".into(), "-1".into(), Val::Int { signed: true, t: eval.terms.bv(*width, u64::MAX) }));
                    let min_bits = 1u64 << (*width - 1);
                    let min_label = format!("i{}::MIN", width);
                    candidates.push((format!("return {min_label}"), min_label, Val::Int { signed: true, t: eval.terms.bv(*width, min_bits) }));
                } else {
                    let max_bits = if *width >= 64 { u64::MAX } else { (1u64 << *width) - 1 };
                    let max_label = format!("u{}::MAX", width);
                    candidates.push((format!("return {max_label}"), max_label, Val::Int { signed: false, t: eval.terms.bv(*width, max_bits) }));
                }
            }
            Ty::Bool => {
                candidates.push(("return false".into(), "false".into(), Val::Bool(eval.terms.bool(false))));
                candidates.push(("return true".into(), "true".into(), Val::Bool(eval.terms.bool(true))));
            }
            Ty::Option(inner_ty) => {
                let inner = eval.fresh(inner_ty, "__cheat_none");
                candidates.push((
                    "return None".into(),
                    "None".into(),
                    Val::Option {
                        some: eval.terms.bool(false),
                        inner: Box::new(inner),
                    },
                ));
                if let Ty::Int(w, s) = inner_ty.as_ref() {
                    candidates.push((
                        "return Some(0)".into(),
                        "Some(0)".into(),
                        Val::Option {
                            some: eval.terms.bool(true),
                            inner: Box::new(Val::Int { signed: *s, t: eval.terms.bv(*w, 0) }),
                        },
                    ));
                }
                for (p_name, by_ref, p_ty) in &f.params {
                    if !by_ref && p_ty == inner_ty.as_ref() {
                        if let Some(p_val) = param_scope.get(p_name).cloned() {
                            candidates.push((
                                format!("return Some({p_name})"),
                                format!("Some({p_name})"),
                                Val::Option {
                                    some: eval.terms.bool(true),
                                    inner: Box::new(p_val),
                                },
                            ));
                        }
                    }
                }
            }
            _ => {}
        }
        for (p_name, by_ref, p_ty) in &f.params {
            if !by_ref && p_ty == &f.result {
                if let Some(p_val) = param_scope.get(p_name).cloned() {
                    candidates.push((format!("return {p_name}"), p_name.clone(), p_val.clone()));
                    if let (Ty::Int(width, is_signed), Val::Int { t: pt, .. }) = (&f.result, &p_val) {
                        let one = eval.terms.bv(*width, 1);
                        let plus_one = eval.terms.bin("bvadd", *pt, one);
                        let minus_one = eval.terms.bin("bvsub", *pt, one);
                        candidates.push((
                            format!("return {p_name} + 1"),
                            format!("({p_name} + 1)"),
                            Val::Int { signed: *is_signed, t: plus_one },
                        ));
                        candidates.push((
                            format!("return {p_name} - 1"),
                            format!("({p_name} - 1)"),
                            Val::Int { signed: *is_signed, t: minus_one },
                        ));
                    }
                }
            }
        }

        let tested_candidates = candidates.len();
        let mut accepted_cheats = Vec::new();
        let mut suggestions = Vec::new();
        let ret_name = f.contract.ensures.first().map(|e| e.ret.as_str()).unwrap_or("ret");

        for (label, raw_expr, cheat_val) in candidates {
            let mut ens_terms = Vec::new();
            let mut ok_eval = true;
            for ens in &f.contract.ensures {
                let mut ens_scope = param_scope.clone();
                ens_scope.insert(ens.ret.clone(), cheat_val.clone());
                match eval.eval_clause_bool(&ens.expr, ens_scope, ens.line) {
                    Ok(t) => ens_terms.push(t),
                    Err(_) => {
                        ok_eval = false;
                        break;
                    }
                }
            }
            if !ok_eval || ens_terms.is_empty() {
                continue;
            }
            let all_ens = eval.terms.and(&ens_terms);
            let violated = eval.terms.not(all_ens);
            // Does `pre => all_ens(cheat_val)` hold for all inputs?
            if !matches!(
                ask_sat(eval.terms, &mut z3, &[pre], Some(violated), &param_leaves, &[], &meter),
                Ok(Verdict::Unsat)
            ) {
                continue;
            }

            // Confirm the cheat body is semantically distinct from the actual function body.
            let is_distinct = match &actual_ret {
                Some(act) => match val_eq(eval.terms, act, &cheat_val) {
                    Some(eq_t) => {
                        let diff = eval.terms.not(eq_t);
                        matches!(
                            ask_sat(eval.terms, &mut z3, &body_assumptions, Some(diff), &param_leaves, &[], &meter),
                            Ok(Verdict::Sat)
                        )
                    }
                    None => !body_is_trivial_literal(program, &fn_name, &raw_expr),
                },
                None => !body_is_trivial_literal(program, &fn_name, &raw_expr),
            };
            if is_distinct {
                accepted_cheats.push(label);
                if let Some(s) = suggest_for_cheat(
                    eval.terms,
                    &mut z3,
                    program,
                    &fn_name,
                    ret_name,
                    &raw_expr,
                    &cheat_val,
                    actual_ret.as_ref(),
                    pre,
                    &body_assumptions,
                    &param_scope,
                    &param_leaves,
                    &meter,
                ) {
                    if !suggestions.contains(&s) {
                        suggestions.push(s);
                    }
                }
            }
        }

        out.push(CheatProbeResult {
            fn_name,
            line: fn_line,
            ensures_exprs,
            accepted_cheats,
            suggestions,
            tested_candidates,
        });
    }

    out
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

/// Checks if a program has any contracted functions (convenience helper for callers).
pub fn has_contracts(program: &Program) -> bool {
    program.contracted_fns().next().is_some() || subtyping::present(program)
}

/// Helper to render a `ContractClause` expression for diagnostics.
#[allow(dead_code)]
pub(crate) fn clause_text(c: &ContractClause) -> String {
    render(&c.expr)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Only;
    use crate::formal::control::solver::second::{self, Second};

    static CVC5_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

    fn parse_prog(src: &str) -> Program {
        crate::parser::parse(crate::lexer::lex(src).expect("lex")).expect("parse")
    }

    #[test]
    fn valid_pure_contract_proved_by_z3_and_cvc5() {
        let src = r#"
#[requires(lo <= hi)]
#[ensures(|ret| ret >= lo && ret <= hi)]
#[ensures(|ret| !(x >= lo && x <= hi) || ret == x)]
fn clamp(x: u64, lo: u64, hi: u64) -> u64 {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

#[requires(a <= 1000)]
#[requires(b <= 1000)]
#[ensures(result == a + b && result <= 2000)]
fn safe_add(a: u64, b: u64) -> u64 {
    a + b
}
"#;
        let prog = parse_prog(src);
        let _guard = CVC5_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let cvc5 = Second::find("/tmp/cvc5").ok();
        if cvc5.is_some() {
            second::record();
        }
        let report = verify("test", &prog, &[]);
        assert_eq!(report.results.len(), 2);
        assert!(report.proved.contains("clamp"), "clamp should prove: {:?}", report.results);
        assert!(report.proved.contains("safe_add"), "safe_add should prove: {:?}", report.results);
        if let Some(second) = cvc5 {
            let replayed = second.replay();
            assert!(replayed.asked > 0, "cvc5 should replay at least one query");
            assert!(replayed.against.is_empty(), "cvc5 disagreed: {:?}", replayed.against);
            assert!(replayed.open.is_empty(), "cvc5 left queries open: {:?}", replayed.open);
        }
    }

    #[test]
    fn invalid_postcondition_yields_concrete_counterexample() {
        let src = r#"
#[requires(x < 100)]
#[ensures(|ret| ret > x + 1)]
fn bump(x: u64) -> u64 {
    x + 1
}
"#;
        let prog = parse_prog(src);
        let report = verify("test", &prog, &[]);
        assert!(report.proved.is_empty());
        assert_eq!(report.results.len(), 1);
        match &report.results[0].verdict {
            ContractVerdict::Broken { kind, counterexample, .. } => {
                assert_eq!(*kind, "ensures");
                assert!(counterexample.contains("x ="), "expected concrete x in counterexample: {counterexample}");
                assert!(counterexample.contains("returns"), "expected concrete return value in counterexample: {counterexample}");
            }
            other => panic!("expected Broken ensures, got {other:?}"),
        }
    }

    #[test]
    fn missing_precondition_catches_overflow() {
        let src = r#"
#[ensures(|ret| ret >= x)]
fn inc(x: u8) -> u8 {
    x + 1
}
"#;
        let prog = parse_prog(src);
        let report = verify("test", &prog, &[]);
        assert!(report.proved.is_empty());
        match &report.results[0].verdict {
            ContractVerdict::Broken { kind, counterexample, .. } => {
                assert_eq!(*kind, "overflow");
                assert!(counterexample.contains("x = 255"), "expected x = 255 overflow counterexample: {counterexample}");
            }
            other => panic!("expected Broken overflow, got {other:?}"),
        }
    }

    #[test]
    fn callee_precondition_violation_caught_at_call_site() {
        let src = r#"
#[requires(d != 0)]
#[ensures(|r| r <= n)]
fn safe_div(n: u64, d: u64) -> u64 {
    n / d
}

#[ensures(|r| r <= n)]
fn bad_caller(n: u64, d: u64) -> u64 {
    safe_div(n, d)
}
"#;
        let prog = parse_prog(src);
        let report = verify("test", &prog, &[]);
        assert!(report.proved.contains("safe_div"));
        assert!(!report.proved.contains("bad_caller"));
        let caller = report.results.iter().find(|r| r.name == "bad_caller").unwrap();
        match &caller.verdict {
            ContractVerdict::Broken { kind, counterexample, .. } => {
                assert_eq!(*kind, "precondition");
                assert!(counterexample.contains("d = 0"), "expected d = 0 counterexample: {counterexample}");
            }
            other => panic!("expected Broken precondition, got {other:?}"),
        }
    }

    #[test]
    fn recursive_decreases_and_inductive_ensures_prove() {
        let src = r#"
#[requires(n <= 100)]
#[decreases(n)]
#[ensures(|r| r <= n * 2)]
fn double_rec(n: u64) -> u64 {
    if n == 0 {
        0
    } else {
        2 + double_rec(n - 1)
    }
}
"#;
        let prog = parse_prog(src);
        let report = verify("test", &prog, &[]);
        assert!(report.proved.contains("double_rec"), "recursive contract should prove: {:?}", report.results);
    }

    #[test]
    fn modular_composition_in_dg_process_uses_proved_summary() {
        let src = r#"
#[requires(n <= 10)]
#[decreases(n)]
#[ensures(|r| r <= n * 2)]
fn bounded_rec(n: u64) -> u64 {
    if n == 0 {
        0
    } else {
        2 + bounded_rec(n - 1)
    }
}

shared val: u64 = 0;

proc worker {
    let x: u64 = load val;
    if x <= 10 {
        let y: u64 = bounded_rec(x);
        store val = y;
    }
}

invariant bounded: val <= 20;
"#;
        let prog = parse_prog(src);
        let (findings, _) = super::super::settle("test", std::path::Path::new(""), &prog, &[], Vec::new(), false, false);
        assert!(
            findings.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "contract::bounded_rec")),
            "expected contract::bounded_rec certificate: {findings:?}"
        );
        assert!(
            findings.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "bounded")),
            "expected invariant `bounded` proved via modular contract summary: {findings:?}"
        );
    }

    #[test]
    fn native_and_model_codegen_strip_contract_attributes() {
        let src = r#"
#[requires(x < 100)]
#[ensures(|ret| ret == x + 1)]
#[decreases(x)]
pub fn bump(x: u64) -> u64 {
    x + 1
}
"#;
        let prog = parse_prog(src);
        let native_rs = crate::gen::rust_items(&prog, Only::Native);
        let model_rs = crate::gen::rust_items(&prog, Only::Model);
        let fns_rs = crate::gen::functions(&prog).expect("functions");
        for out in [&native_rs, &model_rs, &fns_rs] {
            assert!(!out.contains("requires"), "contract attrs must be stripped:\n{out}");
            assert!(!out.contains("ensures"), "contract attrs must be stripped:\n{out}");
            assert!(!out.contains("decreases"), "contract attrs must be stripped:\n{out}");
            assert!(out.contains("pub fn bump"), "function body must remain:\n{out}");
        }
        let stripped = strip_contract_attrs(src).expect("should strip raw .rs");
        assert!(!stripped.contains("requires"));
        assert!(!stripped.contains("ensures"));
        assert!(!stripped.contains("decreases"));
        assert_eq!(stripped.lines().count(), src.lines().count(), "line numbers must be preserved");
    }

    #[test]
    fn audit_detects_redundant_requires_and_tautological_ensures() {
        let src = r#"
#[requires(x < 100)]
#[requires(y < 50)]
#[ensures(|ret| ret == x + 1)]
fn bump_with_extra_req(x: u64, y: u64) -> u64 {
    x + 1
}

#[ensures(|ret| ret == ret)]
fn trivial_ensures(x: u64) -> u64 {
    x
}
"#;
        let prog = parse_prog(src);
        let audits = audit(&prog, &[]);
        assert!(
            audits.iter().any(|a| a.fn_name == "bump_with_extra_req"
                && a.clause_kind == "requires"
                && a.expr.contains("y")
                && a.status == ContractAuditStatus::Redundant),
            "expected redundant requires(y < 50): {audits:?}"
        );
        assert!(
            audits.iter().any(|a| a.fn_name == "bump_with_extra_req"
                && a.clause_kind == "requires"
                && a.expr.contains("x")
                && a.status == ContractAuditStatus::LoadBearing),
            "expected load-bearing requires(x < 100): {audits:?}"
        );
        assert!(
            audits.iter().any(|a| a.fn_name == "trivial_ensures"
                && a.clause_kind == "ensures"
                && a.status == ContractAuditStatus::Tautological),
            "expected tautological ensures: {audits:?}"
        );
    }

    #[test]
    fn antt_proof_fallback_passes_zero_axiom_and_enables_dg_summary() {
        let dir = std::env::temp_dir().join(format!(
            "danger-antt-bridge-ok-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        let antt_file = dir.join("HeapClamp.antt");
        std::fs::write(
            &antt_file,
            "from Prim.Native.Nat use ℕ\nfrom std.Path use refl, ◌≡◌\n\npub heap_clamp_ok : (x : ℕ) → x ≡ x\nheap_clamp_ok x = refl\n",
        )
        .expect("write antt");
        let dg_path = dir.join("model.dg");
        let src = r#"
#[requires(x <= 100)]
#[ensures(|r| r <= 10)]
#[antt_proof("HeapClamp.antt::heap_clamp_ok")]
fn heap_clamp(x: u64) -> u64 {
    let boxed = Box::new(x);
    if *boxed > 10 { 10 } else { *boxed }
}

shared out: u64 = 0;

proc worker {
    let v: u64 = load out;
    if v <= 100 {
        let c: u64 = heap_clamp(v);
        store out = c;
    }
}

invariant bounded_out: out <= 10;
"#;
        let prog = parse_prog(src);
        let (findings, _) = super::super::settle("test", &dg_path, &prog, &[], Vec::new(), false, false);
        let _ = std::fs::remove_dir_all(&dir);

        let cert_finding = findings
            .iter()
            .find(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "contract::heap_clamp"))
            .unwrap_or_else(|| panic!("expected contract::heap_clamp pass certificate: {findings:?}"));
        assert!(
            cert_finding.message.contains("proved via AnTT (0 axioms, 0 holes"),
            "unexpected AnTT certificate message: {}",
            cert_finding.message
        );
        assert!(
            findings.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "bounded_out")),
            "expected invariant `bounded_out` proved via AnTT-backed modular summary: {findings:?}"
        );
    }

    #[test]
    fn antt_proof_fallback_rejects_axiom_hole_unproved_and_missing_theorem() {
        let dir = std::env::temp_dir().join(format!(
            "danger-antt-bridge-bad-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");
        let rs_path = dir.join("bad.rs");

        // 1. Admitted `axiom` must FAIL.
        std::fs::write(
            dir.join("WithAxiom.antt"),
            "from std.Bool use Bool, true\naxiom cheat : Bool\npub ok_thm : Bool\nok_thm = true\n",
        )
        .expect("write axiom");
        let prog_axiom = parse_prog(
            r#"
#[ensures(|r| r == x)]
#[antt_proof("WithAxiom.antt::ok_thm")]
fn f_axiom(x: u64) -> u64 { unsafe { x } }
"#,
        );
        let r_axiom = verify_at("bad", &rs_path, &prog_axiom, &[]);
        assert!(r_axiom.proved.is_empty(), "axiom proof must fail: {:?}", r_axiom.results);
        assert!(matches!(
            &r_axiom.results[0].verdict,
            ContractVerdict::Broken { kind: "antt_proof", reason, .. } if reason.contains("axiom")
        ));

        // 2. `?` proof hole must FAIL.
        std::fs::write(
            dir.join("WithHole.antt"),
            "from std.Bool use Bool\npub hole_thm : Bool\nhole_thm = ?\n",
        )
        .expect("write hole");
        let prog_hole = parse_prog(
            r#"
#[ensures(|r| r == x)]
#[antt_proof("WithHole.antt::hole_thm")]
fn f_hole(x: u64) -> u64 { unsafe { x } }
"#,
        );
        let r_hole = verify_at("bad", &rs_path, &prog_hole, &[]);
        assert!(r_hole.proved.is_empty(), "hole proof must fail: {:?}", r_hole.results);
        assert!(matches!(
            &r_hole.results[0].verdict,
            ContractVerdict::Broken { kind: "antt_proof", reason, .. } if reason.contains("hole")
        ));

        // 3. `unproved` marker must FAIL.
        std::fs::write(
            dir.join("WithUnproved.antt"),
            "from std.Bool use Bool, true\npub unproved_thm : Bool\nunproved_thm = true\n-- marker below\nunproved\n",
        )
        .expect("write unproved");
        let prog_unproved = parse_prog(
            r#"
#[ensures(|r| r == x)]
#[antt_proof("WithUnproved.antt::unproved_thm")]
fn f_unproved(x: u64) -> u64 { unsafe { x } }
"#,
        );
        let r_unproved = verify_at("bad", &rs_path, &prog_unproved, &[]);
        assert!(r_unproved.proved.is_empty(), "unproved proof must fail: {:?}", r_unproved.results);
        assert!(matches!(
            &r_unproved.results[0].verdict,
            ContractVerdict::Broken { kind: "antt_proof", reason, .. } if reason.contains("unproved")
        ));

        // 4. Missing theorem name must FAIL.
        std::fs::write(
            dir.join("Clean.antt"),
            "from std.Bool use Bool, true\npub existing_thm : Bool\nexisting_thm = true\n",
        )
        .expect("write clean");
        let prog_missing = parse_prog(
            r#"
#[ensures(|r| r == x)]
#[antt_proof("Clean.antt::nonexistent_thm")]
fn f_missing(x: u64) -> u64 { unsafe { x } }
"#,
        );
        let r_missing = verify_at("bad", &rs_path, &prog_missing, &[]);
        assert!(r_missing.proved.is_empty(), "missing theorem must fail: {:?}", r_missing.results);
        assert!(matches!(
            &r_missing.results[0].verdict,
            ContractVerdict::Broken { kind: "antt_proof", reason, .. } if reason.contains("not declared")
        ));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn antt_proof_attr_is_stripped_in_codegen_and_raw_source() {
        let src = r#"
#[requires(x < 10)]
#[ensures(|r| r <= 10)]
#[antt_proof("Proof.antt::thm")]
pub fn f(x: u64) -> u64 {
    unsafe { x }
}
"#;
        let prog = parse_prog(src);
        let native_rs = crate::gen::rust_items(&prog, Only::Native);
        assert!(!native_rs.contains("antt_proof"), "antt_proof must be stripped:\n{native_rs}");
        assert!(native_rs.contains("pub fn f"), "fn body must remain:\n{native_rs}");
        let stripped = strip_contract_attrs(src).expect("should strip");
        assert!(!stripped.contains("antt_proof"));
        assert_eq!(stripped.lines().count(), src.lines().count());
    }

    #[test]
    fn mut_ref_old_and_modular_summary_prove_with_z3_and_cvc5() {
        let src = r#"
#[requires(*x < 100)]
#[ensures(*x == old(*x) + 1)]
fn inc(x: &mut u64) {
    *x += 1;
}

#[requires(*x < 99)]
#[ensures(*x == old(*x) + 2)]
fn inc_twice(x: &mut u64) {
    inc(x);
    inc(x);
}
"#;
        let prog = parse_prog(src);
        let _guard = CVC5_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let cvc5 = Second::find("/tmp/cvc5").ok();
        if cvc5.is_some() {
            second::record();
        }
        let report = verify("test", &prog, &[]);
        assert!(report.proved.contains("inc"), "inc should prove: {:?}", report.results);
        assert!(report.proved.contains("inc_twice"), "inc_twice should prove via modular &mut summary: {:?}", report.results);
        if let Some(second) = cvc5 {
            let replayed = second.replay();
            assert!(replayed.asked > 0, "cvc5 should replay at least one query");
            assert!(replayed.against.is_empty(), "cvc5 disagreed: {:?}", replayed.against);
            assert!(replayed.open.is_empty(), "cvc5 left queries open: {:?}", replayed.open);
        }
    }

    #[test]
    fn broken_mut_ref_postcondition_and_precondition_yield_counterexamples() {
        let src = r#"
#[requires(*x < 100)]
#[ensures(*x == old(*x) + 1)]
fn bad_inc(x: &mut u64) {
    *x += 2;
}

#[requires(*x < 100)]
#[ensures(*x == old(*x) + 1)]
fn good_inc(x: &mut u64) {
    *x += 1;
}

#[requires(*x < 100)]
#[ensures(*x == old(*x) + 2)]
fn bad_caller(x: &mut u64) {
    good_inc(x);
    good_inc(x);
}
"#;
        let prog = parse_prog(src);
        let report = verify("test", &prog, &[]);
        assert!(report.proved.contains("good_inc"));
        let bad = report.results.iter().find(|r| r.name == "bad_inc").unwrap();
        match &bad.verdict {
            ContractVerdict::Broken { kind, counterexample, .. } => {
                assert_eq!(*kind, "ensures");
                assert!(counterexample.contains("x ="), "expected input x in cex: {counterexample}");
                assert!(counterexample.contains("after: *x ="), "expected post *x in cex: {counterexample}");
            }
            other => panic!("expected Broken ensures for bad_inc, got {other:?}"),
        }
        let caller = report.results.iter().find(|r| r.name == "bad_caller").unwrap();
        match &caller.verdict {
            ContractVerdict::Broken { kind, counterexample, .. } => {
                assert_eq!(*kind, "precondition");
                assert!(counterexample.contains("x = 99"), "expected x = 99 in cex: {counterexample}");
            }
            other => panic!("expected Broken precondition for bad_caller, got {other:?}"),
        }
    }

    #[test]
    fn mutable_slice_writes_require_the_destination_length() {
        let program = parse_prog(r#"
#[requires(i < a.len())]
#[ensures(a[i] == v)]
#[ensures(i == 0 || a[0] == old(a[0]))]
fn put(a: &mut [u64], i: usize, v: u64) { a[i] = v; }

#[requires(i <= a.len())]
#[ensures(a[i] == v)]
fn past(a: &mut [u64], i: usize, v: u64) { a[i] = v; }
"#);
        let report = verify("slice", &program, &[]);
        assert!(report.proved.contains("put"), "{:?}", report.results);
        assert!(report.results.iter().any(|r| r.name == "past" &&
            matches!(r.verdict, ContractVerdict::Broken { kind: "panic", .. })), "{:?}", report.results);
    }

    #[test]
    fn mut_array_and_shared_array_contracts_prove_and_catch_oob() {
        let src = r#"
#[requires(i < 4)]
#[ensures(a[i] == v)]
#[ensures(i == 0 || a[0] == old(a[0]))]
fn set_elem(a: &mut [u64; 4], i: usize, v: u64) {
    a[i] = v;
}

#[requires(i < 4)]
#[ensures(|r| r == a[i])]
fn get_elem(a: &[u64; 4], i: usize) -> u64 {
    a[i]
}

#[ensures(a[i] == v)]
fn set_oob(a: &mut [u64; 4], i: usize, v: u64) {
    a[i] = v;
}
"#;
        let prog = parse_prog(src);
        let _guard = CVC5_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let cvc5 = Second::find("/tmp/cvc5").ok();
        if cvc5.is_some() {
            second::record();
        }
        let report = verify("test", &prog, &[]);
        assert!(report.proved.contains("set_elem"), "set_elem should prove: {:?}", report.results);
        assert!(report.proved.contains("get_elem"), "get_elem should prove: {:?}", report.results);
        let oob = report.results.iter().find(|r| r.name == "set_oob").unwrap();
        match &oob.verdict {
            ContractVerdict::Broken { kind, counterexample, .. } => {
                assert_eq!(*kind, "panic");
                assert!(counterexample.contains("i ="), "expected concrete i in cex: {counterexample}");
            }
            other => panic!("expected Broken panic for set_oob, got {other:?}"),
        }
        if let Some(second) = cvc5 {
            let replayed = second.replay();
            assert!(replayed.asked > 0, "cvc5 should replay at least one query");
            assert!(replayed.against.is_empty(), "cvc5 disagreed: {:?}", replayed.against);
            assert!(replayed.open.is_empty(), "cvc5 left queries open: {:?}", replayed.open);
        }
    }

    #[test]
    fn while_and_loop_invariants_with_decreases_prove_over_unbounded_n_with_cvc5() {
        let src = r#"
#[requires(n <= 1000000)]
#[ensures(|ret| ret == n)]
fn count_while(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    #[decreases(n - i)]
    while i < n {
        i += 1;
    }
    i
}

#[requires(n <= 1000000)]
#[ensures(|ret| ret == n)]
fn count_loop(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    #[decreases(n - i)]
    loop {
        if i == n {
            break;
        }
        i += 1;
    }
    i
}
"#;
        let prog = parse_prog(src);
        let _guard = CVC5_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let cvc5 = Second::find("/tmp/cvc5").ok();
        if cvc5.is_some() {
            second::record();
        }
        let report = verify("test", &prog, &[]);
        assert!(report.proved.contains("count_while"), "count_while should prove: {:?}", report.results);
        assert!(report.proved.contains("count_loop"), "count_loop should prove: {:?}", report.results);
        if let Some(second) = cvc5 {
            let replayed = second.replay();
            assert!(replayed.asked > 0, "cvc5 should replay at least one query");
            assert!(replayed.against.is_empty(), "cvc5 disagreed: {:?}", replayed.against);
            assert!(replayed.open.is_empty(), "cvc5 left queries open: {:?}", replayed.open);
        }
    }

    #[test]
    fn inferred_loop_bounds_and_equalities_survive_houdini_and_replay() {
        let prog = parse_prog(r#"
#[ensures(|ret| ret == n)]
fn count(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut j: u64 = 0;
    let mut k: u64 = 0;
    while i != n { i += 1; j += 1; k = 0; }
    j
}

#[ensures(|ret| ret == 0)]
fn drain(n: u64) -> u64 {
    let mut left: u64 = n;
    while left > 0 { left -= 1; }
    left
}

#[requires(n <= u64::MAX / 2)]
#[ensures(|result| result == 2 * n)]
fn double(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut j: u64 = 0;
    while i < n { i += 1; j += 2; }
    j
}
"#);
        let _guard = CVC5_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let cvc5 = Second::find("/tmp/cvc5").ok();
        if cvc5.is_some() {
            second::record();
        }
        let report = verify("test", &prog, &[]);
        assert_eq!(report.proved.len(), 3, "{:?}", report.results);
        let count = report.results.iter().find(|r| r.name == "count").unwrap();
        let ContractVerdict::Proved { inferred, .. } = &count.verdict else { unreachable!() };
        // The opposite bound fails on entry and k == i fails on the back edge.
        assert_eq!(inferred.len(), 2, "{inferred:?}");
        assert!(inferred.iter().any(|(_, i)| i == "i <= n"));
        assert!(inferred.iter().any(|(_, i)| i == "j == i"));
        let double = report.results.iter().find(|r| r.name == "double").unwrap();
        let ContractVerdict::Proved { inferred, .. } = &double.verdict else { unreachable!() };
        assert!(inferred.iter().any(|(_, i)| i == "i <= 9223372036854775807 && j == i * 2"), "{inferred:?}");
        if let Some(second) = cvc5 {
            let replayed = second.replay();
            assert!(replayed.asked > 0);
            assert!(replayed.against.is_empty(), "{:?}", replayed.against);
            assert!(replayed.open.is_empty(), "{:?}", replayed.open);
        }
    }

    #[test]
    fn inferred_loop_handles_offsets_and_prunes_unneeded_relations() {
        let prog = parse_prog(r#"
#[requires(n <= u64::MAX / 2)]
#[ensures(|result| result == 2 * n + 1)]
fn odd(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut j: u64 = 1;
    let mut copy: u64 = 0;
    while i < n { i += 1; j += 2; copy = i; }
    j
}

#[requires(n >= 3 && n <= 130)]
#[ensures(|r| r == (n - 3) * 2 + 1)]
fn shifted(n: u8) -> u8 {
    let mut i: u8 = 3;
    let mut j: u8 = 1;
    while i < n { i += 1; j += 2; }
    j
}

#[requires(n <= 240)]
#[ensures(|r| r == n + 15)]
fn equal_strides(n: u8) -> u8 {
    let mut i: u8 = 0;
    let mut j: u8 = 15;
    while i != n { i += 1; j += 1; }
    j
}
"#);
        let report = verify("offsets", &prog, &[]);
        assert_eq!(report.proved.len(), 3, "{:?}", report.results);
        for (name, relation) in [
            ("odd", "i <= 9223372036854775807 && j == i * 2 + 1"),
            ("shifted", "i >= 3 && i <= 130 && j == (i - 3) * 2 + 1"),
            ("equal_strides", "i <= 240 && j == i + 15"),
        ] {
            let r = report.results.iter().find(|r| r.name == name).unwrap();
            let ContractVerdict::Proved { inferred, .. } = &r.verdict else { unreachable!() };
            assert_eq!(inferred.len(), 2, "{inferred:?}");
            assert!(inferred.iter().any(|(_, fact)| fact == relation), "{inferred:?}");
        }
    }

    #[test]
    fn inferred_loop_checks_the_stride_origin_and_overflow() {
        let prog = parse_prog(r#"
#[ensures(|ret| ret == 8)]
fn wrong_stride() -> u8 {
    let mut i: u8 = 0;
    let mut j: u8 = 0;
    while i < 4 { i += 1; j += 3; }
    j
}

#[ensures(|ret| ret == 8)]
fn wrong_origin() -> u8 {
    let mut i: u8 = 0;
    let mut j: u8 = 1;
    while i < 4 { i += 1; j += 2; }
    j
}

#[ensures(|ret| ret == 0)]
fn too_far() -> u8 {
    let mut i: u8 = 0;
    let mut j: u8 = 0;
    while i < 2 { i += 1; j += 128; }
    0
}

#[ensures(|ret| ret == 0)]
fn offset_overflow() -> u8 {
    let mut i: u8 = 0;
    let mut j: u8 = 254;
    while i < 1 { i += 1; j += 2; }
    0
}
"#);
        let report = verify("test", &prog, &[]);
        for (name, expected) in [("wrong_stride", "ensures"), ("wrong_origin", "ensures"),
            ("too_far", "overflow"), ("offset_overflow", "overflow")] {
            let r = report.results.iter().find(|r| r.name == name).unwrap();
            assert!(matches!(r.verdict, ContractVerdict::Broken { kind, .. } if kind == expected), "{r:?}");
        }
    }

    #[test]
    fn inferred_loop_never_assumes_preservation_safety_or_progress() {
        let prog = parse_prog(r#"
#[ensures(|ret| ret == 3)]
fn overshoot() -> u8 {
    let mut i: u8 = 0;
    while i < 3 { i += 2; }
    i
}

#[ensures(|ret| ret == n)]
fn stalled(n: u8) -> u8 {
    let mut i: u8 = 0;
    while i < n { i += 0; }
    i
}

#[ensures(|ret| ret == n)]
fn overflow(n: u8) -> u8 {
    let mut i: u8 = 0;
    let mut x: u8 = 255;
    while i < n { i += 1; x += 1; }
    i
}

#[ensures(|ret| ret == 4)]
fn bad_rank() -> u8 {
    let mut i: u8 = 0;
    #[decreases(i)]
    while i < 4 { i += 1; }
    i
}
"#);
        let report = verify("test", &prog, &[]);
        assert!(report.proved.is_empty(), "{:?}", report.results);
        for (name, kind) in [("overshoot", "ensures"), ("bad_rank", "decreases")] {
            let result = report.results.iter().find(|r| r.name == name).unwrap();
            assert!(matches!(result.verdict, ContractVerdict::Broken { kind: k, .. } if k == kind), "{result:?}");
        }
    }

    #[test]
    fn invariant_loops_check_returns_breaks_and_the_zero_iteration_exit() {
        let src = r#"
#[ensures(|r| r == n)]
fn count(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    #[decreases(n - i)]
    loop {
        if i == n { return i; }
        i += 1;
    }
}

#[ensures(|r| r <= n)]
fn stop(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    #[decreases(n - i)]
    while i < n {
        if i == 7 { return i; }
        if i == 5 { break; }
        i += 1;
    }
    i
}

#[ensures(|r| r == n)]
fn bad_return(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    while i < n {
        if i == 1 { return i; }
        i += 1;
    }
    n
}

#[ensures(|r| r == n)]
fn bad_tail(n: u64) -> u64 {
    #[invariant(true)]
    while n > 0 { return n; }
    1
}
"#;
        let report = verify("test", &parse_prog(src), &[]);
        for name in ["count", "stop"] {
            assert!(report.proved.contains(name), "{name}: {:?}", report.results);
        }
        for name in ["bad_return", "bad_tail"] {
            let r = report.results.iter().find(|r| r.name == name).unwrap();
            assert!(matches!(r.verdict, ContractVerdict::Broken { kind: "ensures", .. }), "{r:?}");
        }
    }

    #[test]
    fn broken_loop_invariants_and_decreases_fail_cleanly() {
        let src = r#"
#[requires(n <= 100)]
#[ensures(|ret| ret == n)]
fn bad_entry(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i > 0)]
    while i < n {
        i += 1;
    }
    i
}

#[requires(n <= 100)]
#[ensures(|ret| ret == n)]
fn bad_preservation(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i == 0)]
    while i < n {
        i += 1;
    }
    i
}

#[requires(n <= 100)]
#[ensures(|ret| ret == n)]
fn bad_decreases(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    #[decreases(i)]
    while i < n {
        i += 1;
    }
    i
}
"#;
        let prog = parse_prog(src);
        let report = verify("test", &prog, &[]);
        assert!(report.proved.is_empty(), "none of the broken loops should prove: {:?}", report.results);
        let entry = report.results.iter().find(|r| r.name == "bad_entry").unwrap();
        assert!(matches!(&entry.verdict, ContractVerdict::Broken { kind: "invariant", reason, .. } if reason.contains("entry")), "unexpected bad_entry verdict: {:?}", entry.verdict);
        let pres = report.results.iter().find(|r| r.name == "bad_preservation").unwrap();
        assert!(matches!(&pres.verdict, ContractVerdict::Broken { kind: "invariant", reason, .. } if reason.contains("not preserved")), "unexpected bad_preservation verdict: {:?}", pres.verdict);
        let dec = report.results.iter().find(|r| r.name == "bad_decreases").unwrap();
        assert!(matches!(&dec.verdict, ContractVerdict::Broken { kind: "decreases", .. }), "unexpected bad_decreases verdict: {:?}", dec.verdict);
    }

    #[test]
    fn loop_invariant_attrs_are_stripped_zero_cost() {
        let src = r#"
#[requires(n <= 1000)]
#[ensures(|ret| ret == n)]
pub fn count_to(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i <= n)]
    #[decreases(n - i)]
    while i < n {
        i += 1;
    }
    i
}
"#;
        let prog = parse_prog(src);
        let native_rs = crate::gen::rust_items(&prog, Only::Native);
        let model_rs = crate::gen::rust_items(&prog, Only::Model);
        let fns_rs = crate::gen::functions(&prog).expect("functions");
        for out in [&native_rs, &model_rs, &fns_rs] {
            assert!(!out.contains("invariant"), "loop invariant attr must be stripped:\n{out}");
            assert!(!out.contains("decreases"), "loop decreases attr must be stripped:\n{out}");
            assert!(out.contains("while i < n"), "loop body must remain:\n{out}");
        }
        let stripped = strip_contract_attrs(src).expect("should strip raw .rs");
        assert!(!stripped.contains("invariant"));
        assert!(!stripped.contains("decreases"));
        assert_eq!(stripped.lines().count(), src.lines().count(), "line numbers must be preserved");
    }
}
