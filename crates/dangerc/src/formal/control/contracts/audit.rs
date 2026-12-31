//! Contract auditing: precondition ablation, tautological postcondition checks, and cheat probes.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

use super::super::eval::{ActiveContract, Eval, State, Ty, Val};
use super::super::solver::{self, Meter, Solver, Verdict};
use super::super::steps::populate_world;
use super::super::term::{Terms, T};
use super::super::vals::Vals;
use super::{ask_sat, collect_leaves, ordered_contracted_fns, verify, verify_one, ContractVerdict, Leaf, FN_WORK};
use crate::ast::{EnsuresClause, Program};
use crate::lexer::render;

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

fn remove_nth_requires(inner: &[crate::lexer::Token], method_name: &str, req_idx: usize) -> Option<crate::ast::Tokens> {
    let mut i = 0;
    while i < inner.len() {
        let attr_start = i;
        let mut req_spans = Vec::new();
        while inner.get(i).is_some_and(|t| t.is("#")) && inner.get(i + 1).is_some_and(|t| t.is("[")) {
            let group_start = i;
            let end = crate::sugar::matching_close(inner, i + 1)?;
            if inner.get(i + 2).is_some_and(|t| t.is("requires")) {
                req_spans.push((group_start, end + 1));
            }
            i = end + 1;
        }
        let mut k = i;
        if inner.get(k).is_some_and(|t| t.is("pub")) {
            k += 1;
            if inner.get(k).is_some_and(|t| t.is("(")) {
                k = crate::sugar::matching_close(inner, k)? + 1;
            }
        }
        while let Some(t) = inner.get(k) {
            if matches!(t.text.as_str(), "const" | "unsafe" | "async")
                && inner.get(k + 1).is_some_and(|n| matches!(n.text.as_str(), "fn" | "unsafe" | "async" | "extern"))
            {
                k += 1;
            } else if t.is("extern") {
                k += 1;
                if inner.get(k).is_some_and(|n| n.kind == crate::lexer::Kind::Literal) {
                    k += 1;
                }
            } else {
                break;
            }
        }
        let is_target = inner.get(k).is_some_and(|t| t.is("fn"))
            && inner.get(k + 1).is_some_and(|t| t.is(method_name));
        let mut depth = 0i32;
        let mut end = k;
        while let Some(t) = inner.get(end) {
            if t.kind != crate::lexer::Kind::Literal {
                if matches!(t.text.as_str(), "(" | "[" | "{") {
                    depth += 1;
                } else if matches!(t.text.as_str(), ")" | "]" | "}") {
                    depth -= 1;
                    if depth == 0 && t.is("}") {
                        end += 1;
                        break;
                    }
                } else if depth == 0 && t.is(";") {
                    end += 1;
                    break;
                }
            }
            end += 1;
        }
        if is_target {
            let (drop_start, drop_end) = *req_spans.get(req_idx)?;
            let mut out = inner[..drop_start].to_vec();
            out.extend_from_slice(&inner[drop_end..]);
            return Some(out);
        }
        if end <= attr_start {
            i = attr_start + 1;
        } else {
            i = end;
        }
    }
    None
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
    let verified_traits = if super::subtyping::present(program) {
        super::subtyping::check("audit", program, selected, &mut super::ContractReport::default())
    } else {
        super::subtyping::VerifiedTraits::default()
    };
    let mut results = Vec::new();

    for (fn_name, fn_line) in contracted {
        if !baseline.proved.contains(&fn_name) {
            continue;
        }
        let top_idx = program
            .rust_items
            .iter()
            .position(|i| i.keyword == "fn" && i.name.as_deref() == Some(fn_name.as_str()));
        let impl_loc = if top_idx.is_none() {
            program.rust_items.iter().enumerate().find_map(|(idx, item)| {
                let (ty, open, close) = super::super::steps::inherent_impl_ty(item)?;
                let prefix = format!("{ty}::");
                let method = fn_name.strip_prefix(&prefix)?;
                let parsed = crate::parser::parse_linked(item.body[open + 1..close].to_vec()).ok()?;
                let m = parsed.rust_items.into_iter().find(|m| m.keyword == "fn" && m.name.as_deref() == Some(method))?;
                Some((idx, open, close, method.to_owned(), m.contract))
            })
        } else {
            None
        };
        let contract = match (top_idx, &impl_loc) {
            (Some(idx), _) => &program.rust_items[idx].contract,
            (None, Some((_, _, _, _, c))) => c,
            (None, None) => continue,
        };

        // 1. Precondition ablation
        for (req_idx, req) in contract.requires.iter().enumerate() {
            let mut ablated = program.clone();
            if let Some(idx) = top_idx {
                ablated.rust_items[idx].contract.requires.remove(req_idx);
            } else if let Some((idx, open, close, method, _)) = &impl_loc {
                let orig = &program.rust_items[*idx].body;
                let Some(new_inner) = remove_nth_requires(&orig[open + 1..*close], method, req_idx) else {
                    continue;
                };
                let mut new_body = orig[..=*open].to_vec();
                new_body.extend(new_inner);
                new_body.extend_from_slice(&orig[*close..]);
                ablated.rust_items[*idx].body = new_body;
            }
            let expr_text = render(&req.expr);
            let without = verify_one(Path::new(""), &ablated, selected, &fn_name, fn_line, &baseline.proved, &verified_traits, &mut z3, guard);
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
                ContractVerdict::Undecided { reason, .. } => {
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
    let item = super::find_contracted_item(program, fn_name)?;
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
    let Some(item) = super::find_contracted_item(program, fn_name) else {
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
