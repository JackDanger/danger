//! Behavioral subtyping for local, monomorphic associated functions.
//! Never register a trait proof as a summary of a free function.
use super::super::eval::parse_ty;
use super::super::syntax::{expression, Expr, ExprKind};
use super::*;
use crate::ast::RustItem;
use crate::lexer::Token;

pub(super) fn present(program: &Program) -> bool {
    program.rust_items.iter().any(marked)
}

fn marked(item: &RustItem) -> bool {
    matches!(item.keyword.as_str(), "trait" | "impl")
        && item
            .body
            .windows(3)
            .any(|w| w[0].is("#") && w[1].is("[") && matches!(w[2].text.as_str(), "requires" | "ensures" | "decreases" | "antt_proof"))
}

fn methods(item: &RustItem) -> Option<BTreeMap<String, RustItem>> {
    if !item.attrs.is_empty() || item.only.is_some() {
        return None;
    }
    let i = item.body.iter().position(|t| t.is("{"))?;
    let inner = &item.body[i + 1..item.body.len() - 1];
    let mut out = BTreeMap::new();
    for f in crate::parser::parse(inner.to_vec()).ok()?.rust_items {
        if f.keyword != "fn" || out.insert(f.name.clone()?, f).is_some() {
            return None;
        }
    }
    Some(out)
}

fn undecided(reason: &str) -> ContractVerdict {
    ContractVerdict::Undecided { reason: reason.into() }
}

pub(super) fn check(module: &str, program: &Program, selected: &[String], report: &mut ContractReport) {
    let mut record = |id, line, verdict| record_verdict(report, module, program, selected, id, line, verdict);
    // The local encoder treats primitive names as built-ins. Never use a
    // primitive interpretation if a declaration or import can shadow it.
    for item in &program.rust_items {
        let shadow = match item.keyword.as_str() {
            "struct" | "type" | "enum" | "mod" | "trait" => item.name.as_deref().is_some_and(primitive),
            "use" => item.body.iter().any(|t| t.is("*") || primitive(&t.text)),
            _ => false,
        };
        if shadow {
            record("trait signatures".into(), item.body[0].line, undecided("a declaration or import may shadow a primitive type"));
            return;
        }
    }
    let mut matched = BTreeSet::new();
    let guard = Instant::now() + solver::hang_guard();
    let mut solver = Solver::start(guard);
    for item in program.rust_items.iter().filter(|i| i.keyword == "impl") {
        let header: Vec<_> = item.body.iter().take_while(|t| !t.is("{")).map(|t| t.text.as_str()).collect();
        let line = item.body[0].line;
        let unsupported = || undecided("expected a local impl Trait for Type with scalar associated functions");
        let decls: Vec<_> =
            program.rust_items.iter().filter(|t| t.keyword == "trait" && t.name.as_deref().is_some_and(|n| header.contains(&n))).collect();
        if !marked(item) && !decls.iter().any(|t| marked(t)) {
            continue;
        }
        let (["impl", name, "for", ty], [decl]) = (header.as_slice(), decls.as_slice()) else {
            record(format!("impl@{line}"), line, unsupported());
            continue;
        };
        let head: Vec<_> = decl.body.iter().take_while(|t| !t.is("{")).map(|t| t.text.as_str()).collect();
        if head != ["trait", *name] && head != ["pub", "trait", *name] {
            record(format!("impl@{line}"), line, unsupported());
            continue;
        }
        matched.insert(*name);
        let (Some(required), Some(mut offered)) = (methods(decl), methods(item)) else {
            record(format!("{name} for {ty}"), line, unsupported());
            continue;
        };
        for (method, req) in required {
            let id = format!("<{ty} as {name}>::{method}");
            let Some(got) = offered.remove(&method) else {
                record(id, line, undecided("missing explicit implementation of a trait method"));
                continue;
            };
            if req.contract.is_empty() && got.contract.is_empty() {
                continue;
            }
            let verdict = match &mut solver {
                Ok(z3) => pair(&req, &got, z3, guard).unwrap_or_else(|| {
                    undecided("subtyping supports scalar associated functions with pure expression bodies and predicates")
                }),
                Err(halt) => undecided(&halt.to_string()),
            };
            record(id, got.body[0].line, verdict);
        }
        if !offered.is_empty() {
            record(format!("{name} for {ty}"), line, unsupported());
        }
    }
    for item in program.rust_items.iter().filter(|i| i.keyword == "trait" && marked(i)) {
        let name = item.name.as_deref().unwrap_or("trait");
        if !matched.contains(name) {
            record(format!("trait {name}"), item.body[0].line, undecided("no matching local implementation to verify"));
        }
    }
}

fn primitive(name: &str) -> bool {
    matches!(name, "bool" | "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64")
}

fn scalar(t: &Token) -> Option<Ty> {
    primitive(&t.text).then(|| parse_ty(&t.text))
}

fn pure(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Int(..) | ExprKind::Bool(_) | ExprKind::Name(_) => true,
        ExprKind::Unary('!' | '-', a) => pure(a),
        ExprKind::Binary(_, a, b) => pure(a) && pure(b),
        _ => false,
    }
}

fn function(item: &RustItem, declaration: bool) -> Option<Function> {
    if !item.attrs.is_empty() || item.only.is_some() || !item.contract.decreases.is_empty() || item.contract.antt_proof.is_some() {
        return None;
    }
    let tokens = &item.body;
    if !tokens.first()?.is("fn") || !tokens.get(2)?.is("(") {
        return None;
    }
    let close = crate::sugar::matching_close(tokens, 2)?;
    let mut params = Vec::new();
    let mut names = BTreeSet::new();
    for part in crate::sugar::split_top(&tokens[3..close], ",").iter().filter(|p| !p.is_empty()) {
        let [name, colon, ty] = part.as_slice() else { return None };
        if !name.is_ident() || !colon.is(":") || !names.insert(name.text.clone()) {
            return None;
        }
        params.push((name.text.clone(), false, scalar(ty)?));
    }
    let [arrow, ret, tail @ ..] = &tokens[close + 1..] else { return None };
    if !arrow.is("->") {
        return None;
    }
    let body = match tail {
        [end] if declaration && end.is(";") => Vec::new(),
        [open, body @ .., end] if !declaration && open.is("{") && end.is("}") && pure(&expression(body, open.line).ok()?) => body.to_vec(),
        _ => return None,
    };
    for clause in item.contract.requires.iter().map(|r| &r.expr).chain(item.contract.ensures.iter().map(|e| &e.expr)) {
        if !pure(&expression(clause, ret.line).ok()?) {
            return None;
        }
    }
    Some(Function { params, result: scalar(ret)?, body, module: None, contract: item.contract.clone(), proved_summary: false })
}

fn pair(req: &RustItem, got: &RustItem, z3: &mut Solver, guard: Instant) -> Option<ContractVerdict> {
    let (a, b) = (function(req, true)?, function(got, false)?);
    if a.result != b.result || !a.params.iter().map(|p| &p.2).eq(b.params.iter().map(|p| &p.2)) {
        return None;
    }
    let line = got.body[0].line;
    let mut terms = Terms::default();
    let world = populate_world(&Program::default(), &[], &BTreeSet::new(), &mut terms);
    let mut eval = Eval::new(&world, &mut terms, State::default());
    let mut leaves = Vec::new();
    let args: Vec<_> = a
        .params
        .iter()
        .map(|(name, _, ty)| {
            let v = eval.fresh(ty, name);
            collect_leaves(name, &v, eval.terms, &mut leaves);
            v
        })
        .collect();
    let result = eval.fresh(&a.result, "result");
    collect_leaves("result", &result, eval.terms, &mut leaves);
    let mut clauses = |f: &Function| {
        let scope: BTreeMap<_, _> = f.params.iter().map(|p| p.0.clone()).zip(args.clone()).collect();
        let mut pre = Vec::new();
        let mut post = Vec::new();
        for r in &f.contract.requires {
            pre.push(eval.eval_clause_bool(&r.expr, scope.clone(), r.line).ok()?);
        }
        let pre = eval.terms.and(&pre);
        eval.path.push(pre);
        for e in &f.contract.ensures {
            let mut scope = scope.clone();
            scope.insert(e.ret.clone(), result.clone());
            post.push(eval.eval_clause_bool(&e.expr, scope, e.line).ok()?);
        }
        eval.path.pop();
        Some((pre, eval.terms.and(&post)))
    };
    let (pre, post) = clauses(&a)?;
    let (accepts, provides) = clauses(&b)?;
    let meter = Meter::new(solver::scale(FN_WORK), guard);
    // Reject partial predicates rather than proving implications using wrapped values.
    for site in &eval.sites {
        if !matches!(ask_sat(eval.terms, z3, &[], Some(site.when), &leaves, &[], &meter), Ok(Verdict::Unsat)) {
            return Some(undecided("a trait or impl predicate may panic or overflow"));
        }
    }
    if !matches!(ask_sat(eval.terms, z3, &[pre], None, &leaves, &[], &meter), Ok(Verdict::Sat)) {
        return Some(undecided("the trait preconditions were not shown satisfiable"));
    }
    let rejects = eval.terms.not(accepts);
    let misses = eval.terms.not(post);
    for (bad, reason) in [
        (eval.terms.and(&[pre, rejects]), "implementation requires more than the trait"),
        (eval.terms.and(&[pre, provides, misses]), "implementation guarantees less than the trait"),
    ] {
        match ask_sat(eval.terms, z3, &[], Some(bad), &leaves, &[], &meter) {
            Ok(Verdict::Unsat) => {}
            Ok(Verdict::Sat) => {
                return Some(ContractVerdict::Broken {
                    kind: "subtyping",
                    line,
                    reason: reason.into(),
                    counterexample: extract_counterexample(z3, eval.terms, &leaves, &[], &[], None),
                })
            }
            _ => return Some(undecided("solver could not decide trait subtyping")),
        }
    }
    Some(verify_fn(&world, &b, got.name.as_deref()?, line, &mut terms, z3, guard))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prove(implementation: &str) -> ContractVerdict {
        let text = format!(
            "trait Limit {{
            #[requires(x <= 100)] #[ensures(|r| r >= x)]
            fn apply(x: u8) -> u8;
        }}
        struct Fast;
        impl Limit for Fast {{ {implementation} }}"
        );
        let program = crate::parser::parse(crate::lexer::lex(&text).unwrap()).unwrap();
        let report = verify("subtyping", &program, &[]);
        assert_eq!(report.results.len(), 1, "{:?}", report.results);
        report.results.into_iter().next().unwrap().verdict
    }

    #[test]
    fn a_type_alias_cannot_change_the_meaning_of_a_trait_signature() {
        let text = "type u8 = u16;
            trait Limit { #[ensures(|r| r <= 255)] fn f(x: u8) -> u8; }
            struct Fast;
            impl Limit for Fast { #[ensures(|r| r == x)] fn f(x: u8) -> u8 { x } }";
        let program = crate::parser::parse(crate::lexer::lex(text).unwrap()).unwrap();
        let report = verify("subtyping", &program, &[]);
        assert!(matches!(report.results[0].verdict, ContractVerdict::Undecided { .. }));
    }

    #[test]
    fn a_weaker_requirement_and_stronger_guarantee_are_substitutable() {
        let result = prove("#[requires(y <= 200)] #[ensures(|v| v == y)] fn apply(y: u8) -> u8 { y }");
        assert!(matches!(result, ContractVerdict::Proved { .. }), "{result:?}");
    }

    #[test]
    fn postconditions_are_defined_under_their_own_preconditions() {
        let result = prove("#[requires(y < 255)] #[ensures(|v| v == y + 1)] fn apply(y: u8) -> u8 { y + 1 }");
        assert!(matches!(result, ContractVerdict::Proved { .. }), "{result:?}");
    }

    #[test]
    fn a_method_must_accept_every_trait_input() {
        let result = prove("#[requires(y < 100)] #[ensures(|v| v == y)] fn apply(y: u8) -> u8 { y }");
        assert!(
            matches!(&result, ContractVerdict::Broken { kind: "subtyping", counterexample, .. } if counterexample.contains("x = 100")),
            "{result:?}"
        );
    }

    #[test]
    fn the_implementation_contract_must_imply_the_trait_postcondition_for_any_result() {
        let result = prove("#[ensures(|v| v <= y)] fn apply(y: u8) -> u8 { y }");
        assert!(
            matches!(&result, ContractVerdict::Broken { kind: "subtyping", reason, .. } if reason.contains("guarantees less")),
            "{result:?}"
        );
    }

    #[test]
    fn an_invalid_body_cannot_hide_behind_a_strong_guarantee() {
        let result = prove("#[ensures(|v| v == y)] fn apply(y: u8) -> u8 { 0 }");
        assert!(matches!(result, ContractVerdict::Broken { kind: "ensures", .. }), "{result:?}");
    }

    #[test]
    fn subtyping_refuses_unsupported_signatures_and_partial_predicates() {
        for implementation in [
            "#[ensures(|v| v == y)] fn apply(&self, y: u8) -> u8 { y }",
            "#[ensures(|v| v == y + 1)] fn apply(y: u8) -> u8 { y + 1 }",
            "#[ensures(|v| v == y)] fn apply(y: u8) -> u8 { unsafe { y } }",
        ] {
            let result = prove(implementation);
            assert!(matches!(result, ContractVerdict::Undecided { .. }), "{result:?}");
        }
    }
}
