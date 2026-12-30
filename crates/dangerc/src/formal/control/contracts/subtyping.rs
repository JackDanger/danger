//! Behavioral subtyping for local, monomorphic methods and associated functions.
//! Never register a trait proof as a summary of a free function.
use super::super::eval::parse_ty;
use super::super::syntax::{expression, statements, Expr, ExprKind, Item};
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
    ContractVerdict::Undecided { reason: reason.into(), cause: None }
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
        let unsupported = || undecided("expected a local impl Trait for Type with scalar inputs and results");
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
                Ok(z3) => pair(program, ty, &req, &got, z3, guard).unwrap_or_else(|| {
                    undecided("subtyping needs matching receivers, local scalar fields and arguments, and a scalar result expression")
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

// The entire receiver state must be visible. No aliases, deref coercions,
// interior mutability, conditional fields or attributes that can add fields.
fn receiver_fields(program: &Program, ty: &str) -> Option<Vec<(String, Ty)>> {
    let mut found = program.rust_items.iter().filter(|i| i.keyword == "struct" && i.name.as_deref() == Some(ty));
    let item = found.next()?;
    if found.next().is_some() || !item.attrs.is_empty() || item.only.is_some() {
        return None;
    }
    let bare = |tokens: &[Token]| usize::from(tokens.first().is_some_and(|t| t.is("pub")));
    let [keyword, name, tail @ ..] = &item.body[bare(&item.body)..] else { return None };
    if !keyword.is("struct") || !name.is(ty) {
        return None;
    }
    let mut fields = Vec::new();
    match tail {
        [semi] if semi.is(";") => Some(fields),
        [open, inner @ .., close] if open.is("{") && close.is("}") => {
            let mut names = BTreeSet::new();
            for field in crate::sugar::split_top(inner, ",").iter().filter(|p| !p.is_empty()) {
                let [name, colon, ty] = &field[bare(field)..] else { return None };
                if !name.is_ident() || !colon.is(":") || !names.insert(name.text.clone()) {
                    return None;
                }
                fields.push((name.text.clone(), scalar(ty)?));
            }
            Some(fields)
        }
        _ => None,
    }
}

fn receiver_field(e: &Expr) -> bool {
    matches!(&*e.kind, ExprKind::Field(base, _) if matches!(&*base.kind, ExprKind::Name(n) if n == "self"))
}

fn pure(e: &Expr, post: bool) -> bool {
    match &*e.kind {
        ExprKind::Int(..) | ExprKind::Bool(_) => true,
        ExprKind::Name(n) => n != "self",
        ExprKind::Field(..) => receiver_field(e),
        ExprKind::Call(name, args) if post && name == "old" => {
            matches!(args.as_slice(), [arg] if receiver_field(arg))
        }
        ExprKind::Unary('!' | '-', a) => pure(a, post),
        ExprKind::Binary(_, a, b) => pure(a, post) && pure(b, post),
        _ => false,
    }
}

fn supported_body(tokens: &[Token], line: u32, mutable: bool) -> Option<()> {
    let body = statements(tokens, line).ok()?;
    for stmt in &body.stmts {
        let Item::Expr(e) = stmt else { return None };
        let ExprKind::Assign(op, target, rhs) = &*e.kind else { return None };
        if !mutable || !matches!(op.as_str(), "" | "+" | "-" | "*") || !receiver_field(target) || !pure(rhs, false) {
            return None;
        }
    }
    pure(body.value.as_ref()?, false).then_some(())
}

fn function(item: &RustItem, declaration: bool, receiver: &str) -> Option<Function> {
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
    let mut mutable = false;
    for part in crate::sugar::split_top(&tokens[3..close], ",").iter().filter(|p| !p.is_empty()) {
        if params.is_empty() && part[0].is("&") {
            mutable = match &part[1..] {
                [s] if s.is("self") => false,
                [m, s] if m.is("mut") && s.is("self") => true,
                _ => return None,
            };
            params.push(("self".into(), mutable, Ty::Struct(receiver.into())));
            continue;
        }
        let [name, colon, ty] = part.as_slice() else { return None };
        if !name.is_ident() || name.is("self") || !colon.is(":") || !names.insert(name.text.clone()) {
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
        [open, body @ .., end] if !declaration && open.is("{") && end.is("}") => {
            supported_body(body, open.line, mutable)?;
            body.to_vec()
        }
        _ => return None,
    };
    for req in &item.contract.requires {
        if !pure(&expression(&req.expr, ret.line).ok()?, false) {
            return None;
        }
    }
    for ens in &item.contract.ensures {
        if ens.ret == "self" || !pure(&expression(&ens.expr, ret.line).ok()?, true) {
            return None;
        }
    }
    Some(Function { params, result: scalar(ret)?, body, module: None, contract: item.contract.clone(), proved_summary: false })
}

fn pair(
    program: &Program, receiver: &str, req: &RustItem, got: &RustItem, z3: &mut Solver, guard: Instant,
) -> Option<ContractVerdict> {
    let (a, b) = (function(req, true, receiver)?, function(got, false, receiver)?);
    let signature = |p: &(String, bool, Ty)| (p.1, p.2.clone());
    if a.result != b.result || !a.params.iter().map(signature).eq(b.params.iter().map(signature)) {
        return None;
    }
    let line = got.body[0].line;
    let mut terms = Terms::default();
    let mut world = populate_world(&Program::default(), &[], &BTreeSet::new(), &mut terms);
    if a.params.first().is_some_and(|p| p.0 == "self") {
        world.structs.insert(receiver.into(), receiver_fields(program, receiver)?);
    }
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
    // A mutable method returns both a scalar and the new receiver. Quantify
    // over the same arbitrary post-state in both guarantees, independently of
    // the input and of what this particular implementation happens to do.
    let after = if let Some((_, true, ty)) = a.params.first() {
        let v = eval.fresh(ty, "after_self");
        collect_leaves("after: self", &v, eval.terms, &mut leaves);
        Some(v)
    } else {
        None
    };
    let mut clauses = |f: &Function| {
        let scope: crate::formal::control::vals::Vals = f.params.iter().map(|p| p.0.clone()).zip(args.clone()).collect();
        let mut pre = Vec::new();
        let mut post = Vec::new();
        for r in &f.contract.requires {
            pre.push(eval.eval_clause_bool(&r.expr, scope.clone(), r.line).ok()?);
        }
        let pre = eval.terms.and(&pre);
        eval.path.push(pre);
        eval.old_scope = Some(scope.clone());
        for e in &f.contract.ensures {
            let mut scope = scope.clone();
            if let Some(after) = &after {
                scope.insert("self".into(), after.clone());
            }
            scope.insert(e.ret.clone(), result.clone());
            post.push(eval.eval_clause_bool(&e.expr, scope, e.line).ok()?);
        }
        eval.old_scope = None;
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
        verify_one_method(&text)
    }

    fn verify_one_method(text: &str) -> ContractVerdict {
        let program = crate::parser::parse(crate::lexer::lex(text).unwrap()).unwrap();
        let report = verify("subtyping", &program, &[]);
        assert_eq!(report.results.len(), 1, "{:?}", report.results);
        report.results.into_iter().next().unwrap().verdict
    }

    const COUNTER: &str = r#"
trait Step {
    #[requires(self.value < 100)]
    #[ensures(|r| self.value == old(self.value) + 1 && r == self.value && self.stamp == old(self.stamp))]
    fn step(&mut self) -> u8;
}
pub struct Counter { pub value: u8, stamp: u16 }
impl Step for Counter {
    #[requires(self.value < 255)]
    #[ensures(|r| r == old(self.value) + 1 && r == self.value && self.stamp == old(self.stamp))]
    fn step(&mut self) -> u8 { self.value += 1; self.value }
}
"#;

    #[test]
    fn receiver_fields_and_renamed_parameters_share_the_same_inputs() {
        let text = r#"
trait Limit {
    #[requires(x <= self.cap)]
    #[ensures(|r| r >= x)]
    fn apply(&self, x: u8) -> u8;
}
struct Fast { cap: u8 }
impl Limit for Fast {
    #[ensures(|r| r == self.cap)]
    fn apply(&self, y: u8) -> u8 { self.cap }
}
"#;
        let result = verify_one_method(text);
        assert!(matches!(result, ContractVerdict::Proved { .. }), "{result:?}");
        let rejects = text.replace("#[ensures(|r| r == self.cap)]", "#[requires(y < self.cap)]");
        let result = verify_one_method(&rejects);
        assert!(matches!(&result, ContractVerdict::Broken { kind: "subtyping", counterexample, .. }
            if counterexample.contains("self.cap")), "{result:?}");
    }

    #[test]
    fn mutable_receiver_must_prove_the_update_and_preserve_the_other_fields() {
        let result = verify_one_method(COUNTER);
        assert!(matches!(result, ContractVerdict::Proved { .. }), "{result:?}");
        let bad_body = COUNTER.replace("self.value += 1;", "self.value += 1; self.stamp = 0;");
        let result = verify_one_method(&bad_body);
        assert!(matches!(result, ContractVerdict::Broken { kind: "ensures", .. }), "{result:?}");
        // The real body preserves stamp. Its contract must guarantee that too.
        let weak = COUNTER.replace("r == self.value && self.stamp == old(self.stamp))]\n    fn step(&mut self) -> u8 {",
            "r == self.value)]\n    fn step(&mut self) -> u8 {");
        let result = verify_one_method(&weak);
        assert!(matches!(&result, ContractVerdict::Broken { kind: "subtyping", counterexample, .. }
            if counterexample.contains("after: self.stamp")), "{result:?}");
    }

    #[test]
    fn receivers_refuse_unknown_state_and_hidden_effects() {
        for text in [
            COUNTER.replace("pub struct Counter", "#[cfg(test)] pub struct Counter"),
            COUNTER.replace("stamp: u16", "stamp: Cell<u16>"),
            COUNTER.replace("stamp: u16", "stamp: Alias"),
            COUNTER.replace("self.value += 1;", "self.bump();"),
            COUNTER.replace("self.value += 1;", "let p = &mut self.value; *p += 1;"),
            COUNTER.replace("fn step(&mut self) -> u8 {", "fn step(&self) -> u8 {"),
            COUNTER.replace("&mut self", "&self"),
        ] {
            let result = verify_one_method(&text);
            assert!(matches!(result, ContractVerdict::Undecided { .. }), "{result:?} {text}");
        }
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
