//! Behavioral subtyping for local and cross-module traits, default methods, and verified
//! trait summaries usable by generic callers.
//! Never register a trait proof as a summary of a free function.
use super::super::eval::parse_ty;
use super::super::syntax::{expression, statements, Expr, ExprKind, Item};
use super::*;
use crate::ast::RustItem;
use crate::lexer::Token;

#[derive(Default, Clone)]
pub(super) struct VerifiedTraits {
    pub trait_methods: BTreeMap<(String, String), Function>,
    pub trait_fields: BTreeMap<String, Vec<(String, Ty)>>,
    pub impl_methods: BTreeMap<(String, String), Function>,
    pub aliases: BTreeMap<String, String>,
}

fn qualify(prefix: Option<&str>, name: &str) -> String {
    match prefix {
        Some(p) => format!("{p}::{name}"),
        None => name.to_owned(),
    }
}

fn is_cfg_test(attrs: &[Token]) -> bool {
    attrs.windows(4).any(|w| w[0].is("cfg") && w[1].is("(") && w[2].is("test") && w[3].is(")"))
}

fn mod_children(item: &RustItem) -> Vec<RustItem> {
    let tokens = if let Some(src) = &item.module_source {
        match crate::lexer::lex(src) {
            Ok(t) => t,
            Err(_) => return Vec::new(),
        }
    } else {
        let Some(open) = item.body.iter().position(|t| t.is("{")) else { return Vec::new() };
        let Some(close) = item.body.iter().rposition(|t| t.is("}")) else { return Vec::new() };
        item.body[open + 1..close].to_vec()
    };
    crate::parser::parse(tokens).map(|p| p.rust_items).unwrap_or_default()
}

fn collect_items(items: &[RustItem], prefix: Option<&str>, out: &mut Vec<(Option<String>, RustItem)>) {
    for item in items {
        if is_cfg_test(&item.attrs) || item.only == Some(crate::ast::Only::Native) {
            continue;
        }
        if item.keyword == "mod" {
            if let Some(name) = item.name.as_deref() {
                let next = qualify(prefix, name);
                let children = mod_children(item);
                collect_items(&children, Some(&next), out);
            }
            continue;
        }
        out.push((prefix.map(str::to_owned), item.clone()));
    }
}

pub(super) fn present(program: &Program) -> bool {
    let mut all = Vec::new();
    collect_items(&program.rust_items, None, &mut all);
    all.iter().any(|(_, item)| marked(item))
}

pub(super) fn present_traits(program: &Program) -> bool {
    let mut all = Vec::new();
    collect_items(&program.rust_items, None, &mut all);
    all.iter().any(|(_, item)| {
        marked(item)
            && (item.keyword == "trait" || super::super::steps::inherent_impl_ty(item).is_none())
    })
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
    for f in crate::parser::parse_linked(inner.to_vec()).ok()?.rust_items {
        if f.keyword != "fn" || out.insert(f.name.clone()?, f).is_some() {
            return None;
        }
    }
    Some(out)
}

fn undecided(reason: &str) -> ContractVerdict {
    ContractVerdict::Undecided { reason: reason.into(), cause: None }
}

fn resolve_path<'a, V>(
    raw: &str,
    prefix: Option<&str>,
    map: &'a BTreeMap<String, V>,
) -> Option<&'a String> {
    let clean = raw.strip_prefix("crate::").or_else(|| raw.strip_prefix("self::")).unwrap_or(raw);
    if clean.contains("::") {
        return map.get_key_value(clean).map(|(k, _)| k);
    }
    if let Some(p) = prefix {
        let local = format!("{p}::{clean}");
        if let Some((k, _)) = map.get_key_value(&local) {
            return Some(k);
        }
    }
    if let Some((k, _)) = map.get_key_value(clean) {
        return Some(k);
    }
    let suffix = format!("::{clean}");
    let mut hits = map.keys().filter(|k| k.ends_with(&suffix));
    let first = hits.next()?;
    if hits.next().is_some() { None } else { Some(first) }
}

fn contract_field_names(item: &RustItem) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    fn walk(e: &Expr, out: &mut BTreeSet<String>) {
        match &*e.kind {
            ExprKind::Field(base, f) if matches!(&*base.kind, ExprKind::Name(n) if n == "self") => {
                out.insert(f.clone());
            }
            ExprKind::Unary(_, a) => walk(a, out),
            ExprKind::Binary(_, a, b) => {
                walk(a, out);
                walk(b, out);
            }
            ExprKind::Call(_, args) => args.iter().for_each(|a| walk(a, out)),
            _ => {}
        }
    }
    for r in &item.contract.requires {
        if let Ok(e) = expression(&r.expr, r.line) {
            walk(&e, &mut out);
        }
    }
    for ens in &item.contract.ensures {
        if let Ok(e) = expression(&ens.expr, ens.line) {
            walk(&e, &mut out);
        }
    }
    out
}

pub(super) fn check(module: &str, program: &Program, selected: &[String], report: &mut ContractReport) -> VerifiedTraits {
    let mut verified = VerifiedTraits::default();
    let mut record = |id, line, verdict| record_verdict(report, module, program, selected, id, line, verdict);
    let mut all_items = Vec::new();
    collect_items(&program.rust_items, None, &mut all_items);
    // The local encoder treats primitive names as built-ins. Never use a
    // primitive interpretation if a declaration or import can shadow it.
    for (_, item) in &all_items {
        let shadow = match item.keyword.as_str() {
            "struct" | "type" | "enum" | "mod" | "trait" => item.name.as_deref().is_some_and(primitive),
            "use" => item.body.iter().any(|t| t.is("*") || primitive(&t.text)),
            _ => false,
        };
        if shadow {
            record("trait signatures".into(), item.body[0].line, undecided("a declaration or import may shadow a primitive type"));
            return verified;
        }
    }
    let mut traits: BTreeMap<String, RustItem> = BTreeMap::new();
    let mut structs: BTreeMap<String, Vec<RustItem>> = BTreeMap::new();
    for (prefix, item) in &all_items {
        if let Some(name) = item.name.as_deref() {
            let canon = qualify(prefix.as_deref(), name);
            match item.keyword.as_str() {
                "trait" => {
                    traits.insert(canon, item.clone());
                }
                "struct" => {
                    structs.entry(canon).or_default().push(item.clone());
                }
                _ => {}
            }
        }
    }

    let mut matched = BTreeSet::new();
    let mut trait_ok: BTreeMap<String, bool> = BTreeMap::new();
    let mut trait_fields_seen: BTreeMap<String, Option<Vec<(String, Ty)>>> = BTreeMap::new();
    let mut trait_reqs: BTreeMap<String, BTreeMap<String, RustItem>> = BTreeMap::new();

    let guard = Instant::now() + solver::hang_guard();
    let mut solver = Solver::start(guard);
    for (impl_prefix, item) in all_items.iter().filter(|(_, i)| i.keyword == "impl") {
        let header: Vec<_> = item.body.iter().take_while(|t| !t.is("{")).map(|t| t.text.as_str()).collect();
        let line = item.body[0].line;
        let unsupported = || undecided("expected a local impl Trait for Type with scalar inputs and results");
        let Some(for_pos) = header.iter().position(|t| *t == "for") else {
            if super::super::steps::inherent_impl_ty(item).is_some() && methods(item).is_some() {
                continue;
            }
            if marked(item) {
                record(format!("impl@{line}"), line, unsupported());
            }
            continue;
        };
        let raw_trait = header[1..for_pos].join("");
        let raw_ty = header[for_pos + 1..].join("");
        let canon_trait = resolve_path(&raw_trait, impl_prefix.as_deref(), &traits).cloned();
        let decl = canon_trait.as_ref().and_then(|k| traits.get(k));
        if !marked(item) && !decl.is_some_and(marked) {
            continue;
        }
        let (Some(canon_trait), Some(decl)) = (canon_trait, decl) else {
            record(format!("impl@{line}"), line, unsupported());
            continue;
        };
        let head: Vec<_> = decl.body.iter().take_while(|t| !t.is("{")).map(|t| t.text.as_str()).collect();
        let short_name = decl.name.as_deref().unwrap_or("");
        if head != ["trait", short_name] && head != ["pub", "trait", short_name] {
            record(format!("impl@{line}"), line, unsupported());
            trait_ok.insert(canon_trait, false);
            continue;
        }
        let canon_ty = resolve_path(&raw_ty, impl_prefix.as_deref(), &structs).cloned().unwrap_or_else(|| raw_ty.clone());
        matched.insert(canon_trait.clone());
        let ok_entry = trait_ok.entry(canon_trait.clone()).or_insert(true);
        let (Some(required), Some(mut offered)) = (methods(decl), methods(item)) else {
            record(format!("{canon_trait} for {canon_ty}"), line, unsupported());
            *ok_entry = false;
            continue;
        };
        trait_reqs.entry(canon_trait.clone()).or_insert_with(|| required.clone());
        let sibling_names: BTreeSet<String> = required.keys().cloned().collect();
        let mut needed_fields = BTreeSet::new();
        for req in required.values() {
            needed_fields.extend(contract_field_names(req));
        }
        let impl_struct_fields = structs
            .get(&canon_ty)
            .and_then(|list| receiver_fields_from(list));
        if !needed_fields.is_empty() {
            if let Some(all_f) = &impl_struct_fields {
                let subset: Option<Vec<(String, Ty)>> = needed_fields
                    .iter()
                    .map(|fname| all_f.iter().find(|(n, _)| n == fname).cloned())
                    .collect();
                if let Some(subset) = subset {
                    match trait_fields_seen.entry(canon_trait.clone()) {
                        std::collections::btree_map::Entry::Vacant(e) => {
                            e.insert(Some(subset));
                        }
                        std::collections::btree_map::Entry::Occupied(mut e) => {
                            if e.get().as_ref() != Some(&subset) {
                                e.insert(None);
                            }
                        }
                    }
                } else {
                    trait_fields_seen.insert(canon_trait.clone(), None);
                }
            } else {
                trait_fields_seen.insert(canon_trait.clone(), None);
            }
        } else {
            trait_fields_seen.entry(canon_trait.clone()).or_insert_with(|| Some(Vec::new()));
        }

        let mut proved_siblings: BTreeMap<String, Function> = BTreeMap::new();
        let mut defaults = Vec::new();
        for (method, req) in &required {
            let id = format!("<{canon_ty} as {canon_trait}>::{method}");
            let Some(got) = offered.remove(method) else {
                if req.body.last().is_some_and(|t| t.is("}")) {
                    defaults.push((method.clone(), req.clone()));
                } else {
                    record(id, line, undecided("missing explicit implementation of a trait method"));
                    *ok_entry = false;
                }
                continue;
            };
            if req.contract.is_empty() && got.contract.is_empty() {
                continue;
            }
            let verdict = match (&mut solver, &impl_struct_fields) {
                (Ok(z3), Some(fields)) => pair_with_fields(fields, &canon_ty, req, &got, z3, guard).unwrap_or_else(|| {
                    undecided("subtyping needs matching receivers, local scalar fields and arguments, and a scalar result expression")
                }),
                (Ok(z3), None) => pair_with_fields(&[], &canon_ty, req, &got, z3, guard).unwrap_or_else(|| {
                    undecided("subtyping needs matching receivers, local scalar fields and arguments, and a scalar result expression")
                }),
                (Err(halt), _) => undecided(&halt.to_string()),
            };
            let passed = matches!(verdict, ContractVerdict::Proved { .. });
            if passed {
                if let Some(mut summary) = function(req, true, &canon_ty, &sibling_names) {
                    summary.proved_summary = true;
                    proved_siblings.insert(method.clone(), summary.clone());
                    verified.impl_methods.insert((canon_ty.clone(), method.clone()), summary);
                }
            } else {
                *ok_entry = false;
            }
            record(id, got.body[0].line, verdict);
        }
        for (method, req) in defaults {
            let id = format!("<{canon_ty} as {canon_trait}>::{method}");
            if req.contract.is_empty() {
                continue;
            }
            let verdict = match (&mut solver, &impl_struct_fields) {
                (Ok(z3), Some(fields)) => verify_default(fields, &canon_ty, &method, &req, &sibling_names, &proved_siblings, z3, guard)
                    .unwrap_or_else(|| undecided("default trait method uses unsupported receiver or call syntax")),
                (Ok(z3), None) => verify_default(&[], &canon_ty, &method, &req, &sibling_names, &proved_siblings, z3, guard)
                    .unwrap_or_else(|| undecided("default trait method uses unsupported receiver or call syntax")),
                (Err(halt), _) => undecided(&halt.to_string()),
            };
            if matches!(verdict, ContractVerdict::Proved { .. }) {
                if let Some(mut summary) = function(&req, true, &canon_ty, &sibling_names) {
                    summary.proved_summary = true;
                    verified.impl_methods.insert((canon_ty.clone(), method.clone()), summary);
                }
            } else {
                *ok_entry = false;
            }
            record(id, req.body[0].line, verdict);
        }
        if !offered.is_empty() {
            record(format!("{canon_trait} for {canon_ty}"), line, unsupported());
            *ok_entry = false;
        }
    }
    for (canon_trait, item) in &traits {
        if marked(item) && !matched.contains(canon_trait) {
            let name = item.name.as_deref().unwrap_or("trait");
            record(format!("trait {name}"), item.body[0].line, undecided("no matching local implementation to verify"));
        }
    }

    let mut short_counts: BTreeMap<String, usize> = BTreeMap::new();
    for (canon_trait, ok) in &trait_ok {
        if !*ok {
            continue;
        }
        let Some(Some(fields)) = trait_fields_seen.get(canon_trait) else {
            continue;
        };
        let Some(reqs) = trait_reqs.get(canon_trait) else {
            continue;
        };
        let siblings: BTreeSet<String> = reqs.keys().cloned().collect();
        let trait_receiver = format!("__trait::{canon_trait}");
        verified.trait_fields.insert(canon_trait.clone(), fields.clone());
        for (method, req) in reqs {
            if let Some(mut summary) = function(req, true, &trait_receiver, &siblings) {
                summary.proved_summary = true;
                verified.trait_methods.insert((canon_trait.clone(), method.clone()), summary);
            }
        }
        let short = canon_trait.rsplit("::").next().unwrap_or(canon_trait).to_owned();
        *short_counts.entry(short).or_default() += 1;
    }
    for (canon_trait, ok) in &trait_ok {
        if *ok && verified.trait_fields.contains_key(canon_trait) {
            let short = canon_trait.rsplit("::").next().unwrap_or(canon_trait);
            if short_counts.get(short) == Some(&1) && short != canon_trait {
                verified.aliases.insert(short.to_owned(), canon_trait.clone());
            }
        }
    }
    verified
}

fn primitive(name: &str) -> bool {
    matches!(name, "bool" | "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64")
}

fn scalar(t: &Token) -> Option<Ty> {
    primitive(&t.text).then(|| parse_ty(&t.text))
}

// The entire receiver state must be visible. No aliases, deref coercions,
// interior mutability, conditional fields or attributes that can add fields.
fn receiver_fields_from(items: &[RustItem]) -> Option<Vec<(String, Ty)>> {
    let [item] = items else { return None };
    if !item.attrs.is_empty() || item.only.is_some() {
        return None;
    }
    let ty = item.name.as_deref()?;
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

fn is_sibling_call(e: &Expr, siblings: &BTreeSet<String>) -> bool {
    matches!(&*e.kind, ExprKind::Method(base, m, args) if matches!(&*base.kind, ExprKind::Name(n) if n == "self") && siblings.contains(m) && args.iter().all(|a| pure(a, false)))
}

fn supported_body(tokens: &[Token], line: u32, mutable: bool, siblings: &BTreeSet<String>) -> Option<()> {
    let body = statements(tokens, line).ok()?;
    for stmt in &body.stmts {
        let Item::Expr(e) = stmt else { return None };
        match &*e.kind {
            ExprKind::Assign(op, target, rhs) => {
                if !mutable || !matches!(op.as_str(), "" | "+" | "-" | "*") || !receiver_field(target) || !pure(rhs, false) {
                    return None;
                }
            }
            _ if mutable && is_sibling_call(e, siblings) => {}
            _ => return None,
        }
    }
    let val = body.value.as_ref()?;
    (pure(val, false) || is_sibling_call(val, siblings)).then_some(())
}

fn function(item: &RustItem, declaration: bool, receiver: &str, siblings: &BTreeSet<String>) -> Option<Function> {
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
        [open, body @ .., end] if open.is("{") && end.is("}") => {
            supported_body(body, open.line, mutable, siblings)?;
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
    Some(Function {
        params,
        result: scalar(ret)?,
        body,
        module: None,
        contract: item.contract.clone(),
        proved_summary: false,
        type_params: BTreeMap::new(),
    })
}

#[allow(clippy::too_many_arguments)]
fn verify_default(
    fields: &[(String, Ty)],
    receiver: &str,
    method: &str,
    req: &RustItem,
    siblings: &BTreeSet<String>,
    proved_siblings: &BTreeMap<String, Function>,
    z3: &mut Solver,
    guard: Instant,
) -> Option<ContractVerdict> {
    let f = function(req, true, receiver, siblings)?;
    if f.body.is_empty() {
        return None;
    }
    let line = req.body[0].line;
    let mut terms = Terms::default();
    let mut world = populate_world(&Program::default(), &[], &BTreeSet::new(), &mut terms);
    if f.params.first().is_some_and(|p| p.0 == "self") {
        world.structs.insert(receiver.into(), fields.to_vec());
    }
    for (m, sib) in proved_siblings {
        if m != method {
            world.impl_methods.insert((receiver.into(), m.clone()), sib.clone());
        }
    }
    Some(verify_fn(&world, &f, method, line, &mut terms, z3, guard))
}

fn pair_with_fields(
    fields: &[(String, Ty)],
    receiver: &str,
    req: &RustItem,
    got: &RustItem,
    z3: &mut Solver,
    guard: Instant,
) -> Option<ContractVerdict> {
    let no_siblings = BTreeSet::new();
    let (a, b) = (function(req, true, receiver, &no_siblings)?, function(got, false, receiver, &no_siblings)?);
    let signature = |p: &(String, bool, Ty)| (p.1, p.2.clone());
    if a.result != b.result || !a.params.iter().map(signature).eq(b.params.iter().map(signature)) {
        return None;
    }
    let line = got.body[0].line;
    let mut terms = Terms::default();
    let mut world = populate_world(&Program::default(), &[], &BTreeSet::new(), &mut terms);
    if a.params.first().is_some_and(|p| p.0 == "self") {
        if fields.is_empty() && (!contract_field_names(req).is_empty() || !contract_field_names(got).is_empty()) {
            return None;
        }
        world.structs.insert(receiver.into(), fields.to_vec());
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
    fn generic_caller_uses_verified_trait_summary_and_tracks_receiver_updates() {
        let text = r#"
mod api {
    pub trait Tick {
        #[requires(self.count < 100)]
        #[ensures(|r| self.count == old(self.count) + 1 && r == self.count)]
        fn tick(&mut self) -> u8;

        #[requires(self.count < 99)]
        #[ensures(|r| self.count == old(self.count) + 2 && r == self.count)]
        fn tick_twice(&mut self) -> u8 {
            self.tick();
            self.tick()
        }
    }

    pub struct Clock {
        pub count: u8,
    }

    impl Tick for Clock {
        #[requires(self.count < 255)]
        #[ensures(|r| r == old(self.count) + 1 && self.count == r)]
        fn tick(&mut self) -> u8 {
            self.count += 1;
            self.count
        }
    }
}

#[requires(c.count < 99)]
#[ensures(|r| c.count == old(c.count) + 2 && r == c.count)]
fn advance_two<T: api::Tick>(c: &mut T) -> u8 {
    c.tick();
    c.tick()
}

#[requires(c.count < 99)]
#[ensures(|r| c.count == old(c.count) + 2 && r == c.count)]
fn advance_default<T: api::Tick>(c: &mut T) -> u8 {
    c.tick_twice()
}

#[requires(c.count < 100)]
fn advance_too_far<T: api::Tick>(c: &mut T) -> u8 {
    c.tick();
    c.tick()
}
"#;
        let program = crate::parser::parse(crate::lexer::lex(text).unwrap()).unwrap();
        let report = verify("generic_traits", &program, &[]);
        assert!(report.proved.contains("<api::Clock as api::Tick>::tick"), "{:?}", report.results);
        assert!(report.proved.contains("<api::Clock as api::Tick>::tick_twice"), "{:?}", report.results);
        assert!(report.proved.contains("advance_two"), "{:?}", report.results);
        assert!(report.proved.contains("advance_default"), "{:?}", report.results);
        let bad = report.results.iter().find(|r| r.name == "advance_too_far").unwrap();
        assert!(
            matches!(&bad.verdict, ContractVerdict::Broken { kind: "precondition", counterexample, .. } if counterexample.contains("c.count = 99")),
            "{bad:?}"
        );

        let assoc = r#"
trait Limit {
    #[requires(x <= 100)]
    #[ensures(|r| r >= x)]
    fn apply(x: u8) -> u8;
}
struct Fast;
impl Limit for Fast {
    #[ensures(|r| r == x)]
    fn apply(x: u8) -> u8 { x }
}
#[requires(x <= 100)]
#[ensures(|r| r >= x)]
fn ok_limit<T: Limit>(x: u8) -> u8 { T::apply(x) }
#[requires(x <= 150)]
fn bad_limit<T: Limit>(x: u8) -> u8 { T::apply(x) }
"#;
        let report = verify("assoc", &crate::parser::parse(crate::lexer::lex(assoc).unwrap()).unwrap(), &[]);
        assert!(report.proved.contains("ok_limit"), "{:?}", report.results);
        let bad = report.results.iter().find(|r| r.name == "bad_limit").unwrap();
        assert!(matches!(bad.verdict, ContractVerdict::Broken { kind: "precondition", .. }), "{bad:?}");

        let broken_trait = r#"
trait Bad {
    #[requires(x < 10)]
    #[ensures(|r| r == x + 1)]
    fn f(x: u8) -> u8;
}
struct Wrong;
impl Bad for Wrong {
    #[requires(x < 10)]
    #[ensures(|r| r == x + 1)]
    fn f(x: u8) -> u8 { x }
}
#[requires(x < 10)]
#[ensures(|r| r == x + 1)]
fn caller<T: Bad>(x: u8) -> u8 { T::f(x) }
"#;
        let report = verify("broken", &crate::parser::parse(crate::lexer::lex(broken_trait).unwrap()).unwrap(), &[]);
        assert!(!report.proved.contains("caller"), "{:?}", report.results);
        let caller = report.results.iter().find(|r| r.name == "caller").unwrap();
        assert!(matches!(caller.verdict, ContractVerdict::Undecided { .. }), "{caller:?}");
    }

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
