//! Passes read-only fixed-size array parameters of model helper functions by reference (`&[T; N]`)
//! instead of by value, avoiding large `memcpy`s on every call (e.g. a spec's 4.4 KB state array
//! copied into every guard helper).
//!
//! Runs only on the checker's cloned `Program` in `model::generated` so native builds and
//! `danger emit --functions` keep the user's exact signatures.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::*;
use crate::lexer::{Kind, Token};
use crate::rename::group_end;
use crate::sugar::split_top;

struct FnCandidate {
    name: String,
    arity: usize,
    body_open: usize,
    body_close: usize,
    /// `(param_index, param_name, token_index_of_opening_bracket_in_item_body)`
    array_params: Vec<(usize, String, usize)>,
}

const SAFE_METHODS: &[&str] = &[
    "len", "is_empty", "iter", "first", "last", "get", "contains", "as_slice", "windows", "chunks",
];

const ASSIGN_OPS: &[&str] = &["=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="];

/// Rewrites read-only `[T; N]` parameters of eligible top-level `fn` items in `program` to
/// `&[T; N]` and wraps the corresponding call arguments across `program` and `constraints` in
/// `&(arg)`.
pub fn rewrite(program: &mut Program, constraints: &mut [Tokens]) {
    let candidates = collect_candidates(program);
    if candidates.is_empty() {
        return;
    }

    // Count top-level item names to avoid any ambiguous/duplicate names.
    let mut name_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for item in &program.rust_items {
        if let Some(name) = item.name.as_deref() {
            *name_counts.entry(name).or_default() += 1;
        }
    }

    let mut eligible: BTreeMap<String, FnCandidate> = candidates
        .into_iter()
        .filter(|c| name_counts.get(c.name.as_str()).copied().unwrap_or(0) == 1)
        .map(|c| (c.name.clone(), c))
        .collect();
    if eligible.is_empty() {
        return;
    }

    // Exclude any candidate function that is used as a value (e.g. function pointer), shadowed by
    // a local/param/item, or called with a mismatched arity.
    let mut excluded = BTreeSet::new();
    for_each_program_tokens(program, constraints, |tokens, defining_fn| {
        check_fn_uses(tokens, defining_fn, &eligible, &mut excluded);
    });
    for name in excluded {
        eligible.remove(&name);
    }
    if eligible.is_empty() {
        return;
    }

    // Fixed-point: keep only array parameters whose every use in the function body is read-only
    // and valid when the parameter has type `&[T; N]` instead of `[T; N]`.
    let mut by_ref: BTreeMap<String, BTreeSet<usize>> = eligible
        .iter()
        .map(|(name, c)| (name.clone(), c.array_params.iter().map(|(i, _, _)| *i).collect()))
        .collect();

    let fn_bodies: BTreeMap<String, Tokens> = program
        .rust_items
        .iter()
        .filter_map(|item| {
            let name = item.name.as_ref()?;
            let c = eligible.get(name)?;
            Some((name.clone(), item.body[c.body_open + 1..c.body_close - 1].to_vec()))
        })
        .collect();

    loop {
        let mut changed = false;
        let names: Vec<String> = by_ref.keys().cloned().collect();
        for name in names {
            let Some(body) = fn_bodies.get(&name) else { continue };
            let Some(c) = eligible.get(&name) else { continue };
            let current: Vec<usize> = by_ref.get(&name).into_iter().flatten().copied().collect();
            for idx in current {
                let pname = c.array_params.iter().find(|(i, _, _)| *i == idx).map(|(_, p, _)| p.as_str()).unwrap();
                if !is_read_only_ref_safe(body, pname, &by_ref) {
                    if let Some(set) = by_ref.get_mut(&name) {
                        set.remove(&idx);
                    }
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    by_ref.retain(|_, s| !s.is_empty());
    if by_ref.is_empty() {
        return;
    }

    // 1. Rewrite all call sites across the program and constraints.
    for_each_program_tokens_mut(program, constraints, |tokens| {
        rewrite_calls(tokens, &by_ref);
    });

    // 2. Rewrite parameter types `[T; N]` -> `&[T; N]` in the defining `fn` signatures.
    for item in &mut program.rust_items {
        let Some(name) = item.name.as_deref() else { continue };
        let Some(indices) = by_ref.get(name) else { continue };
        // Re-locate the signature in `item.body` (calls inside the body may have shifted indices
        // after `{`, while tokens before `{` are untouched; re-parsing keeps it exact).
        let Some(c) = parse_fn_candidate(item) else { continue };
        let mut insert_at: Vec<usize> = c
            .array_params
            .iter()
            .filter(|(idx, _, _)| indices.contains(idx))
            .map(|(_, _, pos)| *pos)
            .collect();
        insert_at.sort_unstable();
        for pos in insert_at.into_iter().rev() {
            let line = item.body[pos].line;
            item.body.insert(pos, Token { kind: Kind::Punct, text: "&".into(), line });
        }
    }
}

/// Whether `guard` mentions identifier `var` (outside field/method access).
pub fn mentions_ident(tokens: &[Token], var: &str) -> bool {
    for (i, t) in tokens.iter().enumerate() {
        if t.is_ident() && t.text == var {
            let prev = i.checked_sub(1).map(|j| tokens[j].text.as_str());
            if matches!(prev, Some("." | "::")) {
                continue;
            }
            if tokens.get(i + 1).is_some_and(|n| n.is(":")) {
                continue;
            }
            return true;
        }
    }
    false
}

/// Whether a spec action's `guard` can read spec variable `var` through `let var = &self.var;`
/// (after `rewrite` has already wrapped calls to by-ref helpers in `&(var)`).
pub fn guard_can_borrow_var(guard: &[Token], var: &str) -> bool {
    is_read_only_ref_safe(guard, var, &BTreeMap::new())
}

/// Whether an `aux` block can bind a hoisted non-`Copy` local `var` by shared reference
/// (`let var = &var;`) instead of cloning (`let var = var.clone();`).
///
/// Conservatively returns `true` only when every occurrence of `var` is a read-only indexing
/// expression (`var[i]` not assigned to or mutated) or a known `&self` method call (`var.len()`,
/// `var.is_empty()`, `var.iter()`, etc.). Any move, assignment, mutable borrow, field move, or
/// function-call pass returns `false` so the caller falls back to `.clone()`.
pub fn aux_can_borrow_local(tokens: &[Token], var: &str) -> bool {
    for i in 0..tokens.len() {
        if tokens[i].is_ident() && tokens[i].text == var {
            let prev = i.checked_sub(1).map(|j| tokens[j].text.as_str());
            let prev2 = i.checked_sub(2).map(|j| tokens[j].text.as_str());
            if matches!(prev, Some("let" | "for")) || (prev == Some("mut") && matches!(prev2, Some("let" | "for"))) {
                return false;
            }
        }
    }
    for (i, t) in tokens.iter().enumerate() {
        if !t.is_ident() || t.text != var {
            continue;
        }
        let prev = i.checked_sub(1).map(|j| tokens[j].text.as_str());
        if matches!(prev, Some("." | "::")) {
            continue;
        }
        // Struct literal field name `S { var: expr }` (not shorthand `S { var }`).
        if tokens.get(i + 1).is_some_and(|n| n.is(":")) {
            continue;
        }
        // Indexing read: `var[...]` not preceded by `mut`/`&mut`, not assigned to, and not calling
        // an unknown method on the element (`var[i].push(..)`).
        if tokens.get(i + 1).is_some_and(|n| n.is("[")) {
            let is_mut = prev == Some("mut") || (i >= 2 && tokens[i - 2].is("&") && tokens[i - 1].is("mut"));
            if is_mut {
                return false;
            }
            let close = group_end(tokens, i + 1);
            if tokens.get(close).is_some_and(|n| ASSIGN_OPS.contains(&n.text.as_str())) {
                return false;
            }
            if tokens.get(close).is_some_and(|n| n.is(".")) {
                let ok_method = tokens.get(close + 1).is_some_and(|m| m.is_ident() && SAFE_METHODS.contains(&m.text.as_str()))
                    && tokens.get(close + 2).is_some_and(|p| p.is("("));
                if !ok_method {
                    return false;
                }
            }
            continue;
        }
        // Known `&self` read-only method call: `var.len()`, `var.iter()`, etc.
        if tokens.get(i + 1).is_some_and(|n| n.is("."))
            && tokens.get(i + 2).is_some_and(|m| m.is_ident() && SAFE_METHODS.contains(&m.text.as_str()))
            && tokens.get(i + 3).is_some_and(|p| p.is("("))
        {
            continue;
        }
        return false;
    }
    true
}

fn collect_candidates(program: &Program) -> Vec<FnCandidate> {
    program.rust_items.iter().filter_map(parse_fn_candidate).collect()
}

fn parse_fn_candidate(item: &RustItem) -> Option<FnCandidate> {
    if item.keyword != "fn" || item.inlined || item.module_source.is_some() {
        return None;
    }
    let name = item.name.as_ref()?.clone();
    let body = &item.body;
    let fn_pos = body.iter().position(|t| t.is("fn"))?;
    if body[..fn_pos].iter().any(|t| t.is("async") || t.is("extern")) {
        return None;
    }
    // Expect `fn NAME ( ... )` with no generic `<...>` parameters.
    let name_pos = fn_pos + 1;
    if !body.get(name_pos).is_some_and(|t| t.is_ident() && t.text == name) {
        return None;
    }
    let paren_open = name_pos + 1;
    if !body.get(paren_open).is_some_and(|t| t.is("(")) {
        return None;
    }
    let paren_end = group_end(body, paren_open);
    if paren_end <= paren_open + 1 {
        return None;
    }

    // Find opening `{` of the function body at depth 0 after `)`.
    let mut depth = 0i32;
    let mut body_open = None;
    for (i, t) in body.iter().enumerate().skip(paren_end) {
        match t.text.as_str() {
            "(" | "[" | "<" if t.kind == Kind::Punct => depth += 1,
            ")" | "]" | ">" if t.kind == Kind::Punct && depth > 0 => depth -= 1,
            "{" if t.kind == Kind::Punct && depth == 0 => {
                body_open = Some(i);
                break;
            }
            _ => {}
        }
    }
    let body_open = body_open?;
    let body_close = group_end(body, body_open);

    // Parse parameter list with exact token offsets in `body`.
    let mut params = Vec::new();
    let mut start = paren_open + 1;
    let end = paren_end - 1;
    let mut i = start;
    let mut pdepth = 0i32;
    while i <= end {
        let at_comma = i < end && pdepth == 0 && body[i].is(",");
        if i == end || at_comma {
            if start < i {
                params.push((start, i));
            }
            start = i + 1;
        } else if body[i].kind == Kind::Punct {
            match body[i].text.as_str() {
                "(" | "[" | "{" | "<" => pdepth += 1,
                ")" | "]" | "}" | ">" if pdepth > 0 => pdepth -= 1,
                _ => {}
            }
        }
        i += 1;
    }

    let arity = params.len();
    let mut array_params = Vec::new();
    for (idx, (ps, pe)) in params.into_iter().enumerate() {
        let slice = &body[ps..pe];
        if slice.iter().any(|t| t.is("self")) {
            return None;
        }
        // Only plain immutable `ident : [T; N]`.
        if slice.len() >= 5 && slice[0].is_ident() && !slice[0].is("mut") && slice[1].is(":") {
            let ty = &slice[2..];
            if is_fixed_array_type(ty) {
                array_params.push((idx, slice[0].text.clone(), ps + 2));
            }
        }
    }

    if array_params.is_empty() {
        return None;
    }

    Some(FnCandidate { name, arity, body_open, body_close, array_params })
}

fn is_fixed_array_type(ty: &[Token]) -> bool {
    if !ty.first().is_some_and(|t| t.is("[")) || group_end(ty, 0) != ty.len() {
        return false;
    }
    let inner = &ty[1..ty.len() - 1];
    let mut depth = 0i32;
    for t in inner {
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "(" | "[" | "{" | "<" => depth += 1,
                ")" | "]" | "}" | ">" if depth > 0 => depth -= 1,
                ";" if depth == 0 => return true,
                _ => {}
            }
        }
    }
    false
}

fn check_fn_uses(
    tokens: &[Token],
    defining_fn: Option<&str>,
    eligible: &BTreeMap<String, FnCandidate>,
    excluded: &mut BTreeSet<String>,
) {
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if t.is_ident() && eligible.contains_key(&t.text) && !excluded.contains(&t.text) {
            let name = &t.text;
            let prev = i.checked_sub(1).map(|j| tokens[j].text.as_str());
            // Skip the function's own `fn NAME(...)` header (handled via defining_fn).
            if prev == Some("fn") && defining_fn == Some(name.as_str()) {
                i += 1;
                continue;
            }
            if matches!(prev, Some("." | "::")) {
                i += 1;
                continue;
            }
            if matches!(prev, Some("let" | "mut" | "for" | "fn" | "struct" | "enum" | "const" | "static" | "type")) {
                excluded.insert(name.clone());
                i += 1;
                continue;
            }
            if tokens.get(i + 1).is_some_and(|n| n.is("(")) {
                let close = group_end(tokens, i + 1);
                let inner = &tokens[i + 2..close.saturating_sub(1)];
                let args = split_args(inner);
                if args.len() != eligible[name].arity {
                    excluded.insert(name.clone());
                }
            } else {
                // Used as a bare identifier (e.g. function pointer, local binding, struct field).
                excluded.insert(name.clone());
            }
        }
        i += 1;
    }
}

fn split_args(inner: &[Token]) -> Vec<Tokens> {
    if inner.is_empty() {
        return Vec::new();
    }
    let mut args = split_top(inner, ",");
    if args.last().is_some_and(|a| a.is_empty()) {
        args.pop();
    }
    args
}

/// Checks whether every occurrence of `var` in `tokens` is a safe read-only use when `var` has
/// type `&[T; N]` instead of `[T; N]`.
fn is_read_only_ref_safe(tokens: &[Token], var: &str, by_ref: &BTreeMap<String, BTreeSet<usize>>) -> bool {
    // Reject if `var` is shadowed by a binding in `tokens`.
    for i in 0..tokens.len() {
        if tokens[i].is_ident() && tokens[i].text == var {
            let prev = i.checked_sub(1).map(|j| tokens[j].text.as_str());
            let prev2 = i.checked_sub(2).map(|j| tokens[j].text.as_str());
            if matches!(prev, Some("let" | "for")) || (prev == Some("mut") && matches!(prev2, Some("let" | "for"))) {
                return false;
            }
        }
    }

    // Precompute the token indices of `var` that appear as the sole argument of a direct call to a
    // `by_ref` parameter.
    let mut safe_call_arg_positions = BTreeSet::new();
    if !by_ref.is_empty() {
        collect_by_ref_arg_positions(tokens, var, by_ref, &mut safe_call_arg_positions);
    }

    for (i, t) in tokens.iter().enumerate() {
        if !t.is_ident() || t.text != var {
            continue;
        }
        let prev = i.checked_sub(1).map(|j| tokens[j].text.as_str());
        if matches!(prev, Some("." | "::")) {
            continue;
        }
        // Struct literal field name `S { var: expr }` (not shorthand `S { var }`).
        if tokens.get(i + 1).is_some_and(|n| n.is(":")) {
            continue;
        }
        if safe_call_arg_positions.contains(&i) {
            continue;
        }
        // Already wrapped in `&(var)` by `rewrite`.
        if i >= 2 && tokens[i - 2].is("&") && tokens[i - 1].is("(") && tokens.get(i + 1).is_some_and(|n| n.is(")")) {
            continue;
        }
        // Indexing read: `var[...]` not preceded by `&mut`/`mut` and not followed by assignment.
        if tokens.get(i + 1).is_some_and(|n| n.is("[")) {
            let is_mut = prev == Some("mut") || (i >= 2 && tokens[i - 2].is("&") && tokens[i - 1].is("mut"));
            if is_mut {
                return false;
            }
            let close = group_end(tokens, i + 1);
            if tokens.get(close).is_some_and(|n| ASSIGN_OPS.contains(&n.text.as_str())) {
                return false;
            }
            continue;
        }
        // Safe read-only method call: `var.len()`, `var.iter()`, etc.
        if tokens.get(i + 1).is_some_and(|n| n.is("."))
            && tokens.get(i + 2).is_some_and(|m| m.is_ident() && SAFE_METHODS.contains(&m.text.as_str()))
            && tokens.get(i + 3).is_some_and(|p| p.is("("))
        {
            continue;
        }
        return false;
    }
    true
}

fn collect_by_ref_arg_positions(
    tokens: &[Token],
    var: &str,
    by_ref: &BTreeMap<String, BTreeSet<usize>>,
    out: &mut BTreeSet<usize>,
) {
    let mut i = 0;
    while i < tokens.len() {
        let prev = i.checked_sub(1).map(|j| tokens[j].text.as_str());
        if tokens[i].is_ident()
            && !matches!(prev, Some("." | "::"))
            && tokens.get(i + 1).is_some_and(|n| n.is("("))
        {
            if let Some(ref_indices) = by_ref.get(&tokens[i].text) {
                let close = group_end(tokens, i + 1);
                let inner_start = i + 2;
                let inner_end = close.saturating_sub(1);
                let mut arg_idx = 0usize;
                let mut arg_start = inner_start;
                let mut depth = 0i32;
                let mut j = inner_start;
                while j <= inner_end {
                    let at_comma = j < inner_end && depth == 0 && tokens[j].is(",");
                    if j == inner_end || at_comma {
                        if ref_indices.contains(&arg_idx) && arg_start < j {
                            // Unwrap redundant parens around `var`.
                            let mut s = arg_start;
                            let mut e = j;
                            while s + 1 < e && tokens[s].is("(") && group_end(tokens, s) == e {
                                s += 1;
                                e -= 1;
                            }
                            if e == s + 1 && tokens[s].is_ident() && tokens[s].text == var {
                                out.insert(s);
                            }
                        }
                        arg_idx += 1;
                        arg_start = j + 1;
                    } else if tokens[j].kind == Kind::Punct {
                        match tokens[j].text.as_str() {
                            "(" | "[" | "{" => depth += 1,
                            ")" | "]" | "}" if depth > 0 => depth -= 1,
                            _ => {}
                        }
                    }
                    j += 1;
                }
            }
        }
        i += 1;
    }
}

fn rewrite_calls(tokens: &mut Tokens, by_ref: &BTreeMap<String, BTreeSet<usize>>) {
    let rewritten = rewrite_calls_slice(tokens, by_ref);
    *tokens = rewritten;
}

fn rewrite_calls_slice(tokens: &[Token], by_ref: &BTreeMap<String, BTreeSet<usize>>) -> Tokens {
    let mut out = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        let prev = i.checked_sub(1).map(|j| tokens[j].text.as_str());
        if tokens[i].is_ident()
            && !matches!(prev, Some("." | "::" | "fn"))
            && tokens.get(i + 1).is_some_and(|n| n.is("("))
        {
            if let Some(ref_indices) = by_ref.get(&tokens[i].text) {
                let close = group_end(tokens, i + 1);
                let line = tokens[i].line;
                out.push(tokens[i].clone());
                out.push(tokens[i + 1].clone());
                let inner = &tokens[i + 2..close.saturating_sub(1)];
                let args = split_args(inner);
                for (arg_idx, arg) in args.into_iter().enumerate() {
                    if arg_idx > 0 {
                        out.push(Token { kind: Kind::Punct, text: ",".into(), line });
                    }
                    let mut rewritten_arg = rewrite_calls_slice(&arg, by_ref);
                    if ref_indices.contains(&arg_idx) && !already_borrowed(&rewritten_arg) {
                        let aline = rewritten_arg.first().map_or(line, |t| t.line);
                        out.push(Token { kind: Kind::Punct, text: "&".into(), line: aline });
                        out.push(Token { kind: Kind::Punct, text: "(".into(), line: aline });
                        out.append(&mut rewritten_arg);
                        out.push(Token { kind: Kind::Punct, text: ")".into(), line: aline });
                    } else {
                        out.append(&mut rewritten_arg);
                    }
                }
                if close > i + 1 {
                    out.push(tokens[close - 1].clone());
                }
                i = close;
                continue;
            }
        }
        out.push(tokens[i].clone());
        i += 1;
    }
    out
}

fn already_borrowed(arg: &[Token]) -> bool {
    arg.len() >= 3 && arg[0].is("&") && arg[1].is("(") && group_end(arg, 1) == arg.len()
}

fn for_each_program_tokens(
    program: &Program,
    constraints: &[Tokens],
    mut f: impl FnMut(&[Token], Option<&str>),
) {
    for item in &program.rust_items {
        f(&item.body, if item.keyword == "fn" { item.name.as_deref() } else { None });
    }
    for p in &program.params {
        f(&p.value, None);
    }
    for s in &program.shared {
        f(&s.init, None);
    }
    for a in &program.auxes {
        f(&a.init, None);
    }
    for proc in &program.procs {
        if let Some((_, lo, hi)) = &proc.index {
            f(lo, None);
            f(hi, None);
        }
        visit_stmts(&proc.body, &mut |t| f(t, None));
    }
    for inv in program.invariants.iter().chain(&program.transitions).chain(&program.lemmas).chain(&program.covers) {
        f(&inv.expr, None);
    }
    for prop in &program.properties {
        if let Some((_, range)) = &prop.forall {
            f(range, None);
        }
        for part in prop.exprs() {
            f(part, None);
        }
        if let Temporal::Within { steps, .. } = &prop.formula {
            f(steps, None);
        }
    }
    for over in &program.overtakes {
        for part in over.parts() {
            f(part, None);
        }
    }
    for spec in &program.specs {
        for v in &spec.vars {
            f(&v.init, None);
        }
        for a in &spec.actions {
            for (_, dom) in &a.params {
                f(dom, None);
            }
            if let Some(g) = &a.guard {
                f(g, None);
            }
            f(&a.body, None);
        }
        for inv in spec.invariants.iter().chain(&spec.lemmas).chain(&spec.covers) {
            f(&inv.expr, None);
        }
        for prop in &spec.properties {
            if let Some((_, range)) = &prop.forall {
                f(range, None);
            }
            for part in prop.formula.parts() {
                f(part, None);
            }
        }
    }
    for r in &program.refinements {
        for (_, expr) in &r.fields {
            f(expr, None);
        }
    }
    for m in &program.monitors {
        for st in &m.states {
            for h in &st.handlers {
                if let Some(g) = &h.guard {
                    f(g, None);
                }
                f(&h.body, None);
            }
        }
    }
    for c in constraints {
        f(c, None);
    }
}

fn for_each_program_tokens_mut(
    program: &mut Program,
    constraints: &mut [Tokens],
    mut f: impl FnMut(&mut Tokens),
) {
    for item in &mut program.rust_items {
        f(&mut item.body);
    }
    for p in &mut program.params {
        f(&mut p.value);
    }
    for s in &mut program.shared {
        f(&mut s.init);
    }
    for a in &mut program.auxes {
        f(&mut a.init);
    }
    for proc in &mut program.procs {
        if let Some((_, lo, hi)) = &mut proc.index {
            f(lo);
            f(hi);
        }
        visit_stmts_mut(&mut proc.body, &mut f);
    }
    for inv in program.invariants.iter_mut().chain(&mut program.transitions).chain(&mut program.lemmas).chain(&mut program.covers) {
        f(&mut inv.expr);
    }
    for prop in &mut program.properties {
        if let Some((_, range)) = &mut prop.forall {
            f(range);
        }
        for part in prop.exprs_mut() {
            f(part);
        }
        if let Temporal::Within { steps, .. } = &mut prop.formula {
            f(steps);
        }
    }
    for over in &mut program.overtakes {
        for part in over.parts_mut() {
            f(part);
        }
    }
    for spec in &mut program.specs {
        for v in &mut spec.vars {
            f(&mut v.init);
        }
        for a in &mut spec.actions {
            for (_, dom) in &mut a.params {
                f(dom);
            }
            if let Some(g) = &mut a.guard {
                f(g);
            }
            f(&mut a.body);
        }
        for inv in spec.invariants.iter_mut().chain(&mut spec.lemmas).chain(&mut spec.covers) {
            f(&mut inv.expr);
        }
        for prop in &mut spec.properties {
            if let Some((_, range)) = &mut prop.forall {
                f(range);
            }
            for part in prop.formula.parts_mut() {
                f(part);
            }
        }
    }
    for r in &mut program.refinements {
        for (_, expr) in &mut r.fields {
            f(expr);
        }
    }
    for m in &mut program.monitors {
        for st in &mut m.states {
            for h in &mut st.handlers {
                if let Some(g) = &mut h.guard {
                    f(g);
                }
                f(&mut h.body);
            }
        }
    }
    for c in constraints {
        f(c);
    }
}

fn visit_stmts(stmts: &[Stmt], f: &mut impl FnMut(&[Token])) {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { rhs, .. } => match rhs {
                Rhs::Expr(e) => f(e),
                Rhs::Op(op) => {
                    for t in op.tokens() {
                        f(t);
                    }
                }
            },
            StmtKind::Assign { op, .. } | StmtKind::OpStmt(op) => {
                for t in op.tokens() {
                    f(t);
                }
            }
            StmtKind::Lock { index, until, body, .. } => {
                if let Some(idx) = index {
                    f(idx);
                }
                if let Some(u) = until {
                    f(u);
                }
                visit_stmts(body, f);
            }
            StmtKind::Send { target, message, .. } => {
                f(target);
                f(message);
            }
            StmtKind::Receive { arms, timeout, .. } => {
                for a in arms {
                    if let Some(g) = &a.guard {
                        f(g);
                    }
                    visit_stmts(&a.body, f);
                }
                if let Some(t) = timeout {
                    if let Some(d) = &t.duration {
                        f(d);
                    }
                    visit_stmts(&t.body, f);
                }
            }
            StmtKind::Aux(t) | StmtKind::Rust(t) => f(t),
            StmtKind::Start { member, .. } => {
                if let Some(m) = member {
                    f(m);
                }
            }
            StmtKind::If { cond, then, otherwise } => {
                f(cond);
                visit_stmts(then, f);
                if let Some(o) = otherwise {
                    visit_stmts(o, f);
                }
            }
            StmtKind::While { cond, body } => {
                f(cond);
                visit_stmts(body, f);
            }
            StmtKind::Loop { body } | StmtKind::Block(body) => visit_stmts(body, f),
            StmtKind::For { iter, body, .. } => {
                f(iter);
                visit_stmts(body, f);
            }
            StmtKind::Match { scrutinee, arms, .. } => {
                f(scrutinee);
                for (_, body) in arms {
                    visit_stmts(body, f);
                }
            }
            StmtKind::Goto(_) | StmtKind::Label(_) | StmtKind::Pause | StmtKind::Break | StmtKind::Continue | StmtKind::Return => {}
        }
    }
}

fn visit_stmts_mut(stmts: &mut [Stmt], f: &mut impl FnMut(&mut Tokens)) {
    for s in stmts {
        match &mut s.kind {
            StmtKind::Let { rhs, .. } => match rhs {
                Rhs::Expr(e) => f(e),
                Rhs::Op(op) => {
                    for t in op.tokens_mut() {
                        f(t);
                    }
                }
            },
            StmtKind::Assign { op, .. } | StmtKind::OpStmt(op) => {
                for t in op.tokens_mut() {
                    f(t);
                }
            }
            StmtKind::Lock { index, until, body, .. } => {
                if let Some(idx) = index {
                    f(idx);
                }
                if let Some(u) = until {
                    f(u);
                }
                visit_stmts_mut(body, f);
            }
            StmtKind::Send { target, message, .. } => {
                f(target);
                f(message);
            }
            StmtKind::Receive { arms, timeout, .. } => {
                for a in arms {
                    if let Some(g) = &mut a.guard {
                        f(g);
                    }
                    visit_stmts_mut(&mut a.body, f);
                }
                if let Some(t) = timeout {
                    if let Some(d) = &mut t.duration {
                        f(d);
                    }
                    visit_stmts_mut(&mut t.body, f);
                }
            }
            StmtKind::Aux(t) | StmtKind::Rust(t) => f(t),
            StmtKind::Start { member, .. } => {
                if let Some(m) = member {
                    f(m);
                }
            }
            StmtKind::If { cond, then, otherwise } => {
                f(cond);
                visit_stmts_mut(then, f);
                if let Some(o) = otherwise {
                    visit_stmts_mut(o, f);
                }
            }
            StmtKind::While { cond, body } => {
                f(cond);
                visit_stmts_mut(body, f);
            }
            StmtKind::Loop { body } | StmtKind::Block(body) => visit_stmts_mut(body, f),
            StmtKind::For { iter, body, .. } => {
                f(iter);
                visit_stmts_mut(body, f);
            }
            StmtKind::Match { scrutinee, arms, .. } => {
                f(scrutinee);
                for (_, body) in arms {
                    visit_stmts_mut(body, f);
                }
            }
            StmtKind::Goto(_) | StmtKind::Label(_) | StmtKind::Pause | StmtKind::Break | StmtKind::Continue | StmtKind::Return => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::{lex, render};
    use crate::parser::parse;

    #[test]
    fn rewrites_read_only_array_helpers_transitively_and_leaves_mutating_alone() {
        let src = r#"
const WN: usize = 8;
fn running(w: [u64; WN]) -> bool { w[0] < 10 }
fn can_turn(w: [u64; WN], h: usize) -> bool { running(w) && w[h] == 0 }
fn apply(mut w: [u64; WN], h: usize) -> [u64; WN] { w[h] = 1; w }
spec S {
    var w: [u64; WN] = [0; WN];
    action turn(h in 0usize..8) when can_turn(w, h) { w = apply(w, h); }
    invariant ok: running(*w);
}
"#;
        let mut p = parse(lex(src).unwrap()).unwrap();
        let mut constraints = Vec::new();
        rewrite(&mut p, &mut constraints);

        let running = render(&p.rust_items.iter().find(|i| i.name.as_deref() == Some("running")).unwrap().body);
        let can_turn = render(&p.rust_items.iter().find(|i| i.name.as_deref() == Some("can_turn")).unwrap().body);
        let apply = render(&p.rust_items.iter().find(|i| i.name.as_deref() == Some("apply")).unwrap().body);

        assert!(running.contains("w : & [ u64 ; WN ]"), "running should take &[u64; WN]: {running}");
        assert!(can_turn.contains("w : & [ u64 ; WN ]"), "can_turn should take &[u64; WN]: {can_turn}");
        assert!(can_turn.contains("running ( & ( w ) )"), "can_turn should pass &(w) to running: {can_turn}");
        assert!(!apply.contains("& [ u64 ; WN ]"), "apply mutates w and must stay by value: {apply}");

        let guard = render(p.specs[0].actions[0].guard.as_ref().unwrap());
        assert!(guard.contains("can_turn ( & ( w ) , h )"), "guard should pass &(w): {guard}");
        assert!(guard_can_borrow_var(p.specs[0].actions[0].guard.as_ref().unwrap(), "w"));
    }

    #[test]
    fn skips_function_used_as_fn_pointer_or_returning_array_param() {
        let src = r#"
fn id(w: [u64; 4]) -> [u64; 4] { w }
fn check(w: [u64; 4]) -> bool { w[0] == 0 }
fn use_ptr() -> fn([u64; 4]) -> bool { check }
"#;
        let mut p = parse(lex(src).unwrap()).unwrap();
        rewrite(&mut p, &mut []);
        let id = render(&p.rust_items.iter().find(|i| i.name.as_deref() == Some("id")).unwrap().body);
        let check = render(&p.rust_items.iter().find(|i| i.name.as_deref() == Some("check")).unwrap().body);
        assert!(!id.contains("& [u64 ; 4]"), "id returns w by value: {id}");
        assert!(!check.contains("& [u64 ; 4]"), "check is used as fn pointer: {check}");
    }
}
