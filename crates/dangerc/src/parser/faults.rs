use std::collections::BTreeSet;

use crate::ast::{Action, Deprecation, Spec, Tokens, Var};
use crate::diag::{Error, Result};
use crate::lexer::{render, Token};
use crate::sugar::toks;

enum FaultKind {
    Late {
        name: String,
        elem: String,
        ty: Tokens,
        capacity: u64,
        budget: Option<u64>,
        droppable: bool,
        body: Tokens,
        line: u32,
    },
    Session {
        name: String,
        budget: Option<u64>,
        body: Tokens,
        line: u32,
    },
    PartialDelete {
        name: String,
        elem: String,
        ty: Tokens,
        capacity: u64,
        budget: Option<u64>,
        body: Tokens,
        line: u32,
    },
}

impl FaultKind {
    fn name(&self) -> &str {
        match self {
            FaultKind::Late { name, .. }
            | FaultKind::Session { name, .. }
            | FaultKind::PartialDelete { name, .. } => name,
        }
    }

    fn line(&self) -> u32 {
        match self {
            FaultKind::Late { line, .. }
            | FaultKind::Session { line, .. }
            | FaultKind::PartialDelete { line, .. } => *line,
        }
    }
}

#[derive(Default)]
pub(super) struct Faults {
    items: Vec<FaultKind>,
}

fn parse_pos_u64(tok: Option<&Token>, label: &str, line: u32) -> Result<u64> {
    let n = tok
        .and_then(|t| t.text.replace('_', "").parse::<u64>().ok())
        .filter(|&n| n > 0)
        .ok_or_else(|| Error::at(line, format!("fault {label} needs a positive integer")))?;
    Ok(n)
}

fn closing(tokens: &[Token], open: usize, left: &str, right: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(open) {
        if t.is(left) {
            depth += 1;
        } else if t.is(right) {
            depth -= 1;
            if depth == 0 {
                return Some(k);
            }
        }
    }
    None
}

fn expand_can_defer(fault: &FaultKind) -> Result<String> {
    match fault {
        FaultKind::Late { name, capacity, budget: Some(b), .. }
        | FaultKind::PartialDelete { name, capacity, budget: Some(b), .. } => {
            Ok(format!("({name}_pending.len() < {capacity} && {name}_faults < {b})"))
        }
        FaultKind::Late { name, capacity, budget: None, .. }
        | FaultKind::PartialDelete { name, capacity, budget: None, .. } => {
            Ok(format!("({name}_pending.len() < {capacity})"))
        }
        FaultKind::Session { name, .. } => Err(Error::at(
            fault.line(),
            format!("`{name}.can_defer()` applies only to `fault late` or `fault partial_delete`"),
        )),
    }
}

fn expand_defer(fault: &FaultKind, arg: &str, line: u32) -> Result<String> {
    match fault {
        FaultKind::Late { name, ty, capacity, budget, .. } => {
            let ty_s = render(ty);
            let (cond, bump) = match budget {
                Some(b) => (
                    format!("{name}_pending.len() < {capacity} && {name}_faults < {b}"),
                    format!("{name}_faults += 1; "),
                ),
                None => (format!("{name}_pending.len() < {capacity}"), String::new()),
            };
            Ok(format!(
                "{{ if {cond} {{ let __ev: {ty_s} = ({arg}); let __pos = {name}_pending.partition_point(|__x| *__x < __ev); {name}_pending.insert(__pos, __ev); {bump}}} }}"
            ))
        }
        FaultKind::PartialDelete { name, ty, capacity, budget, .. } => {
            let ty_s = render(ty);
            let (cond, bump) = match budget {
                Some(b) => (
                    format!("!__batch.is_empty() && {name}_pending.len() < {capacity} && {name}_faults < {b}"),
                    format!("{name}_faults += 1; "),
                ),
                None => (
                    format!("!__batch.is_empty() && {name}_pending.len() < {capacity}"),
                    String::new(),
                ),
            };
            Ok(format!(
                "{{ let mut __batch: Vec<{ty_s}> = ({arg}); if {cond} {{ __batch.sort(); let __pos = {name}_pending.partition_point(|__x| *__x < __batch); {name}_pending.insert(__pos, __batch); {bump}}} }}"
            ))
        }
        FaultKind::Session { name, .. } => Err(Error::at(
            line,
            format!("`{name}.defer(..)` applies only to `fault late` or `fault partial_delete`"),
        )),
    }
}

fn rewrite_calls(tokens: &[Token], faults: &[FaultKind], deprecations: &mut Vec<Deprecation>) -> Result<Tokens> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let qualified = i > 0 && (tokens[i - 1].is(".") || tokens[i - 1].is("::"));
        if !qualified && t.is_ident() && tokens.get(i + 1).is_some_and(|n| n.is(".")) && tokens.get(i + 2).is_some_and(Token::is_ident) {
            if let Some(fault) = faults.iter().find(|f| f.name() == t.text) {
                let name = fault.name();
                let member = tokens[i + 2].text.as_str();
                if tokens.get(i + 3).is_some_and(|n| n.is("(")) {
                    let close = closing(tokens, i + 3, "(", ")").ok_or_else(|| Error::at(t.line, "unclosed `(`"))?;
                    let expanded = match member {
                        "can_defer" => {
                            if close != i + 4 {
                                return Err(Error::at(t.line, format!("`{name}.can_defer()` takes no arguments")));
                            }
                            expand_can_defer(fault)?
                        }
                        "defer" => {
                            let inner = rewrite_calls(&tokens[i + 4..close], faults, deprecations)?;
                            expand_defer(fault, &render(&inner), t.line)?
                        }
                        other => {
                            return Err(Error::at(
                                t.line,
                                format!("unknown fault method `{name}.{other}()`: expected can_defer or defer"),
                            ));
                        }
                    };
                    out.extend(toks(&expanded, t.line));
                    i = close + 1;
                    continue;
                }
                let field = match member {
                    "pending" => match fault {
                        FaultKind::Late { .. } | FaultKind::PartialDelete { .. } => format!("{name}_pending"),
                        FaultKind::Session { .. } => {
                            return Err(Error::at(t.line, format!("`{name}.pending` applies only to `fault late` or `fault partial_delete`")));
                        }
                    },
                    "faults" => {
                        let has_budget = match fault {
                            FaultKind::Late { budget, .. }
                            | FaultKind::Session { budget, .. }
                            | FaultKind::PartialDelete { budget, .. } => budget.is_some(),
                        };
                        if !has_budget {
                            return Err(Error::at(t.line, format!("`{name}.faults` requires `budget` on fault `{name}`")));
                        }
                        format!("{name}_faults")
                    }
                    other => {
                        return Err(Error::at(
                            t.line,
                            format!("unknown fault member `{name}.{other}`: expected can_defer, defer, pending, or faults"),
                        ));
                    }
                };
                out.extend(toks(&field, t.line));
                i += 3;
                continue;
            }
        }
        if !qualified && t.is_ident() && tokens.get(i + 1).is_some_and(|n| n.is("(")) {
            if let Some(fault) = faults.iter().find(|f| t.text == format!("can_defer_{}", f.name())) {
                let close = closing(tokens, i + 1, "(", ")").ok_or_else(|| Error::at(t.line, "unclosed `(`"))?;
                if close != i + 2 {
                    return Err(Error::at(t.line, format!("`can_defer_{}()` takes no arguments", fault.name())));
                }
                deprecations.push(Deprecation {
                    line: t.line,
                    old: format!("can_defer_{}()", fault.name()),
                    replacement: format!("{}.can_defer()", fault.name()),
                    message: format!("`can_defer_{}()` is deprecated; write `{}.can_defer()`", fault.name(), fault.name()),
                });
                let expr = expand_can_defer(fault)?;
                out.extend(toks(&expr, t.line));
                i = close + 1;
                continue;
            }
            if let Some(fault) = faults.iter().find(|f| t.text == format!("defer_{}", f.name())) {
                let close = closing(tokens, i + 1, "(", ")").ok_or_else(|| Error::at(t.line, "unclosed `(`"))?;
                deprecations.push(Deprecation {
                    line: t.line,
                    old: format!("defer_{}(..)", fault.name()),
                    replacement: format!("{}.defer(..)", fault.name()),
                    message: format!("`defer_{}(..)` is deprecated; write `{}.defer(..)`", fault.name(), fault.name()),
                });
                let inner = rewrite_calls(&tokens[i + 2..close], faults, deprecations)?;
                let stmt = expand_defer(fault, &render(&inner), t.line)?;
                out.extend(toks(&stmt, t.line));
                i = close + 1;
                continue;
            }
        }
        if !qualified && t.is_ident() {
            for fault in faults {
                let name = fault.name();
                let (has_pending, has_budget) = match fault {
                    FaultKind::Late { budget, .. } | FaultKind::PartialDelete { budget, .. } => (true, budget.is_some()),
                    FaultKind::Session { budget, .. } => (false, budget.is_some()),
                };
                let replacement = if has_pending && t.text == format!("{name}_pending") {
                    Some(format!("{name}.pending"))
                } else if has_budget && t.text == format!("{name}_faults") {
                    Some(format!("{name}.faults"))
                } else {
                    None
                };
                if let Some(rep) = replacement {
                    deprecations.push(Deprecation {
                        line: t.line,
                        old: t.text.clone(),
                        replacement: rep.clone(),
                        message: format!("`{}` is deprecated; write `{rep}`", t.text),
                    });
                    break;
                }
            }
        }
        out.push(t.clone());
        i += 1;
    }
    Ok(out)
}

impl Faults {
    pub(super) fn parse(&mut self, tokens: &[Token], at: &mut usize, line: u32) -> Result<()> {
        let bad = |why: &str| {
            Error::at(
                line,
                format!(
                    "{why}: expected `fault late NAME(elem: Type, capacity N) [budget B] [droppable] {{ .. }}`, `fault session NAME [budget B] {{ .. }}`, or `fault partial_delete NAME(elem: Type, capacity N) [budget B] {{ .. }}`"
                ),
            )
        };
        let kind_tok = tokens.get(*at).ok_or_else(|| bad("missing fault kind"))?.text.clone();
        *at += 1;
        let name = tokens
            .get(*at)
            .filter(|t| t.is_ident())
            .ok_or_else(|| bad("missing fault name"))?
            .text
            .clone();
        *at += 1;
        let parse_queue_header = |at: &mut usize| -> Result<(String, Tokens, u64)> {
            if !tokens.get(*at).is_some_and(|t| t.is("(")) {
                return Err(bad("expected `(`"));
            }
            let close = closing(tokens, *at, "(", ")").ok_or_else(|| bad("unclosed `(`"))?;
            let inside = &tokens[*at + 1..close];
            *at = close + 1;
            let parts = crate::sugar::split_top(inside, ",");
            let [first, second] = parts.as_slice() else {
                return Err(bad("expected `(elem: Type, capacity N)`"));
            };
            let colon = first
                .iter()
                .position(|t| t.is(":"))
                .ok_or_else(|| bad("expected `elem: Type`"))?;
            let [elem_tok] = &first[..colon] else {
                return Err(bad("expected single element name before `:`"));
            };
            let ty = first[colon + 1..].to_vec();
            if !elem_tok.is_ident() || ty.is_empty() {
                return Err(bad("expected `elem: Type`"));
            }
            let [cap_kw, cap_val] = second.as_slice() else {
                return Err(bad("expected `capacity N`"));
            };
            if !cap_kw.is("capacity") {
                return Err(bad("expected `capacity N`"));
            }
            let capacity = parse_pos_u64(Some(cap_val), "capacity", line)?;
            Ok((elem_tok.text.clone(), ty, capacity))
        };
        let parse_opts = |at: &mut usize, allow_drop: bool| -> Result<(Option<u64>, bool)> {
            let mut budget = None;
            let mut droppable = false;
            while tokens.get(*at).is_some_and(|t| !t.is("{")) {
                match tokens[*at].text.as_str() {
                    "budget" => {
                        *at += 1;
                        let b = parse_pos_u64(tokens.get(*at), "budget", line)?;
                        *at += 1;
                        budget = Some(b);
                    }
                    "droppable" if allow_drop => {
                        *at += 1;
                        droppable = true;
                    }
                    other => return Err(bad(&format!("unexpected `{other}` in fault header"))),
                }
            }
            Ok((budget, droppable))
        };
        let parse_body = |at: &mut usize| -> Result<Tokens> {
            if !tokens.get(*at).is_some_and(|t| t.is("{")) {
                return Err(bad("expected `{`"));
            }
            let close = closing(tokens, *at, "{", "}").ok_or_else(|| bad("unclosed `{`"))?;
            let body = tokens[*at + 1..close].to_vec();
            *at = close + 1;
            Ok(body)
        };
        let item = match kind_tok.as_str() {
            "late" => {
                let (elem, ty, capacity) = parse_queue_header(at)?;
                let (budget, droppable) = parse_opts(at, true)?;
                let body = parse_body(at)?;
                FaultKind::Late { name, elem, ty, capacity, budget, droppable, body, line }
            }
            "session" => {
                let (budget, _) = parse_opts(at, false)?;
                let body = parse_body(at)?;
                FaultKind::Session { name, budget, body, line }
            }
            "partial_delete" => {
                let (elem, ty, capacity) = parse_queue_header(at)?;
                let (budget, _) = parse_opts(at, false)?;
                let body = parse_body(at)?;
                FaultKind::PartialDelete { name, elem, ty, capacity, budget, body, line }
            }
            other => return Err(bad(&format!("unknown fault kind `{other}`"))),
        };
        self.items.push(item);
        Ok(())
    }

    pub(super) fn lower(&self, spec: &mut Spec, deprecations: &mut Vec<Deprecation>) -> Result<()> {
        if self.items.is_empty() {
            return Ok(());
        }
        let mut seen = BTreeSet::new();
        let existing_vars: BTreeSet<String> = spec.vars.iter().map(|v| v.name.clone()).collect();
        let existing_actions: BTreeSet<String> = spec.actions.iter().map(|a| a.name.clone()).collect();
        for f in &self.items {
            if !seen.insert(f.name()) {
                return Err(Error::at(f.line(), format!("duplicate fault `{}` in `spec {}`", f.name(), spec.name)));
            }
        }
        for action in &mut spec.actions {
            for (_, dom) in &mut action.params {
                *dom = rewrite_calls(dom, &self.items, deprecations)?;
            }
            if let Some(guard) = &mut action.guard {
                *guard = rewrite_calls(guard, &self.items, deprecations)?;
            }
            action.body = rewrite_calls(&action.body, &self.items, deprecations)?;
        }
        for inv in spec.invariants.iter_mut().chain(&mut spec.lemmas).chain(&mut spec.covers) {
            inv.expr = rewrite_calls(&inv.expr, &self.items, deprecations)?;
        }
        for prop in &mut spec.properties {
            for part in prop.formula.parts_mut() {
                *part = rewrite_calls(part, &self.items, deprecations)?;
            }
        }
        let ensure_var = |name: &str, line: u32| -> Result<()> {
            if existing_vars.contains(name) {
                Err(Error::at(line, format!("fault generated variable `{name}` collides with an existing var")))
            } else {
                Ok(())
            }
        };
        let ensure_action = |name: &str, line: u32| -> Result<()> {
            if existing_actions.contains(name) {
                Err(Error::at(line, format!("fault generated action `{name}` collides with an existing action")))
            } else {
                Ok(())
            }
        };
        for f in &self.items {
            match f {
                FaultKind::Late { name, elem, ty, capacity: _, budget, droppable, body, line } => {
                    let pending_var = format!("{name}_pending");
                    ensure_var(&pending_var, *line)?;
                    let ty_s = render(ty);
                    spec.vars.push(Var {
                        name: pending_var.clone(),
                        ty: toks(&format!("Vec<{ty_s}>"), *line),
                        init: toks("Vec::new()", *line),
                    });
                    if budget.is_some() {
                        let fv = format!("{name}_faults");
                        ensure_var(&fv, *line)?;
                        spec.vars.push(Var {
                            name: fv,
                            ty: toks("u64", *line),
                            init: toks("0", *line),
                        });
                    }
                    let apply_name = format!("apply_{name}");
                    ensure_action(&apply_name, *line)?;
                    let apply_body = format!("let {elem}: {ty_s} = {pending_var}.remove(idx); {{ {} }}", render(&rewrite_calls(body, &self.items, deprecations)?));
                    spec.actions.push(Action {
                        name: apply_name,
                        fair: None,
                        params: vec![("idx".into(), toks(&format!("0..{pending_var}.len()"), *line))],
                        types: vec![Some(toks("usize", *line))],
                        guard: None,
                        split: Vec::new(),
                        body: toks(&apply_body, *line),
                        line: *line,
                    });
                    if *droppable {
                        let drop_name = format!("drop_{name}");
                        ensure_action(&drop_name, *line)?;
                        spec.actions.push(Action {
                            name: drop_name,
                            fair: None,
                            params: vec![("idx".into(), toks(&format!("0..{pending_var}.len()"), *line))],
                            types: vec![Some(toks("usize", *line))],
                            guard: None,
                            split: Vec::new(),
                            body: toks(&format!("let _ = {pending_var}.remove(idx);"), *line),
                            line: *line,
                        });
                    }
                }
                FaultKind::Session { name, budget, body, line } => {
                    let action_name = format!("{name}_session_lost");
                    ensure_action(&action_name, *line)?;
                    let (guard, body_text) = match budget {
                        Some(b) => {
                            let fv = format!("{name}_faults");
                            ensure_var(&fv, *line)?;
                            spec.vars.push(Var {
                                name: fv.clone(),
                                ty: toks("u64", *line),
                                init: toks("0", *line),
                            });
                            (
                                Some(toks(&format!("{fv} < {b}"), *line)),
                                format!("{fv} += 1; {{ {} }}", render(&rewrite_calls(body, &self.items, deprecations)?)),
                            )
                        }
                        None => (None, render(&rewrite_calls(body, &self.items, deprecations)?)),
                    };
                    spec.actions.push(Action {
                        name: action_name,
                        fair: None,
                        params: Vec::new(),
                        types: Vec::new(),
                        guard,
                        split: Vec::new(),
                        body: toks(&body_text, *line),
                        line: *line,
                    });
                }
                FaultKind::PartialDelete { name, elem, ty, capacity: _, budget, body, line } => {
                    let pending_var = format!("{name}_pending");
                    ensure_var(&pending_var, *line)?;
                    let ty_s = render(ty);
                    spec.vars.push(Var {
                        name: pending_var.clone(),
                        ty: toks(&format!("Vec<Vec<{ty_s}>>"), *line),
                        init: toks("Vec::new()", *line),
                    });
                    if budget.is_some() {
                        let fv = format!("{name}_faults");
                        ensure_var(&fv, *line)?;
                        spec.vars.push(Var {
                            name: fv,
                            ty: toks("u64", *line),
                            init: toks("0", *line),
                        });
                    }
                    let partial_name = format!("partial_{name}");
                    ensure_action(&partial_name, *line)?;
                    let partial_body = format!(
                        "let {elem}: {ty_s} = {pending_var}[idx].remove(take); if {pending_var}[idx].is_empty() {{ {pending_var}.remove(idx); }} {{ {} }}",
                        render(&rewrite_calls(body, &self.items, deprecations)?)
                    );
                    spec.actions.push(Action {
                        name: partial_name,
                        fair: None,
                        params: vec![
                            ("idx".into(), toks(&format!("0..{pending_var}.len()"), *line)),
                            ("take".into(), toks(&format!("0..{pending_var}[idx].len()"), *line)),
                        ],
                        types: vec![Some(toks("usize", *line)), Some(toks("usize", *line))],
                        guard: None,
                        split: Vec::new(),
                        body: toks(&partial_body, *line),
                        line: *line,
                    });
                }
            }
        }
        Ok(())
    }
}
