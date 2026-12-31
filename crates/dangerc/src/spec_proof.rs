//! A `spec` as a program that `danger prove` reads: its variables are the fields of one locked
//! struct, named after the spec, and each action is a process that, in one step under that lock,
//! picks its parameters and applies the action when its guard holds. A step is then exactly one
//! action, so the induction over the program's steps is the induction over the spec's actions:
//! `init => inv` and `inv(s) && guard_a(s) => inv(a(s))` for every action `a`, with the state
//! symbolic. A step whose guard is false changes nothing, which keeps every invariant.
//!
//! Each piece is written as source and parsed, with its tokens put on the line of the spec item
//! that it comes from, so that what the prover says points into the spec.

use crate::ast::{Action, Program, Refines, RustItem, Spec, Tokens};
use crate::lexer::{lex, render, Kind, Token};
use std::fmt::Write;

/// The spec that `danger prove` should read: the one named, or the only one of a file without
/// processes.
pub(crate) fn chosen<'p>(program: &'p Program, named: Option<&str>) -> Result<Option<&'p Spec>, String> {
    if let Some(name) = named {
        return program.specs.iter().find(|s| s.name == name).map(Some).ok_or_else(|| format!("no `spec {name}`"));
    }
    if !program.procs.is_empty() {
        return Ok(None);
    }
    match program.specs.as_slice() {
        [] => Ok(None),
        [one] => Ok(Some(one)),
        more => Err(format!(
            "the file has {} specs and no process: name the one to prove with --spec ({})",
            more.len(),
            more.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join(", ")
        )),
    }
}

/// Makes `source` the program that proves its spec `name`. A process proves one spec at a time, since
/// the name of the proof file and the commands that a report suggests follow from it.
pub(crate) fn enter(source: &mut crate::Source, name: &str) -> Result<(), String> {
    let spec = chosen(&source.program, Some(name)).map_err(|why| format!("{}: {why}", source.display))?.cloned();
    let spec = spec.expect("a named spec is chosen");
    source.program = lower(&source.program, &spec).map_err(|why| format!("{}: {why}", source.display))?;
    source.stem = format!("{}_{}", source.stem, spec.name.to_lowercase());
    source.crate_dir = source.home.work.join("danger").join(format!("{}-{}", source.stem, source.key));
    crate::formal::control::proves_spec(spec.name);
    Ok(())
}

/// [`tidy`] for everything that `findings` say.
pub(crate) fn tidied(findings: &mut [crate::formal::Finding], spec: &str) {
    let tidy = |text: &mut String| *text = tidy(text, spec);
    for f in findings {
        tidy(&mut f.message);
        if let Some(about) = f.subject.as_mut() {
            [&mut about.reason, &mut about.next].into_iter().chain(&mut about.stuck).for_each(tidy);
        }
    }
}

/// `program` with the spec in place of its processes and claims.
pub(crate) fn lower(program: &Program, spec: &Spec) -> Result<Program, String> {
    lower_with(program, spec, true)
}

/// [`lower`], with the cases that `cells` names each split into those cells: see [`Cells`].
pub(crate) fn lower_cells(program: &Program, spec: &Spec, cells: &Cells) -> Result<Program, String> {
    lowered(program, spec, true, cells)
}

/// [`lower`], with each `split on` hint followed or left out. A proof that does not check the
/// covers of the splits must leave them out, since without its cover a split proves nothing.
pub(crate) fn lower_with(program: &Program, spec: &Spec, splitting: bool) -> Result<Program, String> {
    lowered(program, spec, splitting, &Cells::new())
}

fn lowered(program: &Program, spec: &Spec, splitting: bool, auto: &Cells) -> Result<Program, String> {
    let unsplit;
    let spec = if splitting {
        spec
    } else {
        let mut plain = spec.clone();
        plain.actions.iter_mut().for_each(|a| a.split.clear());
        unsplit = plain;
        &unsplit
    };
    if let Some(f) = &spec.normal {
        return Err(format!("`spec {}` declares `canonicalize {f}`, which is checked by `danger check --spec {}`", spec.name, spec.name));
    }
    if spec.invariants.is_empty() && spec.lemmas.is_empty() {
        return Err(format!("`spec {}` has no invariant to prove", spec.name));
    }
    let vars: Vec<&str> = spec.vars.iter().map(|v| v.name.as_str()).collect();
    if let Some(v) = vars.iter().find(|v| **v == STATE) {
        return Err(format!("`spec {}`: a variable named `{v}` is reserved for its proof", spec.name));
    }
    let n = &spec.name;
    let ty = format!("{n}State");
    let lower = n.to_lowercase();
    if program.rust_items.iter().any(|i| i.name.as_deref() == Some(ty.as_str())) {
        return Err(format!("`spec {n}`: its proof names its state `{ty}`, which the file already declares"));
    }
    let copy = spec.vars.iter().all(|v| copyable(program, &v.ty));
    let mut items = vec![state(spec, &ty, copy)];
    let inits = inits(spec);
    let mut plan = Plan::default();
    items.push((spec.line, format!("impl Default for {ty} {{ fn default() -> Self {{ {ty} {{ {inits} }} }} }}")));
    items.push((spec.line, format!("shared {n}: Mutex<{ty}> = {ty} {{ {inits} }};")));
    let take = |name: &str| if copy { format!("{STATE}.{name}") } else { format!("{STATE}.{name}.clone()") };
    for a in &spec.actions {
        items.push(applied(program, spec, a, copy)?);
        let now = if copy { format!("*{STATE}") } else { format!("(*{STATE}).clone()") };
        let first_case = plan.cases.len();
        let param_names: Vec<&str> = a.params.iter().map(|(p, _)| p.as_str()).collect();
        let emit_state_in = |items: &mut Vec<(u32, String)>, case: &str, lets: &str, state_lets: &str, holds: &str| -> Option<String> {
            if holds.is_empty() || holds == "true" {
                return None;
            }
            let pred = format!("spec_{lower}_{case}_in");
            items.push((a.line, format!("#[allow(unused_mut, unused_variables)] fn {pred}({STATE}: {ty}) -> bool {{ {lets}{state_lets}{holds} }}")));
            Some(format!("{pred}(*{n})"))
        };
        // Parameters of a few literal values each give one process per combination: each step then
        // has its parameters as literals, so the words it reads are known and its query is small.
        let types: Vec<String> = (0..a.params.len()).map(|k| param_type(program, spec, a, k, &a.params[k].1).unwrap_or_default()).collect();
        let combinations = if a.params.is_empty() && (!a.split.is_empty() || auto.contains_key(&a.name)) { Some(vec![Vec::new()]) } else { literal_combinations(a) };
        if let Some(all) = combinations {
            // A split whose domain ends in `| _` is open: one case for each value and one for the
            // rest, so it needs no cover. The others are closed: the guard keeps the word inside.
            let (open, closed): (Vec<_>, Vec<_>) = a.split.iter().partition(|(_, d)| open_domain(d).is_some());
            let splits: Vec<(&Tokens, Vec<u64>)> = closed
                .iter()
                .map(|(on, domain)| split_values(domain).map(|v| (on, v)).ok_or_else(|| format!("`spec {n}`: `split on {} in {}`: the values must be integer literals, as `0..4` or `[0, 2, 5]`", render(on), render(domain))))
                .collect::<Result<_, _>>()?;
            let mut hinted: Vec<(String, Vec<u64>)> = Vec::new();
            for (on, domain) in &open {
                let values = open_domain(domain).and_then(|d| split_values(&d)).ok_or_else(|| format!("`spec {n}`: `split on {} in {}`: the values before `| _` must be integer literals, as `0..4 | _`", render(on), render(domain)))?;
                hinted.push((compact(on), values));
            }
            let hinted: Option<Vec<Vec<Cond>>> = (!hinted.is_empty()).then(|| product(&hinted));
            let lets = |values: &[u64]| -> String { a.params.iter().zip(values).zip(&types).map(|(((p, _), v), ty)| format!("let {p}: {ty} = {v}; ")).collect() };
            let state_lets: String = spec.vars.iter().map(|v| format!("let mut {}: {} = {}; ", v.name, render(&v.ty), take(&v.name))).collect();
            let guard = a.guard.as_ref().map_or_else(|| "true".to_owned(), |g| render(g));
            // A case in cells: one process for each, and the cover that they are all of the case's steps.
            let cellular = |items: &mut Vec<(u32, String)>, plan: &mut Plan, unit: &str, unit_shown: &str, unit_holds: &[String], unit_fixed: &str, values: &[u64], lets: &str, cells: &[Vec<Cond>]| {
                let mut each: Vec<String> = Vec::new();
                let param_conds: Vec<(usize, ParamCond)> = values.iter().enumerate().map(|(i, v)| (i, ParamCond::Is(*v))).collect();
                for (c, cell) in cells.iter().enumerate() {
                    let case = format!("{unit}_s{c}");
                    let mine: Vec<String> = cell.iter().map(Cond::holds).collect();
                    each.push(if mine.is_empty() { "true".to_owned() } else { format!("({})", mine.join(" && ")) });
                    let holds: Vec<String> = unit_holds.iter().cloned().chain(mine).collect();
                    let holds = if holds.is_empty() { "true".to_owned() } else { holds.join(" && ") };
                    let fixed: String = unit_fixed.to_owned() + &cell.iter().filter_map(|c| c.fixed(&vars)).collect::<String>();
                    let named: Vec<String> = cell.iter().map(Cond::shown).collect();
                    let shown = if named.is_empty() {
                        unit_shown.to_owned()
                    } else if unit_shown.contains(" with ") {
                        format!("{unit_shown}, {}", named.join(", "))
                    } else {
                        format!("{unit_shown} with {}", named.join(", "))
                    };
                    let mut f = format!("#[allow(unused_mut, unused_variables)] fn spec_{lower}_{case}({STATE}: {ty}) -> {ty} {{ {lets}{state_lets}");
                    write!(f, "if {holds} {{ {fixed}if {guard} {{ {} }} }} {ty} {{ {} }} }}", render(&a.body), vars.join(", ")).unwrap();
                    items.push((a.line, f));
                    let enabled = format!("spec_{lower}_{case}_enabled");
                    items.push((a.line, format!("#[allow(unused_mut, unused_variables)] fn {enabled}({STATE}: {ty}) -> bool {{ {lets}{state_lets}if {holds} {{ {fixed}{guard} }} else {{ false }} }}")));
                    let state_in = emit_state_in(items, &case, lets, &state_lets, &holds);
                    SHOWN.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push((case.clone(), shown.clone()));
                    let now = if copy { format!("*{STATE}") } else { format!("(*{STATE}).clone()") };
                    items.push((a.line, format!("proc {case} {{ loop {{ lock {STATE} = {n} {{ *{STATE} = spec_{lower}_{case}({now}); }} }} }}")));
                    plan.cases.push(Case {
                        process: case,
                        shown,
                        enabled: Some(format!("{enabled}(*{n})")),
                        action: a.name.clone(),
                        unit: unit.to_owned(),
                        of: unit_shown.to_owned(),
                        cell: cell.clone(),
                        symbolic_params: Vec::new(),
                        batch: Some(BatchSelector { params: param_conds.clone(), state: state_in }),
                    });
                }
                // That the cells are all of the case: no step of it is in none of them.
                let outside = format!("spec_{lower}_{unit}_cells");
                let unit_holds = if unit_holds.is_empty() { "true".to_owned() } else { unit_holds.join(" && ") };
                items.push((a.line, format!("#[allow(unused_mut, unused_variables)] fn {outside}({STATE}: {ty}) -> bool {{ {lets}{state_lets}({guard}) && ({unit_holds}) && !({}) }}", each.join(" || "))));
                plan.covers.push(Cover { shown: unit_shown.to_owned(), split: hint(cells), outside: format!("{outside}(*{n})"), line: a.line, unit: unit.to_owned(), cells: true });
            };
            for values in all {
                let at = if values.is_empty() { String::new() } else { format!("_at_{}", values.iter().map(u64::to_string).collect::<Vec<_>>().join("_")) };
                let name = format!("{}{at}", a.name);
                let args: String = values.iter().zip(&types).map(|(v, ty)| format!(", {v} as {ty}")).collect();
                let shown = if values.is_empty() { a.name.clone() } else { format!("{}({})", a.name, values.iter().map(u64::to_string).collect::<Vec<_>>().join(", ")) };
                if splits.is_empty() {
                    if let Some(cells) = auto.get(&name).or(hinted.as_ref()) {
                        cellular(&mut items, &mut plan, &name, &shown, &[], "", &values, &lets(&values), cells);
                        continue;
                    }
                    SHOWN.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push((name.clone(), shown.clone()));
                    let apply = format!("*{STATE} = spec_{lower}_{}({now}{args});", a.name);
                    items.push((a.line, format!("proc {name} {{ loop {{ lock {STATE} = {n} {{ {apply} }} }} }}")));
                    let params = values.iter().enumerate().map(|(i, v)| (i, ParamCond::Is(*v))).collect();
                    plan.cases.push(Case {
                        process: name.clone(),
                        shown: shown.clone(),
                        enabled: None,
                        action: a.name.clone(),
                        unit: name,
                        of: shown,
                        cell: Vec::new(),
                        symbolic_params: Vec::new(),
                        batch: Some(BatchSelector { params, state: None }),
                    });
                    continue;
                }
                // That the guard keeps every split word in its domain.
                let within: Vec<String> = splits.iter().map(|(on, vs)| format!("({})", vs.iter().map(|v| format!("({}) == {v}", render(on))).collect::<Vec<_>>().join(" || "))).collect();
                let outside = format!("spec_{lower}_{name}_outside");
                items.push((a.line, format!("#[allow(unused_mut, unused_variables)] fn {outside}({STATE}: {ty}) -> bool {{ {}{state_lets}({guard}) && !({}) }}", lets(&values), within.join(" && "))));
                let split = closed.iter().map(|(on, d)| format!("{} in {}", compact(on), compact(d))).collect::<Vec<_>>().join(", ");
                plan.covers.push(Cover { shown: shown.clone(), split, outside: format!("{outside}(*{n})"), line: a.line, unit: name.clone(), cells: false });
                let mut picked: Vec<Vec<u64>> = vec![Vec::new()];
                for (_, vs) in &splits {
                    picked = picked.into_iter().flat_map(|done| vs.iter().map(move |v| [done.clone(), vec![*v]].concat())).collect();
                }
                for (c, chosen) in picked.iter().enumerate() {
                    let case = format!("{name}_c{c}");
                    let named: Vec<String> = splits.iter().zip(chosen).map(|((on, _), v)| format!("{} == {v}", compact(on))).collect();
                    let shown = format!("{shown} with {}", named.join(", "));
                    let holds: Vec<String> = splits.iter().zip(chosen).map(|((on, _), v)| format!("({}) == {v}", render(on))).collect();
                    // Where a split word is a place, it is written with the value it has, so that what
                    // reads it reads a literal.
                    let fixed: String = splits.iter().zip(chosen).filter(|((on, _), _)| is_place(on, &vars)).map(|((on, _), v)| format!("{} = {v}; ", render(on))).collect();
                    if let Some(cells) = auto.get(&case).or(hinted.as_ref()) {
                        cellular(&mut items, &mut plan, &case, &shown, &holds, &fixed, &values, &lets(&values), cells);
                        continue;
                    }
                    let holds_str = holds.join(" && ");
                    let body = format!("if {holds_str} {{ {fixed}if {guard} {{ {} }} }}", render(&a.body));
                    let mut f = format!("#[allow(unused_mut, unused_variables)] fn spec_{lower}_{case}({STATE}: {ty}) -> {ty} {{ {}{state_lets}", lets(&values));
                    write!(f, "{body} {ty} {{ {} }} }}", vars.join(", ")).unwrap();
                    items.push((a.line, f));
                    let enabled = format!("spec_{lower}_{case}_enabled");
                    items.push((a.line, format!("#[allow(unused_mut, unused_variables)] fn {enabled}({STATE}: {ty}) -> bool {{ {}{state_lets}if {holds_str} {{ {fixed}{guard} }} else {{ false }} }}", lets(&values))));
                    let state_in = emit_state_in(&mut items, &case, &lets(&values), &state_lets, &holds_str);
                    SHOWN.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push((case.clone(), shown.clone()));
                    let apply = format!("*{STATE} = spec_{lower}_{case}({now});");
                    items.push((a.line, format!("proc {case} {{ loop {{ lock {STATE} = {n} {{ {apply} }} }} }}")));
                    let params = values.iter().enumerate().map(|(i, v)| (i, ParamCond::Is(*v))).collect();
                    plan.cases.push(Case {
                        process: case.clone(),
                        shown: shown.clone(),
                        enabled: Some(format!("{enabled}(*{n})")),
                        action: a.name.clone(),
                        unit: case,
                        of: shown,
                        cell: Vec::new(),
                        symbolic_params: Vec::new(),
                        batch: Some(BatchSelector { params, state: state_in }),
                    });
                }
            }
        } else if auto.contains_key(&a.name) || !a.split.is_empty() {
            let (open, closed): (Vec<_>, Vec<_>) = a.split.iter().partition(|(_, d)| open_domain(d).is_some());
            let mut split_factors: Vec<Vec<Cond>> = Vec::new();
            let mut closed_state: Vec<(&Tokens, Vec<u64>)> = Vec::new();
            let mut closed_param_missing: Vec<(String, String, Vec<u64>, bool)> = Vec::new();
            for (on, domain) in &closed {
                let values = split_values(domain).ok_or_else(|| format!("`spec {n}`: `split on {} in {}`: the values must be integer literals, as `0..4` or `[0, 2, 5]`", render(on), render(domain)))?;
                let key = compact(on);
                split_factors.push(values.iter().map(|v| Cond::Is(key.clone(), *v)).collect());
                if let Some(pos) = param_names.iter().position(|p| *p == key) {
                    let (_, pdom) = &a.params[pos];
                    match split_values(pdom) {
                        Some(dom_vals) => {
                            let missing: Vec<u64> = dom_vals.into_iter().filter(|v| !values.contains(v)).collect();
                            if !missing.is_empty() {
                                closed_param_missing.push((key, types[pos].clone(), missing, false));
                            }
                        }
                        None => closed_param_missing.push((key, types[pos].clone(), Vec::new(), true)),
                    }
                } else {
                    closed_state.push((on, values));
                }
            }
            for (on, domain) in &open {
                let values = open_domain(domain).and_then(|d| split_values(&d)).ok_or_else(|| format!("`spec {n}`: `split on {} in {}`: the values before `| _` must be integer literals, as `0..4 | _`", render(on), render(domain)))?;
                let key = compact(on);
                let mut factor: Vec<Cond> = values.iter().map(|v| Cond::Is(key.clone(), *v)).collect();
                factor.push(Cond::Outside(key, values));
                split_factors.push(factor);
            }
            let cells: Vec<Vec<Cond>> = if let Some(cells) = auto.get(&a.name) {
                cells.clone()
            } else {
                let mut prod: Vec<Vec<Cond>> = vec![Vec::new()];
                for factor in &split_factors {
                    prod = prod.into_iter().flat_map(|done| factor.iter().map(move |c| [done.clone(), vec![c.clone()]].concat())).collect();
                }
                prod
            };
            let state_lets: String = spec.vars.iter().map(|v| format!("let mut {}: {} = {}; ", v.name, render(&v.ty), take(&v.name))).collect();
            let guard = a.guard.as_ref().map_or_else(|| "true".to_owned(), |g| render(g));
            let mut each: Vec<String> = Vec::new();
            let mut needs_state_cover = false;
            for (c, cell) in cells.iter().enumerate() {
                let case = format!("{}_s{c}", a.name);
                let mut fixed_lets = String::new();
                let mut fn_params = String::new();
                let mut call_picks = String::new();
                let mut some_checks = Vec::new();
                let mut sym_params = Vec::new();
                let mut holds_parts = Vec::new();
                let mut state_fixed = String::new();
                let mut batch_params = Vec::new();
                let mut unfixed_params = Vec::new();
                for ((p, domain), ty_str) in a.params.iter().zip(&types) {
                    if let Some(Cond::Is(_, v)) = cell.iter().find(|cond| matches!(cond, Cond::Is(w, _) if w == p)) {
                        write!(fixed_lets, "let {p}: {ty_str} = {v}; ").unwrap();
                        if let Some(check) = nonempty(&reading(domain, &vars)) {
                            let _ = check;
                            if let Some((lo, hi)) = literal_range(domain) {
                                if *v < lo || *v >= hi {
                                    holds_parts.push("false".to_owned());
                                }
                            } else if let Some(vs) = split_values(domain) {
                                if !vs.contains(v) {
                                    holds_parts.push("false".to_owned());
                                }
                            } else {
                                holds_parts.push(format!("({}).contains(&{v})", render(domain)));
                            }
                        }
                    } else {
                        write!(fn_params, ", {p}: {ty_str}").unwrap();
                        write!(call_picks, ", choose({})", render(&reading(domain, &vars))).unwrap();
                        if let Some(check) = nonempty(&reading(domain, &vars)) {
                            some_checks.push(check);
                        }
                        sym_params.push((p.clone(), split_values(domain).filter(|v| v.len() <= 64)));
                        unfixed_params.push(p.as_str());
                        for cond in cell.iter().filter(|cond| cond.word() == p) {
                            holds_parts.push(cond.holds());
                        }
                    }
                }
                for cond in cell.iter() {
                    if let Some(pos) = param_names.iter().position(|p| *p == cond.word()) {
                        let pcond = match cond {
                            Cond::Is(_, v) => ParamCond::Is(*v),
                            Cond::Outside(_, vs) => ParamCond::Outside(vs.clone()),
                        };
                        batch_params.push((pos, pcond));
                    }
                }
                let mut state_holds = Vec::new();
                for cond in cell.iter().filter(|cond| !param_names.contains(&cond.word())) {
                    let h = cond.holds();
                    holds_parts.push(h.clone());
                    state_holds.push(h);
                    if let Some(f) = cond.fixed(&vars) {
                        state_fixed.push_str(&f);
                    }
                    needs_state_cover = true;
                }
                let mine: Vec<String> = cell.iter().filter(|cond| !param_names.contains(&cond.word())).map(Cond::holds).collect();
                if !mine.is_empty() {
                    each.push(format!("({})", mine.join(" && ")));
                }
                let holds = if holds_parts.is_empty() { "true".to_owned() } else { holds_parts.join(" && ") };
                let named: Vec<String> = cell.iter().map(Cond::shown).collect();
                let shown = if named.is_empty() { a.name.clone() } else { format!("{} with {}", a.name, named.join(", ")) };
                let mut f = format!("#[allow(unused_mut, unused_variables)] fn spec_{lower}_{case}({STATE}: {ty}{fn_params}) -> {ty} {{ {fixed_lets}{state_lets}");
                write!(f, "if {holds} {{ {state_fixed}if {guard} {{ {} }} }} {ty} {{ {} }} }}", render(&a.body), vars.join(", ")).unwrap();
                items.push((a.line, f));
                let enabled = if sym_params.is_empty() {
                    let en = format!("spec_{lower}_{case}_enabled");
                    items.push((a.line, format!("#[allow(unused_mut, unused_variables)] fn {en}({STATE}: {ty}) -> bool {{ {fixed_lets}{state_lets}if {holds} {{ {state_fixed}{guard} }} else {{ false }} }}")));
                    Some(format!("{en}(*{n})"))
                } else {
                    None
                };
                let state_mentions_param = state_holds.iter().any(|h| {
                    lex(h).ok().is_some_and(|ts| {
                        ts.iter().enumerate().any(|(i, t)| {
                            t.kind == Kind::Ident
                                && unfixed_params.contains(&t.text.as_str())
                                && (i == 0 || (!ts[i - 1].is(".") && !ts[i - 1].is("::")))
                        })
                    })
                });
                let batch = if state_mentions_param {
                    None
                } else {
                    let state_in = emit_state_in(&mut items, &case, "", &state_lets, &state_holds.join(" && "));
                    Some(BatchSelector { params: batch_params, state: state_in })
                };
                SHOWN.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push((case.clone(), shown.clone()));
                let apply = format!("*{STATE} = spec_{lower}_{case}({now}{call_picks});");
                let apply = if some_checks.is_empty() { apply } else { format!("if {} {{ {apply} }}", some_checks.join(" && ")) };
                items.push((a.line, format!("proc {case} {{ loop {{ lock {STATE} = {n} {{ {apply} }} }} }}")));
                plan.cases.push(Case {
                    process: case,
                    shown,
                    enabled,
                    action: a.name.clone(),
                    unit: a.name.clone(),
                    of: a.name.clone(),
                    cell: cell.clone(),
                    symbolic_params: sym_params,
                    batch,
                });
            }
            if !closed_param_missing.is_empty() {
                let outside = format!("spec_{lower}_{}_param_outside", a.name);
                let mut checks = Vec::new();
                for (p, ty_str, missing, dynamic) in &closed_param_missing {
                    if *dynamic {
                        checks.push("true".to_owned());
                    } else {
                        for v in missing {
                            let mut all_p = String::new();
                            for ((pn, _), pt) in a.params.iter().zip(&types) {
                                if pn == p {
                                    write!(all_p, "let {pn}: {pt} = {v}; ").unwrap();
                                } else {
                                    write!(all_p, "let {pn}: {pt} = 0; ").unwrap();
                                }
                            }
                            let _ = ty_str;
                            checks.push(format!("{{ {all_p}({guard}) }}"));
                        }
                    }
                }
                items.push((a.line, format!("#[allow(unused_mut, unused_variables)] fn {outside}({STATE}: {ty}) -> bool {{ {state_lets}{} }}", checks.join(" || "))));
                plan.covers.push(Cover { shown: a.name.clone(), split: hint(&cells), outside: format!("{outside}(*{n})"), line: a.line, unit: a.name.clone(), cells: false });
            } else if needs_state_cover && !closed_state.is_empty() {
                let within: Vec<String> = closed_state.iter().map(|(on, vs)| format!("({})", vs.iter().map(|v| format!("({}) == {v}", render(on))).collect::<Vec<_>>().join(" || "))).collect();
                let outside = format!("spec_{lower}_{}_outside", a.name);
                let body = if a.params.is_empty() { format!("({guard}) && !({})", within.join(" && ")) } else { format!("!({})", within.join(" && ")) };
                items.push((a.line, format!("#[allow(unused_mut, unused_variables)] fn {outside}({STATE}: {ty}) -> bool {{ {state_lets}{body} }}")));
                plan.covers.push(Cover { shown: a.name.clone(), split: hint(&cells), outside: format!("{outside}(*{n})"), line: a.line, unit: a.name.clone(), cells: false });
            } else if needs_state_cover && !each.is_empty() {
                let outside = format!("spec_{lower}_{}_cells", a.name);
                let body = if a.params.is_empty() { format!("({guard}) && !({})", each.join(" || ")) } else { format!("!({})", each.join(" || ")) };
                items.push((a.line, format!("#[allow(unused_mut, unused_variables)] fn {outside}({STATE}: {ty}) -> bool {{ {state_lets}{body} }}")));
                plan.covers.push(Cover { shown: a.name.clone(), split: hint(&cells), outside: format!("{outside}(*{n})"), line: a.line, unit: a.name.clone(), cells: true });
            }
        } else {
            let picks: String = a.params.iter().map(|(_, domain)| format!(", choose({})", render(&reading(domain, &vars)))).collect();
            // An empty range of a parameter leaves the action disabled, as the explorer has it.
            let some: Vec<String> = a.params.iter().filter_map(|(_, domain)| nonempty(&reading(domain, &vars))).collect();
            let apply = format!("*{STATE} = spec_{lower}_{}({now}{picks});", a.name);
            let apply = if some.is_empty() { apply } else { format!("if {} {{ {apply} }}", some.join(" && ")) };
            items.push((a.line, format!("proc {} {{ loop {{ lock {STATE} = {n} {{ {apply} }} }} }}", a.name)));
            let symbolic_params = a.params.iter().map(|(p, d)| (p.clone(), split_values(d).filter(|v| v.len() <= 64))).collect();
            plan.cases.push(Case { process: a.name.clone(), shown: a.name.clone(), enabled: None, action: a.name.clone(), unit: a.name.clone(), of: a.name.clone(), cell: Vec::new(), symbolic_params, batch: None });
        }
        let batch_indices: Vec<usize> = (first_case..plan.cases.len()).filter(|&idx| plan.cases[idx].batch.is_some()).collect();
        if batch_indices.len() >= 2 {
            let picks: String = a.params.iter().map(|(_, domain)| format!(", choose({})", render(&reading(domain, &vars)))).collect();
            let some: Vec<String> = a.params.iter().filter_map(|(_, domain)| nonempty(&reading(domain, &vars))).collect();
            let apply = format!("*{STATE} = spec_{lower}_{}({now}{picks});", a.name);
            let apply = if some.is_empty() { apply } else { format!("if {} {{ {apply} }}", some.join(" && ")) };
            let proc_src = format!("proc {} {{ loop {{ lock {STATE} = {n} {{ {apply} }} }} }}", a.name);
            if let Ok(mut batch_prog) = parsed(n, &[(a.line, proc_src)]) {
                if let Some(proc) = batch_prog.procs.pop() {
                    plan.batches.push(Batch { proc, cases: batch_indices });
                }
            }
        }
    }
    let claims = spec.invariants.iter().map(|i| ("invariant", i)).chain(spec.lemmas.iter().map(|l| ("lemma", l)));
    for (keyword, claim) in claims {
        let line = claim.expr.first().map_or(spec.line, |t| t.line);
        let read: Vec<&str> = vars.iter().copied().filter(|v| claim.expr.iter().any(|t| t.kind == Kind::Ident && t.text == *v)).collect();
        let lets: String = spec
            .vars
            .iter()
            .filter(|v| read.contains(&v.name.as_str()))
            .map(|v| format!("let {}: {} = {}; ", v.name, render(&v.ty), take(&v.name)))
            .collect();
        items.push((line, format!("fn spec_{lower}_{keyword}_{}({STATE}: {ty}) -> bool {{ {lets}{} }}", claim.name, render(&claim.expr))));
        let now = if copy { format!("*{n}") } else { format!("(*{n}).clone()") };
        items.push((line, format!("{keyword} {}: spec_{lower}_{keyword}_{}({now});", claim.name, claim.name)));
    }
    let made = parsed(n, &items)?;
    let mut out = program.clone();
    out.procs = made.procs;
    out.shared = made.shared;
    out.invariants = made.invariants;
    out.lemmas = made.lemmas;
    for claim in out.invariants.iter_mut().chain(&mut out.lemmas) {
        claim.by = spec.invariants.iter().chain(&spec.lemmas).find(|c| c.name == claim.name).and_then(|c| c.by.clone());
    }
    out.rust_items.extend(made.rust_items);
    out.auxes.clear();
    out.transitions.clear();
    out.properties.clear();
    out.fairness.clear();
    out.specs.clear();
    out.refinements.clear();
    out.abstractions.clear();
    out.monitors.clear();
    out.expectations.clear();
    out.contracts.clear();
    out.bindings.clear();
    out.recoveries.clear();
    out.invariant_scopes.clear();
    let names: Vec<&str> = spec.invariants.iter().chain(&spec.lemmas).map(|c| c.name.as_str()).collect();
    out.acceptances.retain(|a| names.contains(&a.claim.as_str()));
    *PLAN.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = Some(plan);
    Ok(out)
}

/// The struct of a spec's variables.
pub(crate) fn state(spec: &Spec, ty: &str, copy: bool) -> (u32, String) {
    let fields: String = spec.vars.iter().map(|v| format!("pub {}: {}, ", v.name, render(&v.ty))).collect();
    let derive = if copy { "Clone, Copy, PartialEq, Eq, Hash, Debug" } else { "Clone, PartialEq, Eq, Hash, Debug" };
    (spec.line, format!("#[derive({derive})] struct {ty} {{ {fields}}}"))
}

pub(crate) fn inits(spec: &Spec) -> String {
    let inits: Vec<String> = spec.vars.iter().map(|v| format!("{}: {}", v.name, render(&v.init))).collect();
    inits.join(", ")
}

/// The state after the action `a`, or the same one where its guard is false.
pub(crate) fn applied(program: &Program, spec: &Spec, a: &Action, copy: bool) -> Result<(u32, String), String> {
    let mut types = Vec::with_capacity(a.params.len());
    for (k, (param, domain)) in a.params.iter().enumerate() {
        let Some(ty) = param_type(program, spec, a, k, domain) else {
            return Err(format!("line {}: nothing says the integer type of `{param}` in `{}`: write it, as in `{param}: u64 in {}`", a.line, a.name, render(domain)));
        };
        types.push(ty);
    }
    Ok(applied_with_types(spec, a, copy, &types))
}

/// [`applied`] using caller-resolved parameter types (including structs, enums, and `bool`).
pub(crate) fn applied_with_types(spec: &Spec, a: &Action, copy: bool, types: &[String]) -> (u32, String) {
    let (ty, lower) = (format!("{}State", spec.name), spec.name.to_lowercase());
    let mut f = format!("#[allow(unused_mut, unused_variables)] fn spec_{lower}_{}({STATE}: {ty}", a.name);
    for ((param, _), pty) in a.params.iter().zip(types) {
        write!(f, ", {param}: {pty}").unwrap();
    }
    f.push_str(&format!(") -> {ty} {{ "));
    for v in &spec.vars {
        let take = if copy { "" } else { ".clone()" };
        write!(f, "let mut {}: {} = {STATE}.{}{take}; ", v.name, render(&v.ty), v.name).unwrap();
    }
    let guard = a.guard.as_ref().map_or_else(|| "true".to_owned(), |g| render(g));
    let vars: Vec<&str> = spec.vars.iter().map(|v| v.name.as_str()).collect();
    write!(f, "if {guard} {{ {} }} {ty} {{ {} }} }}", render(&a.body), vars.join(", ")).unwrap();
    (a.line, f)
}

fn parsed(name: &str, items: &[(u32, String)]) -> Result<Program, String> {
    let mut tokens: Vec<Token> = Vec::new();
    for (line, text) in items {
        let lexed = lex(text).map_err(|e| format!("`spec {name}` cannot be written for the prover: {}", e.message))?;
        tokens.extend(lexed.into_iter().map(|t| Token { line: *line, ..t }));
    }
    crate::parser::parse(tokens).map_err(|e| format!("`spec {name}` cannot be written for the prover: line {}: {}", e.line, e.message))
}

/// What the explorer evaluates in each state to check `r`: the state that the program's stands for, the
/// spec's first state and every action from there. The predicate is true, and fails to compute where
/// any of them does. The items are what it calls.
pub(crate) fn evaluated(program: &Program, r: &Refines) -> Result<(Vec<RustItem>, Tokens), String> {
    let spec = program.specs.iter().find(|s| s.name == r.spec).ok_or_else(|| format!("no `spec {}`", r.spec))?;
    let (ty, lower) = (format!("{}State", spec.name), spec.name.to_lowercase());
    let whole = format!("refined_{lower}");
    let vars = || spec.vars.iter().map(|v| v.name.as_str());
    let taken = |name: &str| program.rust_items.iter().any(|i| i.name.as_deref() == Some(name));
    if taken(&ty) || taken(&whole) || spec.actions.iter().any(|a| taken(&format!("spec_{lower}_{}", a.name))) || vars().any(|v| v == STATE) {
        return Err(format!("`spec {}` uses a name that its proof needs", spec.name));
    }
    let copy = spec.vars.iter().all(|v| copyable(program, &v.ty));
    let mut items = vec![state(spec, &ty, copy)];
    let mut f = format!("fn {whole}({STATE}: {ty}) -> bool {{ let first: {ty} = {ty} {{ {} }}; ", inits(spec));
    for v in &spec.vars {
        write!(f, "let {}: {} = {STATE}.{}.clone(); ", v.name, render(&v.ty), v.name).unwrap();
    }
    for a in &spec.actions {
        items.push(applied(program, spec, a, copy)?);
        let args: String = a.params.iter().map(|(param, _)| format!(", {param}")).collect();
        let call = format!("{{ let next: {ty} = spec_{lower}_{}({STATE}.clone(){args}); true }}", a.name);
        let each = a.params.iter().rev().fold(call, |inner, (param, domain)| format!("({}).all(|{param}| {inner})", render(domain)));
        write!(f, "let {}_runs: bool = {each}; ", a.name).unwrap();
    }
    f.push_str("true }");
    items.push((spec.line, f));
    let fields: Vec<String> = r.fields.iter().map(|(name, e)| format!("{name}: {{ {} }}", render(e))).collect();
    let made = parsed(&spec.name, &items)?;
    Ok((made.rust_items, crate::sugar::toks(&format!("{whole}({ty} {{ {} }})", fields.join(", ")), r.line)))
}

/// How the proof of a spec goes by cases: one process for each, and what covers the splits.
#[derive(Debug, Clone, Default)]
pub(crate) struct Plan {
    pub cases: Vec<Case>,
    pub covers: Vec<Cover>,
    pub batches: Vec<Batch>,
}

impl Plan {
    pub(crate) fn retain_cases(&mut self, keep: impl Fn(&Case) -> bool) {
        let mut remap = vec![None; self.cases.len()];
        let mut kept = Vec::new();
        for (old, case) in self.cases.drain(..).enumerate() {
            if keep(&case) {
                remap[old] = Some(kept.len());
                kept.push(case);
            }
        }
        self.cases = kept;
        self.batches.retain_mut(|b| {
            b.cases = b.cases.iter().filter_map(|&idx| remap.get(idx).copied().flatten()).collect();
            b.cases.len() >= 2
        });
    }
}

/// An unsplit action process shared by multiple split/parameter cases in one symbolic step.
#[derive(Debug, Clone)]
pub(crate) struct Batch {
    pub proc: crate::ast::Proc,
    pub cases: Vec<usize>,
}

#[derive(Debug, Clone)]
pub(crate) enum ParamCond {
    Is(u64),
    Outside(Vec<u64>),
}

#[derive(Debug, Clone, Default)]
pub(crate) struct BatchSelector {
    pub params: Vec<(usize, ParamCond)>,
    pub state: Option<String>,
}

/// One process of the lowered program: an action, its literal parameters and split values.
#[derive(Debug, Clone)]
pub(crate) struct Case {
    pub process: String,
    /// The action as the spec writes it, with the values of this case.
    pub shown: String,
    /// A predicate, on the spec's shared state, of whether this case can step at all.
    pub enabled: Option<String>,
    pub action: String,
    /// The process that this case is a cell of, and how the spec writes it: itself where it has no cell.
    pub unit: String,
    pub of: String,
    /// The conditions of its cell, none where the case is not split into cells.
    pub cell: Vec<Cond>,
    /// Unfixed action parameters chosen by this process, with literal domain values when finite and small.
    pub symbolic_params: Vec<(String, Option<Vec<u64>>)>,
    /// Selector inside this action's shared unsplit `Batch`, when eligible.
    pub batch: Option<BatchSelector>,
}

/// That a split action's guard keeps each split word in its domain.
#[derive(Debug, Clone)]
pub(crate) struct Cover {
    pub shown: String,
    pub split: String,
    /// A predicate on the shared state that is true where the guard holds outside the domains.
    pub outside: String,
    pub line: u32,
    /// The process whose steps it covers, and whether it covers its cells, which hold by construction.
    pub unit: String,
    pub cells: bool,
}

/// One condition of a cell: a word at one value, or at none of a split's values.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Cond {
    Is(String, u64),
    Outside(String, Vec<u64>),
}

impl Cond {
    pub fn word(&self) -> &str {
        match self {
            Cond::Is(w, _) | Cond::Outside(w, _) => w,
        }
    }

    /// The condition as source.
    fn holds(&self) -> String {
        match self {
            Cond::Is(w, v) => format!("({w}) == {v}"),
            Cond::Outside(w, vs) => format!("!({})", within(w, vs)),
        }
    }

    /// Where the word is a place of the state and has one value, its write of that value.
    fn fixed(&self, vars: &[&str]) -> Option<String> {
        let Cond::Is(w, v) = self else { return None };
        let tokens = lex(w).ok()?;
        is_place(&tokens, vars).then(|| format!("{w} = {v}; "))
    }

    pub fn shown(&self) -> String {
        match self {
            Cond::Is(w, v) => format!("{w} == {v}"),
            Cond::Outside(w, vs) => format!("{w} not in {}", domain_text(vs)),
        }
    }
}

/// The cells that some cases of a spec are split into, by the process of the case unsplit. Each cell
/// is a conjunction of conditions, and the cells of a case are all of its states by construction:
/// they come of splitting one cell on a word's values, one cell each, and one for the rest. A cover
/// proves that too.
pub(crate) type Cells = std::collections::BTreeMap<String, Vec<Vec<Cond>>>;

/// The cells of every combination of the values of `words`, each with one cell for the rest.
fn product(words: &[(String, Vec<u64>)]) -> Vec<Vec<Cond>> {
    let mut out: Vec<Vec<Cond>> = vec![Vec::new()];
    for (w, vs) in words {
        out = out.into_iter().flat_map(|done| vs.iter().map(|v| Cond::Is(w.clone(), *v)).chain([Cond::Outside(w.clone(), vs.clone())]).map(move |c| [done.clone(), vec![c]].concat())).collect();
    }
    out
}

/// That `w` has one of `values`, as source.
fn within(w: &str, values: &[u64]) -> String {
    match (values.first(), values.last()) {
        (Some(&lo), Some(&hi)) if values.windows(2).all(|p| p[1] == p[0] + 1) && hi < u64::MAX => {
            if lo == 0 { format!("({w}) < {}", hi + 1) } else { format!("({lo} <= ({w}) && ({w}) < {})", hi + 1) }
        }
        _ if values.is_empty() => "false".to_owned(),
        _ => values.iter().map(|v| format!("({w}) == {v}")).collect::<Vec<_>>().join(" || "),
    }
}

/// `values` as a spec writes a split domain.
pub(crate) fn domain_text(values: &[u64]) -> String {
    match (values.first(), values.last()) {
        (Some(&lo), Some(&hi)) if values.len() > 1 && values.windows(2).all(|p| p[1] == p[0] + 1) && hi < u64::MAX => format!("{lo}..{}", hi + 1),
        _ => format!("[{}]", values.iter().map(u64::to_string).collect::<Vec<_>>().join(", ")),
    }
}

/// The open splits that make `cells`, as a `split on` hint: each word with the values its cells
/// split it on, in the order they first appear.
pub(crate) fn hint(cells: &[Vec<Cond>]) -> String {
    let mut words: Vec<(&str, Vec<u64>, bool)> = Vec::new();
    for c in cells.iter().flatten() {
        if let Cond::Outside(w, vs) = c {
            if !words.iter().any(|(x, _, _)| *x == w.as_str()) {
                words.push((w.as_str(), vs.clone(), true));
            }
        }
    }
    for c in cells.iter().flatten() {
        if let Cond::Is(w, v) = c {
            match words.iter_mut().find(|(x, _, _)| *x == w.as_str()) {
                Some((_, vs, open)) => {
                    if !*open && !vs.contains(v) {
                        vs.push(*v);
                        vs.sort_unstable();
                    }
                }
                None => words.push((w.as_str(), vec![*v], false)),
            }
        }
    }
    words
        .iter()
        .map(|(w, vs, open)| if *open { format!("{w} in {} | _", domain_text(vs)) } else { format!("{w} in {}", domain_text(vs)) })
        .collect::<Vec<_>>()
        .join(", ")
}

/// The values of an open split domain, `D | _`, without its `| _`.
fn open_domain(domain: &Tokens) -> Option<Tokens> {
    match domain.as_slice() {
        [rest @ .., bar, any] if t_is(bar, "|") && any.text == "_" => Some(rest.to_vec()),
        _ => None,
    }
}

/// The plan of the last spec that [`lower`] wrote.
pub(crate) static PLAN: std::sync::Mutex<Option<Plan>> = std::sync::Mutex::new(None);

/// Whether some action of `spec` asks for a proof by cases.
pub(crate) fn splits(spec: &Spec) -> bool {
    spec.actions.iter().any(|a| !a.split.is_empty())
}

/// The values of a split domain: `A..B`, `A..=B` or `[a, b, ..]` of integer literals.
fn split_values(domain: &Tokens) -> Option<Vec<u64>> {
    if let Some((lo, hi)) = literal_range(domain) {
        return (hi - lo <= SPLIT_MOST as u64).then(|| (lo..hi).collect());
    }
    let [open, inner @ .., close] = domain.as_slice() else { return None };
    if !t_is(open, "[") || !t_is(close, "]") {
        return None;
    }
    let mut out = Vec::new();
    for (k, t) in inner.iter().enumerate() {
        if k % 2 == 1 {
            if !t_is(t, ",") {
                return None;
            }
            continue;
        }
        out.push(literal_number(t)?);
    }
    (!out.is_empty()).then_some(out)
}

/// `tokens` as a person writes them: no space inside brackets or before them.
fn compact(tokens: &Tokens) -> String {
    let mut out = String::new();
    for (k, t) in tokens.iter().enumerate() {
        let tight = k == 0
            || matches!(t.text.as_str(), "(" | "[" | ")" | "]" | "," | ".")
            || matches!(tokens[k - 1].text.as_str(), "(" | "[" | ".")
            || (t.text == ".." || tokens[k - 1].text == "..");
        if !tight {
            out.push(' ');
        }
        out.push_str(&t.text);
    }
    out
}

/// Whether `tokens` name a place in the spec's state: a variable, then indexes and fields.
fn is_place(tokens: &Tokens, vars: &[&str]) -> bool {
    let Some(first) = tokens.first() else { return false };
    if first.kind != Kind::Ident || !vars.contains(&first.text.as_str()) {
        return false;
    }
    let mut depth = 0i32;
    let mut k = 1;
    while k < tokens.len() {
        let t = &tokens[k];
        match t.text.as_str() {
            "[" if t.kind == Kind::Punct => depth += 1,
            "]" if t.kind == Kind::Punct => depth -= 1,
            "." if depth == 0 && t.kind == Kind::Punct => {
                if tokens.get(k + 1).is_none_or(|f| f.kind != Kind::Ident) || tokens.get(k + 2).is_some_and(|p| t_is(p, "(")) {
                    return false;
                }
                k += 1;
            }
            _ if depth == 0 => return false,
            _ => {}
        }
        k += 1;
    }
    depth == 0
}

/// The most processes that one action becomes, one for each combination of its parameters.
const SPLIT_MOST: usize = 128;

/// Each process name of a split action, and how the spec writes that action.
static SHOWN: std::sync::Mutex<Vec<(String, String)>> = std::sync::Mutex::new(Vec::new());

/// Every combination of the values of an action's parameters, if each ranges over integer literals
/// and there are at most [`SPLIT_MOST`] of them. None for an action without parameters.
fn literal_combinations(a: &Action) -> Option<Vec<Vec<u64>>> {
    if a.params.is_empty() {
        return None;
    }
    let mut all: Vec<Vec<u64>> = vec![Vec::new()];
    for (_, domain) in &a.params {
        let (lo, hi) = literal_range(domain)?;
        if hi <= lo {
            return Some(Vec::new());
        }
        if all.len().saturating_mul((hi - lo) as usize) > SPLIT_MOST {
            return None;
        }
        all = all.into_iter().flat_map(|done| (lo..hi).map(move |v| [done.clone(), vec![v]].concat())).collect();
    }
    Some(all)
}

/// An integer literal, with or without a suffix.
fn literal_number(t: &Token) -> Option<u64> {
    let digits: String = t.text.chars().take_while(|c| c.is_ascii_digit() || *c == '_').filter(|c| *c != '_').collect();
    let rest = &t.text[t.text.chars().take_while(|c| c.is_ascii_digit() || *c == '_').count()..];
    let typed = rest.is_empty() || ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"].contains(&rest);
    (t.kind == Kind::Literal && typed).then(|| digits.parse().ok()).flatten()
}

/// `A..B` or `A..=B` of integer literals, as a half-open range.
fn literal_range(domain: &Tokens) -> Option<(u64, u64)> {
    let number = literal_number;
    match domain.as_slice() {
        [lo, dots, hi] if t_is(dots, "..") => Some((number(lo)?, number(hi)?)),
        [lo, dots, hi] if t_is(dots, "..=") => Some((number(lo)?, number(hi)?.checked_add(1)?)),
        _ => None,
    }
}

fn t_is(t: &Token, text: &str) -> bool {
    t.kind == Kind::Punct && t.text == text
}

/// For a domain `A..B` or `A..=B`, the condition that it holds a value.
fn nonempty(domain: &Tokens) -> Option<String> {
    let mut depth = 0i32;
    for (k, t) in domain.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" if t.kind == Kind::Punct => depth += 1,
            ")" | "]" | "}" if t.kind == Kind::Punct => depth -= 1,
            ".." | "..=" if depth == 0 && t.kind == Kind::Punct => {
                let (lo, hi) = (&domain[..k], &domain[k + 1..]);
                if lo.is_empty() || hi.is_empty() {
                    return None;
                }
                let op = if t.text == ".." { "<" } else { "<=" };
                return Some(format!("({}) {op} ({})", render(lo), render(hi)));
            }
            _ => {}
        }
    }
    None
}

/// What the prover says of the lowered program, in the words of the spec: the lock and the
/// positions of the processes, which every state of a spec has alike, are left out.
pub(crate) fn tidy(text: &str, spec: &str) -> String {
    let lock = format!("lock {STATE} = {spec}");
    let mut out = Vec::new();
    let mut step = 0;
    for line in text.lines() {
        let trimmed = line.trim();
        let alone = trimmed.split_once(".at(\"").is_some_and(|(who, at)| {
            !who.is_empty() && who.chars().all(|c| c.is_alphanumeric() || c == '_') && at.ends_with("\")") && !at[..at.len() - 2].contains('"')
        });
        let start = trimmed.ends_with("(`start`)");
        if alone || start {
            continue;
        }
        let mut line = line.replace(&format!("!locked({spec}) && "), "").replace(&format!(" && !locked({spec})"), "");
        while let Some(at) = line.find(&format!(".at(\"{lock}\") && ")) {
            let begin = line[..at].rfind(|c: char| !(c.is_alphanumeric() || c == '_')).map_or(0, |b| b + 1);
            let end = at + format!(".at(\"{lock}\") && ").len();
            line.replace_range(begin..end, "");
        }
        while let Some(at) = line.find(&format!(" (`{lock}")) {
            let Some(end) = line[at..].find("`)") else { break };
            line.replace_range(at..at + end + 2, "");
        }
        let lead = line.len() - line.trim_start().len();
        let numbered = line.trim_start().split_once(". ").filter(|(n, _)| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()));
        if let Some((_, rest)) = numbered {
            step += 1;
            line = format!("{}{step}. {rest}", &line[..lead]);
        } else {
            step = 0;
        }
        out.push(line);
    }
    let mut joined = out.join("\n");
    let shown = SHOWN.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    // Longer names first, so that `a_at_1` does not rename a part of `a_at_10`.
    let mut by_length: Vec<&(String, String)> = shown.iter().collect();
    by_length.sort_by_key(|(name, _)| std::cmp::Reverse(name.len()));
    for (name, says) in by_length {
        joined = joined.replace(&format!("`{name}`"), &format!("`{says}`")).replace(&format!("{name} at line"), &format!("{says} at line")).replace(&format!("of {name},"), &format!("of {says},"));
    }
    if text.ends_with('\n') {
        joined.push('\n');
    }
    joined
}

/// The name of the state inside the proof's steps and claims.
pub(crate) const STATE: &str = "spec_state";

/// `tokens` with each variable of the spec read from the locked state.
fn reading(tokens: &Tokens, vars: &[&str]) -> Tokens {
    let mut out = Vec::new();
    for (k, t) in tokens.iter().enumerate() {
        let after_path = k > 0 && (tokens[k - 1].is(".") || tokens[k - 1].is("::"));
        if t.kind == Kind::Ident && vars.contains(&t.text.as_str()) && !after_path {
            let mut said = lex(&format!("(*{STATE}).{}", t.text)).unwrap_or_default();
            for s in &mut said {
                s.line = t.line;
            }
            out.extend(said);
        } else {
            out.push(t.clone());
        }
    }
    out
}

const INTEGERS: [&str; 12] = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];

/// The type of an action's parameter, which rustc infers for the explorer: as written, or the type of
/// what bounds its domain, or that of a word or an argument that it meets. The bounds of `0..1 << N` and
/// of `0..if N > 2 { 3 } else { 4 }` are literals, whatever `N` is.
pub(crate) fn param_type(program: &Program, spec: &Spec, a: &Action, k: usize, domain: &Tokens) -> Option<String> {
    if let Some(Some(ty)) = a.types.get(k) {
        return Some(render(ty));
    }
    let plain = !domain.iter().any(|t| ["<<", ">>", "if", "match", "{"].iter().any(|w| t.is(w)));
    if let Some(at) = domain.iter().rposition(|t| t.is("as")).filter(|_| plain) {
        if let Some(t) = domain.get(at + 1) {
            return Some(t.text.clone());
        }
    }
    let of = |t: &Token| {
        let ty = program.params.iter().find(|p| p.name == t.text).map(|p| &p.ty).or_else(|| spec.vars.iter().find(|v| v.name == t.text).map(|v| &v.ty))?;
        Some(render(ty)).filter(|ty| t.kind == Kind::Ident && INTEGERS.contains(&ty.as_str()))
    };
    let suffix = |t: &Token| INTEGERS.iter().find(|s| t.kind == Kind::Literal && t.text.ends_with(*s)).map(|s| (*s).to_owned());
    if let Some(ty) = domain.iter().filter(|_| plain).find_map(|t| suffix(t).or_else(|| of(t))) {
        return Some(ty);
    }
    let name = a.params[k].0.as_str();
    let own = |t: &Token| a.params.iter().any(|(p, _)| *p == t.text);
    a.guard.iter().chain([&a.body]).filter(|_| !rebound(a, name)).find_map(|code| {
        let is = |i: Option<usize>, any: &[&str]| i.and_then(|i| code.get(i)).is_some_and(|t| any.iter().any(|w| t.is(w)));
        let whole = |i: usize| !is(i.checked_sub(1), &[".", "::"]) && !is(Some(i + 1), &["as", ".", "[", "(", "::"]);
        (0..code.len()).filter(|&i| code[i].kind == Kind::Ident && code[i].text == name && whole(i)).find_map(|i| {
            let beside = [i.checked_sub(2).filter(|_| is(i.checked_sub(1), &MEETS)), is(Some(i + 1), &MEETS).then_some(i + 2)];
            let met = beside.into_iter().flatten().filter(|&j| j < code.len() && whole(j) && !own(&code[j])).find_map(|j| suffix(&code[j]).or_else(|| of(&code[j])));
            met.or_else(|| argument(program, code, i))
        })
    })
}

/// The operators whose two sides have one type.
const MEETS: [&str; 23] = ["+", "-", "*", "/", "%", "&", "|", "^", "==", "!=", "<", "<=", ">", ">=", "=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^="];

/// The type of the parameter that `code[i]` alone is the argument for, in a call of one of the file's functions.
fn argument(program: &Program, code: &Tokens, i: usize) -> Option<String> {
    if !code.get(i + 1)?.is(",") && !code[i + 1].is(")") {
        return None;
    }
    let (mut depth, mut place) = (0, 0);
    let open = (0..i).rev().find(|&j| {
        let t = &code[j];
        depth += i32::from([")", "]", "}"].iter().any(|w| t.is(w))) - i32::from(["(", "[", "{"].iter().any(|w| t.is(w)));
        place += usize::from(depth == 0 && t.is(","));
        depth < 0
    })?;
    let before = if place == 0 { open + 1 == i } else { code[i - 1].is(",") };
    let called = code.get(open.checked_sub(1)?).filter(|t| code[open].is("(") && before && t.kind == Kind::Ident)?;
    let free = open < 2 || !code[open - 2].is(".") && !code[open - 2].is("::");
    let item = program.rust_items.iter().find(|item| free && item.keyword == "fn" && item.name.as_deref() == Some(called.text.as_str()))?;
    let from = item.body.iter().position(|t| t.is("("))? + 1;
    let mut depth = 0;
    let to = from + item.body[from..].iter().position(|t| {
        depth += i32::from(t.is("(")) - i32::from(t.is(")"));
        depth < 0
    })?;
    let param = crate::sugar::split_top(&item.body[from..to], ",").into_iter().nth(place)?;
    let ty = render(&param[param.iter().position(|t| t.is(":"))? + 1..]);
    INTEGERS.contains(&ty.as_str()).then_some(ty)
}

/// Whether the code of `a` may give `name` to something else as well.
fn rebound(a: &Action, name: &str) -> bool {
    let in_pattern = |t: &Token| t.kind == Kind::Ident || ["(", ")", ",", "&", "_"].iter().any(|w| t.is(w));
    a.guard.iter().chain([&a.body]).any(|code| {
        (0..code.len()).filter(|&i| code[i].kind == Kind::Ident && code[i].text == name).any(|i| {
            let from = code[..i].iter().rposition(|t| ["let", "for", "=", "in", ";", "{", "}"].iter().any(|w| t.is(w)));
            let bound = from.is_some_and(|j| code[j].is("let") || code[j].is("for"));
            let arm = code[i..].iter().find(|t| ["=>", ";", "{", "}"].iter().any(|w| t.is(w))).is_some_and(|t| t.is("=>"));
            let left = code[..i].iter().rev().find(|t| !in_pattern(t)).is_some_and(|t| t.is("|"));
            let right = code[i..].iter().find(|t| !in_pattern(t)).is_some_and(|t| t.is("|") || t.is(":"));
            bound || arm || left && right
        })
    })
}

/// Whether a value of type `ty` is `Copy`: numbers, `bool`, `char`, arrays and tuples of them, and
/// the file's own types that derive `Copy`.
pub(crate) fn copyable(program: &Program, ty: &Tokens) -> bool {
    const PLAIN: [&str; 15] = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "bool", "char", "Option"];
    ty.iter().all(|t| {
        t.kind != Kind::Ident
            || PLAIN.contains(&t.text.as_str())
            || program.params.iter().any(|p| p.name == t.text)
            || program.rust_items.iter().any(|i| {
                i.name.as_deref() == Some(t.text.as_str()) && (i.keyword == "const" || i.attrs.iter().any(|a| a.is("Copy")))
            })
    })
}
