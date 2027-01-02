use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::ast::*;
use crate::diag::{Error, Result};
use crate::fields::{cell_type, cell_value, flatten};
use crate::lexer::{pretty, render, Kind, Token};
use crate::native::escape;
use crate::inline::{mark_tail, Functions, TAIL};
use crate::ops::{is_just_last_temp, starts_op, Hoister, Host};
use crate::rename::{leaves, rename, unshadow, unused_name};
use crate::sugar::{clause_expr, monitor_gotos, quantify, split_top, toks};

pub(crate) mod effects;
pub use effects::host_only;
pub mod effects_abi {
    pub use super::effects::{abi, parts, words, Abi};
}
mod faults;
mod network;
mod storage;
mod restarts;
pub(crate) mod cells;
mod host;
mod holders;
mod wakeups;

const RUST_ITEMS: &[&str] = &["use", "const", "static", "type", "struct", "enum", "fn", "impl", "trait", "mod", "extern"];

pub const ATOMIC_PRIMS: &[&str] = &["u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize", "bool"];

const CLAUSE_WORDS: &[&str] = &["requires", "ensures", "total_if"];

#[derive(Default)]
struct Parser {
    tokens: Vec<Token>,
    at: usize,
    fresh: usize,
    machine_states: Option<Vec<String>>,
    functions: Rc<Functions>,
    /// Every name in the file, which an inlined function's locals must not take.
    names: BTreeSet<String>,
    /// The locals of this process that hold the index of a lock it takes.
    lock_indexes: BTreeSet<String>,
    inline: Option<Inline>,
    not_inlined: Vec<Error>,
    deprecations: Vec<Deprecation>,
    /// The procs that were declared `idle`.
    idle: BTreeSet<String>,
    /// What each `ensures NAME on return { P } unless { U }` of a proc adds to the program: the aux
    /// word that its returns set, and the invariant that names it.
    returns: Vec<(AuxGlobal, Invariant)>,
}

/// The prefix of the aux word that records a broken `ensures NAME on return`. `audit` turns the
/// comparisons of the statement that sets it, as it does those of an `assert!`.
pub(crate) const RETURN_BROKE: &str = "__dg_ret_";

/// The function whose body is being parsed into the process that calls it.
struct Inline {
    /// The local that holds the value of a `return` until the function's end.
    ret: String,
    returns: Option<Tokens>,
    early: usize,
}

/// A Rattle clause on a proc, a handler or a loop: `requires { P }`, `ensures [NAME] { P }`,
/// `total_if { P }`, `invariant { P }` or `measure { N }`.
struct Clause {
    word: String,
    name: Option<String>,
    body: Tokens,
    line: u32,
}

/// The tokens that [`parse`] reads its items from: `fresh`, `codes`, `names`, `record`, `shape` and
/// `coverage` made into plain items. `danger digest --claim` slices these.
pub fn expanded(tokens: Vec<Token>) -> Result<Vec<Token>> {
    Ok(expand(tokens)?.0)
}

type Expanded = (Vec<Token>, Vec<crate::codes::Codes>, Vec<crate::names::Names>, Vec<crate::records::Record>, Vec<(String, Tokens)>, Vec<crate::coverage::Matrix>);

fn expand(tokens: Vec<Token>) -> Result<Expanded> {
    let tokens = crate::predicates::expand(tokens)?;
    let (tokens, _) = crate::fresh::expand(tokens)?;
    let (tokens, codes) = crate::codes::expand(tokens)?;
    let (tokens, names) = crate::names::expand(tokens)?;
    let (tokens, records) = crate::records::expand(tokens, &codes)?;
    let tokens = crate::codes::check_matches(tokens, &codes, &records)?;
    let (tokens, shapes) = crate::lint::expand(tokens)?;
    let (tokens, coverages) = crate::coverage::expand(tokens)?;
    Ok((tokens, codes, names, records, shapes, coverages))
}

pub fn parse(tokens: Vec<Token>) -> Result<Program> {
    let (tokens, codes, names, records, shapes, coverages) = expand(tokens)?;
    let shared = crate::statics::as_shared(&tokens).and_then(|tokens| written(tokens).ok());
    let mut program = match shared.filter(crate::statics::stands) {
        Some(program) => program,
        None => written(tokens)?,
    };
    program.records = records;
    program.codes = codes;
    program.names = names;
    program.shapes = shapes;
    program.coverages = coverages;
    see_from_modules(&mut program);
    let conserved = crate::discipline::conservation(&program);
    program.lemmas.extend(conserved);
    Ok(program)
}

/// A `mod NAME { .. }` of the file sees the file's params, variants and shapes, as its functions do
/// at the top: each that its body names, and neither declares nor imports itself, is imported with
/// `use super::{..};` at its start.
fn see_from_modules(program: &mut Program) {
    let wide: BTreeSet<String> = program.params.iter().map(|p| p.name.clone()).chain(program.variants.iter().map(|v| v.name.clone())).chain(program.shapes.iter().map(|(n, _)| n.clone())).collect();
    if wide.is_empty() {
        return;
    }
    for item in program.rust_items.iter_mut().filter(|i| i.keyword == "mod") {
        let Some(open) = item.body.iter().position(|t| t.is("{")) else { continue };
        let body = &item.body[open..];
        let mut own: BTreeSet<&str> = BTreeSet::new();
        let mut in_use = false;
        for (k, t) in body.iter().enumerate() {
            if t.is("use") {
                in_use = true;
            } else if t.is(";") {
                in_use = false;
            }
            let declares = matches!(t.text.as_str(), "fn" | "const" | "static" | "struct" | "enum" | "type" | "mod" | "trait" | "union");
            if declares || in_use {
                if let Some(n) = body.get(k + 1).filter(|n| n.is_ident()) {
                    own.insert(n.text.as_str());
                }
            }
            if in_use && t.is_ident() {
                own.insert(t.text.as_str());
            }
        }
        if body.windows(3).any(|w| w[0].is("super") && w[1].is("::") && w[2].is("*")) {
            continue;
        }
        let named: Vec<String> =
            body.iter().filter(|t| t.is_ident() && wide.contains(&t.text) && !own.contains(t.text.as_str())).map(|t| t.text.clone()).collect::<BTreeSet<_>>().into_iter().collect();
        if named.is_empty() {
            continue;
        }
        let line = item.body[open].line;
        let import = crate::sugar::toks(&format!("#[allow(unused_imports)] use super::{{{}}};", named.join(", ")), line);
        item.body.splice(open + 1..open + 1, import);
    }
}

pub(crate) fn parse_linked(tokens: Vec<Token>) -> Result<Program> {
    written_with(tokens, true)
}

fn written(tokens: Vec<Token>) -> Result<Program> {
    written_with(tokens, false)
}

fn written_with(tokens: Vec<Token>, allow_contract_mangled: bool) -> Result<Program> {
    reject_reserved_and_v2(&tokens, allow_contract_mangled)?;
    let (tokens, requirements) = crate::requirements::expand(tokens)?;
    // Before the effects are lowered: each call of an effect that a cell's transition counts takes it first.
    let tokens = cells::count_effects(tokens)?;
    // After the test for reserved names, which the items that effects need take.
    let (tokens, effects) = effects::expand(tokens)?;
    let (tokens, restarts) = restarts::expand(tokens)?;
    let (tokens, emitted) = cells::expand(tokens)?;
    let tokens = host::expand(tokens)?;
    let tokens = holders::expand(tokens, &effects)?;
    let tokens = flatten(tokens)?;
    let functions = Rc::new(Functions::of(&tokens));
    let names = tokens.iter().filter(|t| t.is_ident()).map(|t| t.text.clone()).collect();
    let mut p = Parser { tokens, functions, names, ..Parser::default() };
    let mut program = Program { unwinds: p.panic_setting()?, effects, restarts, emitted, requirements, ..Program::default() };
    while !p.done() {
        let attrs = p.attributes()?;
        let line = p.line();
        let mut word = p.peek_text();
        let mut next_is_ident = p.tokens.get(p.at + 1).is_some_and(Token::is_ident);
        if word == "pub" {
            let mut after = p.at + 1;
            if p.tokens.get(after).is_some_and(|t| t.is("(")) {
                let mut d = 0i32;
                while let Some(tok) = p.tokens.get(after) {
                    d += i32::from(tok.is("(")) - i32::from(tok.is(")"));
                    after += 1;
                    if d == 0 {
                        break;
                    }
                }
            }
            if p.tokens.get(after).is_some_and(|t| matches!(t.text.as_str(), "param" | "variant" | "spec"))
                && p.tokens.get(after + 1).is_some_and(Token::is_ident)
            {
                p.at = after;
                word = p.peek_text();
                next_is_ident = true;
            }
        }
        match word.as_str() {
            "shared" if next_is_ident => {
                p.bump();
                let (shared, rules) = p.shared(&attrs, line)?;
                program.discipline.declare(&shared, rules)?;
                program.shared.push(shared);
            }
            "aux" if next_is_ident => {
                p.expect_attrs_empty(&attrs, "aux")?;
                p.bump();
                let (name, ty, init) = p.declaration()?;
                program.auxes.push(AuxGlobal { name, ty, init, line });
            }
            "ghost" if next_is_ident => {
                return Err(Error::at(line, "v2's `ghost NAME: T = ..;` is model state, which v3 writes `aux NAME: T = ..;`"));
            }
            "param" if next_is_ident => {
                p.expect_attrs_empty(&attrs, "param")?;
                p.bump();
                let (name, ty, value) = p.declaration()?;
                program.params.push(Param { name, ty, value, line });
            }
            "variant" if next_is_ident => {
                p.expect_attrs_empty(&attrs, "variant")?;
                p.bump();
                let name = p.ident()?;
                p.expect(";")?;
                program.variants.push(Variant { name, line });
            }
            "proc" | "machine" if next_is_ident => {
                let pa = proc_attributes(&attrs, &word, line)?;
                if pa.may_panic && !program.unwinds {
                    return Err(Error::at(line, format!("`#[may_panic]` needs `#![panic(unwind)]`: without it a panic aborts, so no `{word}` ends in `panicked`")));
                }
                p.bump();
                let mut proc = if word == "proc" { p.proc_item(line)? } else { p.machine(line)? };
                proc.only = pa.only;
                proc.total = pa.total;
                proc.may_panic = pa.may_panic;
                if pa.environment && !proc.unfair {
                    return Err(Error::at(line, format!("an `#[environment]` `{word}` is `unfair`: the world outside is never made to move")));
                }
                proc.environment = pa.environment;
                proc.gpu_domain = pa.gpu_domain;
                program.procs.push(proc);
            }
            "cover" if next_is_ident => {
                p.expect_attrs_empty(&attrs, "cover")?;
                p.bump();
                program.covers.extend(p.cover()?);
            }
            "lemma" if next_is_ident => {
                p.expect_attrs_empty(&attrs, "lemma")?;
                p.bump();
                let lemma = p.named_predicate()?;
                program.lemmas.push(lemma);
            }
            "invariant" | "transition" if next_is_ident || p.peek_at_is(1, "[") => {
                let inductive = render(&attrs) == "# [ inductive ]";
                if !attrs.is_empty() && !(inductive && word == "invariant") {
                    return Err(Error::at(line, format!("a `{word}` takes no attribute but `#[inductive]` on an invariant")));
                }
                p.bump();
                let invariant = p.claim()?;
                if word == "invariant" {
                    program.invariants.push(invariant);
                } else {
                    let mut transition = invariant;
                    transition.expr = rewrite_transition_old(transition.expr);
                    program.transitions.push(transition);
                }
            }
            "local" | "assumed" if p.peek_at_is(1, "invariant") => {
                let scope = if word == "local" { InvariantScope::Local } else { InvariantScope::Assumed };
                p.expect_attrs_empty(&attrs, &word)?;
                p.bump();
                p.bump();
                let invariant = p.claim()?;
                program.invariant_scopes.push((invariant.name.clone(), scope));
                program.invariants.push(invariant);
            }
            "requires" | "guarantees" if next_is_ident => {
                let kind = if word == "requires" { ContractKind::Requires } else { ContractKind::Guarantees };
                p.expect_attrs_empty(&attrs, &word)?;
                p.bump();
                let name = p.ident()?;
                p.expect(":")?;
                let expr = p.until(&[";"])?;
                p.expect(";")?;
                program.contracts.push(Contract { kind, name, expr, line });
            }
            "binds" if p.tokens.get(p.at + 1).is_some_and(|t| t.kind == Kind::Literal) => {
                p.expect_attrs_empty(&attrs, "binds")?;
                p.bump();
                let raw = p.tokens[p.at].text.clone();
                p.bump();
                p.expect(";")?;
                let target = raw.trim_matches('"').to_owned();
                program.bindings.push(RustBinding { target, line });
            }
            "recovery" if p.peek_at_is(1, "{") => {
                p.expect_attrs_empty(&attrs, "recovery")?;
                p.bump();
                let body = p.braced()?;
                program.recoveries.push(RecoveryBlock { body, line });
            }
            "property" if next_is_ident => {
                p.expect_attrs_empty(&attrs, "property")?;
                p.bump();
                if let Some(over) = p.overtake()? {
                    overtaken(&mut program, over);
                } else {
                    let property = p.property()?;
                    if property.name.starts_with(crate::component::RELIED) {
                        program.relied.push(property);
                    } else {
                        program.properties.push(property);
                    }
                }
            }
            "fair" if p.peek_at_is(1, "weak") || p.peek_at_is(1, "strong") => {
                p.expect_attrs_empty(&attrs, "fair")?;
                p.bump();
                program.fairness.push(p.fair_item(line)?);
            }
            "spec" if next_is_ident => {
                p.expect_attrs_empty(&attrs, "spec")?;
                p.bump();
                program.specs.push(p.spec(line)?);
            }
            "project" if next_is_ident && p.peek_at_is(2, "(") => {
                p.expect_attrs_empty(&attrs, "project")?;
                p.bump();
                program.abstractions.push(p.abstraction(line)?);
            }
            "abstract" if next_is_ident => {
                p.expect_attrs_empty(&attrs, "abstract")?;
                p.deprecations.push(Deprecation {
                    line,
                    old: "abstract".into(),
                    replacement: "project".into(),
                    message: "`abstract SPEC(..)` is deprecated (`abstract` is a Rust reserved keyword); write `project SPEC(param: Type) { .. }`".into(),
                });
                p.bump();
                program.abstractions.push(p.abstraction(line)?);
            }
            "refines" if next_is_ident => {
                p.bump();
                let mut mapping = p.refines(line)?;
                for group in attribute_groups(&attrs) {
                    let [_, _, attr, open, pairs @ .., close, _] = group.as_slice() else {
                        return Err(Error::at(line, "expected `#[linearizable(process => action)]` on a refinement"));
                    };
                    if !attr.is("linearizable") || !open.is("(") || !close.is(")") || pairs.is_empty() {
                        return Err(Error::at(line, "expected `#[linearizable(process => action)]` on a refinement"));
                    }
                    for pair in split_top(pairs, ",") {
                        let invalid = || {
                            Error::at(
                                line,
                                "expected `process => action`, `process @ label => action(args)`, or `each process @ label => action(args) [-> resp [from var]]`",
                            )
                        };
                        let (repeated, rest) = match pair.as_slice() {
                            [kw, rest @ ..] if kw.is("each") => (true, rest),
                            rest => (false, rest),
                        };
                        let [proc, rest @ ..] = rest else { return Err(invalid()) };
                        let (label, rest) = match rest {
                            [at, label, rest @ ..] if at.is("@") && label.is_ident() => (Some(label.text.clone()), rest),
                            _ => (None, rest),
                        };
                        let [arrow, action, rest @ ..] = rest else { return Err(invalid()) };
                        if !proc.is_ident() || !arrow.is("=>") || !action.is_ident() {
                            return Err(invalid());
                        }
                        let (arguments, rest) = match rest {
                            [l, inner @ ..] if l.is("(") => {
                                let Some(r_pos) = inner.iter().position(|t| t.is(")")) else {
                                    return Err(invalid());
                                };
                                let arg_tokens = &inner[..r_pos];
                                let mut arguments = Vec::new();
                                if !arg_tokens.is_empty() {
                                    for arg in split_top(arg_tokens, ",") {
                                        let [id] = arg.as_slice() else { return Err(invalid()) };
                                        if !id.is_ident() {
                                            return Err(invalid());
                                        }
                                        arguments.push(id.text.clone());
                                    }
                                }
                                (arguments, &inner[r_pos + 1..])
                            }
                            _ => (Vec::new(), rest),
                        };
                        let response = match rest {
                            [] => None,
                            [arrow, local] if arrow.is("->") && local.is_ident() => {
                                Some(LinearResponse { local: local.text.clone(), spec_var: None })
                            }
                            [arrow, local, kw, spec_var] if arrow.is("->") && local.is_ident() && kw.is("from") && spec_var.is_ident() => {
                                Some(LinearResponse { local: local.text.clone(), spec_var: Some(spec_var.text.clone()) })
                            }
                            _ => return Err(invalid()),
                        };
                        mapping.linearizable.push(LinearizationPoint {
                            proc: proc.text.clone(),
                            label,
                            action: action.text.clone(),
                            arguments,
                            response,
                            repeated,
                        });
                    }
                }
                if mapping.from.is_some() {
                    if !mapping.linearizable.is_empty() {
                        return Err(Error::at(line, "a spec that refines a spec has no processes to linearize: each of its actions is a step"));
                    }
                    program.spec_refinements.push(mapping);
                } else {
                    program.refinements.push(mapping);
                }
            }
            "monitor" if next_is_ident => {
                p.expect_attrs_empty(&attrs, "monitor")?;
                p.bump();
                program.monitors.push(p.monitor(line)?);
            }
            "model" if next_is_ident || p.peek_at_is(1, "{") => {
                p.expect_attrs_empty(&attrs, "model")?;
                p.bump();
                program.models.push(p.model_config(line)?);
            }
            "accept" if next_is_ident && p.peek_at_is(2, ":") => {
                p.expect_attrs_empty(&attrs, "accept")?;
                p.bump();
                program.acceptances.push(p.acceptance(line)?);
            }
            "expect" if p.peek_at_is(1, "[") => {
                p.bump();
                program.expectations.push(p.expectation(&attrs, line)?);
            }
            _ => program.rust_items.push(p.rust_item(attrs)?),
        }
    }
    program.not_inlined = std::mem::take(&mut p.not_inlined);
    program.idle = std::mem::take(&mut p.idle);
    for (aux, claim) in std::mem::take(&mut p.returns) {
        program.auxes.push(aux);
        program.invariants.push(claim);
    }
    // An idle proc's step is whole, as the environment's is: a tick takes and releases its lock in
    // one step, so that each step of it is one tick.
    program.procs.iter_mut().filter(|proc| program.idle.contains(&proc.name)).for_each(|proc| proc.environment = true);
    program.not_inlined.extend(misplaced_calls(&program, &p.functions));
    let monitors: Vec<String> = program.monitors.iter().map(|m| m.name.clone()).collect();
    for m in &program.monitors {
        program.auxes.push(AuxGlobal {
            name: m.name.clone(),
            ty: toks(&format!("__{}Monitor", m.name), m.line),
            init: toks("Default::default()", m.line),
            line: m.line,
        });
    }
    for proc in &mut program.procs {
        walk_mut(&mut proc.body, &mut |s| announce_to(s, &monitors))?;
    }
    program.procs.iter_mut().for_each(unshadow);
    program.discipline.unheard = wakeups::judge(&mut program)?;
    crate::unpack::tuples(&mut program);
    for proc in &program.procs {
        if !proc.hot_states.is_empty() {
            program.properties.push(hot_property(proc));
        }
    }
    spec_of_expectations(&mut program);
    check_expected_verdicts(&program)?;
    crate::claims::distinct(&program)?;
    crate::sugar::members(&mut program);
    program.deprecations = std::mem::take(&mut p.deprecations);
    Ok(program)
}

/// The names of a spec's claims that a verdict can name.
fn spec_claims(spec: &Spec) -> impl Iterator<Item = &String> {
    spec.invariants.iter().chain(&spec.lemmas).map(|i| &i.name).chain(spec.properties.iter().map(|p| &p.name))
}

/// Gives an `expect` whose verdict names only claims of one spec that spec, so that it is checked
/// as `--spec` checks it.
fn spec_of_expectations(program: &mut Program) {
    let own = |name: &String, program: &Program| {
        program.invariants.iter().chain(&program.transitions).chain(&program.lemmas).any(|p| p.name == *name)
            || program.properties.iter().any(|p| p.name == *name)
            || program.monitors.iter().any(|m| m.name == *name)
            || program.refinements.iter().any(|r| r.spec == *name)
    };
    let mut found: Vec<Option<String>> = Vec::new();
    for e in &program.expectations {
        let names = e.verdict.named();
        let owner = if e.spec.is_some() || names.is_empty() || names.iter().any(|n| own(n, program)) {
            e.spec.clone()
        } else {
            let specs: Vec<&Spec> = program.specs.iter().filter(|s| names.iter().all(|n| spec_claims(s).any(|c| c == *n))).collect();
            (specs.len() == 1).then(|| specs[0].name.clone())
        };
        found.push(owner);
    }
    for (e, spec) in program.expectations.iter_mut().zip(found) {
        e.spec = spec;
    }
}

// Validate before choosing an explorer, including in a read-only test plan.
fn check_expected_verdicts(program: &Program) -> Result<()> {
    let mut cases = std::collections::BTreeMap::new();
    for e in &program.expectations {
        let variants = e.variants.iter().collect::<std::collections::BTreeSet<_>>();
        if e.local_verdict.is_some() && variants.len() != e.variants.len() {
            return Err(Error::at(e.line, "duplicate variant on an `expect` with `#[expect_local(...)]`"));
        }
        if let Some(previous) = cases.insert((&e.model, &e.spec, e.verdict.proves(), variants), e) {
            if previous.local_verdict.is_some() || e.local_verdict.is_some() {
                return Err(Error::at(e.line, format!(
                    "duplicate `expect` for the same variants and model as line {}. Use one declaration with `#[expect_local(...)]`",
                    previous.line
                )));
            }
        }
        if let Some(spec) = &e.spec {
            let Some(found) = program.specs.iter().find(|s| s.name == *spec) else {
                return Err(Error::at(e.line, format!("`expect` names `{spec}.`, and there is no `spec {spec}`")));
            };
            for name in e.verdict.named() {
                if !spec_claims(found).any(|c| c == name) && !program.spec_refinements.iter().any(|r| r.spec == *name && r.from.as_deref() == Some(spec.as_str())) {
                    return Err(Error::at(e.line, format!("`spec {spec}` has no claim `{name}`")));
                }
            }
            continue;
        }
        for (name, local) in e.verdict.violated().map(|n| (n, false)).chain(e.local_verdict.iter().flat_map(Verdict::violated).map(|n| (n, true))) {
            let known = program.invariants.iter().chain(&program.transitions).any(|p| p.name == *name)
                || program.properties.iter().any(|p| p.name == *name)
                || program.monitors.iter().any(|m| m.name == *name)
                || program.refinements.iter().any(|r| r.spec == *name)
                || program.specs.iter().any(|s| spec_claims(s).any(|c| c == name));
            if !known {
                let place = if local { "#[expect_local(violates(..))]" } else { "expect" };
                return Err(Error::at(e.line, format!("unknown rule `{name}` in `{place}`: `violates` takes the name of a claim in this file")));
            }
        }
    }
    Ok(())
}

/// Names that begin with `__` belong to the compiler, and v2 spellings that v3 replaced get the
/// v3 form in their error.
/// The words that Rust (edition 2021) reserves for later and accepts nowhere: a shared variable
/// `box` would reach rustc as a field `box` and fail there, far from the line that says it.
const RUST_RESERVED: [&str; 13] = ["abstract", "become", "box", "do", "final", "macro", "override", "priv", "try", "typeof", "unsized", "virtual", "yield"];

fn reject_reserved_and_v2(tokens: &[Token], allow_contract_mangled: bool) -> Result<()> {
    let mut depth = 0i32;
    for (i, t) in tokens.iter().enumerate() {
        if t.is("{") {
            depth += 1;
        } else if t.is("}") {
            depth -= 1;
        }
        if t.is_ident()
            && t.text.starts_with("__")
            && !(allow_contract_mangled && t.text.starts_with("__dg_contract_"))
            && !t.text.starts_with(crate::component::GENERATED)
        {
            return Err(Error::at(t.line, format!("`{}`: names starting with `__` are reserved for the compiler", t.text)));
        }
        let is_abstract_decl = t.is("abstract")
            && depth == 0
            && (i == 0 || matches!(tokens[i - 1].text.as_str(), ";" | "}" | "]"))
            && tokens.get(i + 1).is_some_and(|n| n.is_ident())
            && tokens.get(i + 2).is_some_and(|n| n.is("("));
        if !is_abstract_decl && t.is_ident() && RUST_RESERVED.contains(&t.text.as_str()) {
            return Err(Error::at(
                t.line,
                format!("`{0}` is a reserved word of Rust, which the checker and the build compile this file to, so it cannot name a variable or an item. Rename it", t.text),
            ));
        }
        let at = |k: usize, text: &str| tokens.get(i + k).is_some_and(|n| n.is(text));
        let is_cfg_attr = i >= 2 && tokens[i - 2].is("#") && tokens[i - 1].is("[");
        if t.is("cfg")
            && ((at(1, "!") && at(2, "(") && at(3, "feature"))
                || (!is_cfg_attr && at(1, "(") && at(2, "feature")))
        {
            return Err(Error::at(t.line, "v2's `cfg!(feature = ..)` is a variant in v3: declare `variant NAME;` and read `NAME` as a bool"));
        }
    }
    Ok(())
}

fn attribute_groups(attrs: &[Token]) -> Vec<Tokens> {
    let mut groups: Vec<Tokens> = Vec::new();
    for (i, t) in attrs.iter().enumerate() {
        if t.is("#") && attrs.get(i + 1).is_some_and(|n| n.is("[")) {
            groups.push(Vec::new());
        }
        if let Some(group) = groups.last_mut() {
            group.push(t.clone());
        }
    }
    groups
}

/// Parses a single `#[requires(EXPR)]`, `#[ensures(EXPR)]`, `#[ensures(|ret| EXPR)]`,
/// `#[decreases(EXPR)]`, `#[opaque(...)]` (or deprecated `#[fresh(...)]`), or
/// `#[antt_proof("path/to/File.antt::theorem_name")]` attribute group.
/// Returns `Ok(true)` if the group was consumed as a function contract attribute (and should
/// therefore be stripped from emitted Rust).
fn parse_fn_contract_attr(group: &[Token], contract: &mut FnContract, deprecations: &mut Vec<Deprecation>) -> Result<bool> {
    // Expect `# [ name ( ... ) ]`.
    if group.len() < 4 || !group[0].is("#") || !group[1].is("[") || !group.last().is_some_and(|t| t.is("]")) {
        return Ok(false);
    }
    let name = group[2].text.as_str();
    if !matches!(name, "requires" | "ensures" | "decreases" | "fresh" | "opaque" | "antt_proof") {
        return Ok(false);
    }
    let line = group[2].line;
    if group.len() < 6 || !group[3].is("(") || !group[group.len() - 2].is(")") {
        return Err(Error::at(line, format!("`#[{name}(...)]` expects a parenthesized expression")));
    }
    let inner = &group[4..group.len() - 2];
    if inner.is_empty() {
        return Err(Error::at(line, format!("`#[{name}(...)]` cannot be empty")));
    }
    match name {
        "requires" => {
            contract.requires.push(ContractClause { expr: inner.to_vec(), line });
        }
        "decreases" => {
            contract.decreases.push(ContractClause { expr: inner.to_vec(), line });
        }
        "opaque" | "fresh" => {
            if name == "fresh" {
                deprecations.push(Deprecation {
                    line,
                    old: "#[fresh(...)]".into(),
                    replacement: "#[opaque(...)]".into(),
                    message: "`#[fresh(..)]` on a function is deprecated (it collides with `fresh` handle pools); write `#[opaque(..)]`".into(),
                });
            }
            for part in crate::sugar::split_top(inner, ",") {
                let [ident] = part.as_slice() else {
                    return Err(Error::at(line, format!("`#[{name}(...)]` expects comma-separated parameter names")));
                };
                if !ident.is_ident() {
                    return Err(Error::at(line, format!("`#[{name}(...)]` expects a parameter name, found `{}`", ident.text)));
                }
                contract.fresh.push((ident.text.clone(), line));
            }
        }
        "ensures" => {
            if inner.len() >= 4 && inner[0].is("|") && inner[1].is_ident() && inner[2].is("|") {
                let ret = inner[1].text.clone();
                let expr = inner[3..].to_vec();
                if expr.is_empty() {
                    return Err(Error::at(line, "`#[ensures(|ret| ...)]` requires an expression after the binder"));
                }
                contract.ensures.push(EnsuresClause { ret, expr, line });
            } else {
                contract.ensures.push(EnsuresClause { ret: "result".to_owned(), expr: inner.to_vec(), line });
            }
        }
        "antt_proof" => {
            if inner.len() != 1 || inner[0].kind != Kind::Literal {
                return Err(Error::at(
                    line,
                    "`#[antt_proof(\"path/to/File.antt::theorem_name\")]` expects a single string literal",
                ));
            }
            let Some(spec) = crate::cargo::unquote(&inner[0].text) else {
                return Err(Error::at(
                    line,
                    "`#[antt_proof(\"path/to/File.antt::theorem_name\")]` expects a quoted string literal",
                ));
            };
            let Some((raw_path, raw_thm)) = spec.rsplit_once("::") else {
                return Err(Error::at(
                    line,
                    "`#[antt_proof(\"...\")]` must have the form `\"path/to/File.antt::theorem_name\"`",
                ));
            };
            let path = raw_path.trim().to_owned();
            let theorem = raw_thm.trim().to_owned();
            if path.is_empty() || theorem.is_empty() {
                return Err(Error::at(
                    line,
                    "`#[antt_proof(\"...\")]` requires both a non-empty `.antt` path and a theorem name",
                ));
            }
            contract.antt_proof = Some(AnttProofRef { path, theorem, line });
        }
        _ => unreachable!(),
    }
    Ok(true)
}

/// `for x in v.iter()`, `for x in &v` and `for x in v` over a sequence `v`, whose body has an
/// interleaving point, as `for __dg_kLINE_AT in 0usize..v.len()` with each `x` read as `(&v[k])`, or
/// `(v[k].clone())` for the last: the model keeps the index between steps, where it could not keep a
/// reference. The body cannot change `v` while it is borrowed, so each element is the one the
/// iterator would give. Left as it is when the body has no interleaving point, the iterator is not
/// over a name, or the body binds `x` again.
fn by_index(name: String, iter: Tokens, mut body: Vec<Stmt>, written: &[Token], line: u32, at: usize) -> Result<(String, Tokens, Vec<Stmt>)> {
    let var = name.as_str();
    let ranged = crate::sugar::split_top(&iter, "..").len() == 2 || crate::sugar::split_top(&iter, "..=").len() == 2;
    if ranged || !body.iter().any(Stmt::needs_lowering) || !var.chars().all(|c| c.is_alphanumeric() || c == '_') {
        return Ok((name, iter, body));
    }
    let (seq, borrowed) = match iter.as_slice() {
        [v, dot, m, open, close] if v.is_ident() && dot.is(".") && m.is("iter") && open.is("(") && close.is(")") => (v.text.clone(), true),
        [amp, v] if amp.is("&") && v.is_ident() => (v.text.clone(), true),
        [v] if v.is_ident() => (v.text.clone(), false),
        _ => return Ok((name, iter, body)),
    };
    let binds = written.windows(2).any(|w| matches!(w[0].text.as_str(), "let" | "mut" | "for" | "|" | "lock" | "ref" | "@") && w[1].is(var))
        || written.windows(2).any(|w| w[0].is(var) && (w[1].is("@") || w[1].is("|")));
    if binds {
        return Err(Error::at(line, format!("`for {var} in {}` holds an interleaving point, and its body binds `{var}` again: name one of them otherwise", render(&iter))));
    }
    let k = format!("__dg_k{line}_{at}");
    let element = if borrowed { format!("(&{seq}[{k}])") } else { format!("({seq}[{k}].clone())") };
    let element = crate::sugar::toks(&element, line);
    walk_mut(&mut body, &mut |s| {
        for tokens in s.tokens_mut() {
            let mut out = Vec::with_capacity(tokens.len());
            for (i, t) in tokens.iter().enumerate() {
                let field = i > 0 && (tokens[i - 1].is(".") || tokens[i - 1].is("::"));
                if t.is(var) && !field {
                    out.extend(element.iter().cloned());
                } else {
                    out.push(t.clone());
                }
            }
            *tokens = out;
        }
        Ok(())
    })?;
    Ok((k.clone(), crate::sugar::toks(&format!("0usize..{seq}.len()"), line), body))
}

fn parse_domain_attr(group: &[Token]) -> Option<(&str, u32)> {
    // Matches `# [ name ( N ) ]`
    if group.len() == 7
        && group[0].is("#")
        && group[1].is("[")
        && group[2].is_ident()
        && group[3].is("(")
        && group[5].is(")")
        && group[6].is("]")
    {
        let id = group[4].text.parse::<u32>().ok()?;
        return Some((group[2].text.as_str(), id));
    }
    None
}

struct ProcAttrs {
    only: Option<Only>,
    total: bool,
    may_panic: bool,
    environment: bool,
    gpu_domain: Option<GpuDomain>,
}

fn proc_attributes(attrs: &[Token], what: &str, line: u32) -> Result<ProcAttrs> {
    let (mut only, mut total, mut may_panic, mut environment) = (None, false, false, false);
    let mut gpu_domain: Option<GpuDomain> = None;
    for group in attribute_groups(attrs) {
        if let Some((kind, id)) = parse_domain_attr(&group) {
            let dom = gpu_domain.get_or_insert_with(GpuDomain::default);
            match kind {
                "cta" | "workgroup" => dom.cta_or_wg = Some(id),
                "queue_family" => dom.queue_family = Some(id),
                "gpu" | "device" => dom.gpu_or_device = Some(id),
                _ => {
                    return Err(Error::at(line, format!("a `{what}` takes only `#[model]`, `#[native]`, `#[total]`, `#[may_panic]`, `#[environment]`, or GPU domain attributes (`#[cta(N)]`, `#[workgroup(N)]`, `#[queue_family(N)]`, `#[gpu(N)]`, `#[device(N)]`)")))
                }
            }
            continue;
        }
        match render(&group).as_str() {
            "# [ model ]" => only = Some(Only::Model),
            "# [ native ]" => only = Some(Only::Native),
            "# [ total ]" => total = true,
            "# [ may_panic ]" => may_panic = true,
            "# [ environment ]" => environment = true,
            _ => {
                return Err(Error::at(line, format!("a `{what}` takes only `#[model]`, `#[native]`, `#[total]`, `#[may_panic]`, `#[environment]`, or GPU domain attributes (`#[cta(N)]`, `#[workgroup(N)]`, `#[queue_family(N)]`, `#[gpu(N)]`, `#[device(N)]`)")))
            }
        }
    }
    if total && may_panic {
        return Err(Error::at(line, format!("a `#[total]` `{what}` cannot panic, so it takes no `#[may_panic]`")));
    }
    Ok(ProcAttrs {
        only,
        total,
        may_panic,
        environment,
        gpu_domain,
    })
}

/// Rewrites `announce(E)` in `aux` code to hand `E` to every monitor; each keeps the events of the
/// type it observes.
fn announce_to(s: &mut Stmt, monitors: &[String]) -> Result<()> {
    let StmtKind::Aux(tokens) = &mut s.kind else { return Ok(()) };
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let call = t.is("announce") && tokens.get(i + 1).is_some_and(|n| n.is("(")) && !(i > 0 && tokens[i - 1].is("."));
        if !call {
            out.push(t.clone());
            i += 1;
            continue;
        }
        if monitors.is_empty() {
            return Err(Error::at(t.line, "`announce(..)` needs a `monitor` to observe it"));
        }
        let mut depth = 0;
        let mut end = i + 1;
        loop {
            let Some(x) = tokens.get(end) else { return Err(Error::at(t.line, "unclosed `announce(`")) };
            if x.is("(") {
                depth += 1;
            } else if x.is(")") {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            end += 1;
        }
        let event = &tokens[i + 2..end];
        out.extend(toks("{", t.line));
        for m in monitors {
            out.extend(toks(&format!("{m}.observe(&("), t.line));
            out.extend(event.iter().cloned());
            out.extend(toks("));", t.line));
        }
        out.extend(toks("}", t.line));
        i = end + 1;
    }
    *tokens = out;
    Ok(())
}

/// A `hot` state of a machine is an obligation to leave: every member is eventually outside its
/// hot states, again and again.
fn hot_property(proc: &Proc) -> Property {
    let states: Vec<String> = proc.hot_states.iter().map(|k| format!("__m.__dg_state == {k}")).collect();
    let p = toks(&format!("! {}.iter().any(|__m| {})", proc.name, states.join(" || ")), proc.line);
    Property { name: format!("{}_leaves_hot_states", proc.name), forall: None, formula: Temporal::AlwaysEventually { p }, decreases: Vec::new() }
}

fn atomic_prim_of(ty: &[Token]) -> Option<(&str, &'static str)> {
    let last = ty.last()?;
    if !last.is_ident() {
        return None;
    }
    let prim = match last.text.as_str() {
        "AtomicU8" => "u8",
        "AtomicU16" => "u16",
        "AtomicU32" => "u32",
        "AtomicU64" => "u64",
        "AtomicUsize" => "usize",
        "AtomicI8" => "i8",
        "AtomicI16" => "i16",
        "AtomicI32" => "i32",
        "AtomicI64" => "i64",
        "AtomicIsize" => "isize",
        "AtomicBool" => "bool",
        _ => return None,
    };
    let valid_path = ty[..ty.len() - 1].iter().all(|t| t.is_ident() || t.is("::"));
    valid_path.then_some((last.text.as_str(), prim))
}

fn rewrite_transition_old(tokens: Tokens) -> Tokens {
    let mut out = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let prev_qual = i > 0 && (tokens[i - 1].is(".") || tokens[i - 1].is("::") || tokens[i - 1].is("fn"));
        if !prev_qual && t.is_ident() && t.text == "old" && tokens.get(i + 1).is_some_and(|n| n.is("(")) {
            if let Some(close) = crate::sugar::matching_close(&tokens, i + 1) {
                let inner = &tokens[i + 2..close];
                let line = t.line;
                match inner {
                    [ident] if ident.is_ident() => {
                        out.push(t.clone());
                        out.push(Token { kind: Kind::Punct, text: ".".into(), line });
                        out.push(ident.clone());
                        i = close + 1;
                        continue;
                    }
                    [ident, rest @ ..] if ident.is_ident() && rest.first().is_some_and(|x| x.is("[") || x.is(".")) => {
                        out.push(t.clone());
                        out.push(Token { kind: Kind::Punct, text: ".".into(), line });
                        out.push(ident.clone());
                        out.extend(rewrite_transition_old(rest.to_vec()));
                        i = close + 1;
                        continue;
                    }
                    [star, ident] if star.is("*") && ident.is_ident() => {
                        out.push(Token { kind: Kind::Punct, text: "(".into(), line });
                        out.push(star.clone());
                        out.push(t.clone());
                        out.push(Token { kind: Kind::Punct, text: ".".into(), line });
                        out.push(ident.clone());
                        out.push(Token { kind: Kind::Punct, text: ")".into(), line });
                        i = close + 1;
                        continue;
                    }
                    [star, ident, rest @ ..] if star.is("*") && ident.is_ident() && rest.first().is_some_and(|x| x.is("[") || x.is(".")) => {
                        out.push(Token { kind: Kind::Punct, text: "(".into(), line });
                        out.push(star.clone());
                        out.push(t.clone());
                        out.push(Token { kind: Kind::Punct, text: ".".into(), line });
                        out.push(ident.clone());
                        out.extend(rewrite_transition_old(rest.to_vec()));
                        out.push(Token { kind: Kind::Punct, text: ")".into(), line });
                        i = close + 1;
                        continue;
                    }
                    _ => {}
                }
            }
        }
        out.push(t.clone());
        i += 1;
    }
    out
}

fn shared_kind(ty: &[Token], line: u32) -> Result<SharedKind> {
    if let Some((atomic, prim)) = atomic_prim_of(ty) {
        return Err(Error::at(
            line,
            format!("Danger makes `shared` primitives atomic automatically: write `{prim}` instead of `{atomic}`"),
        ));
    }
    if ty.len() >= 5 && ty[0].is("[") && ty.last().unwrap().is("]") {
        if let [elem, _len] = split_top(&ty[1..ty.len() - 1], ";").as_slice() {
            if let Some((atomic, prim)) = atomic_prim_of(elem) {
                return Err(Error::at(
                    line,
                    format!("Danger makes `shared` primitives atomic automatically: write `[{prim}; N]` instead of `[{atomic}; N]`"),
                ));
            }
        }
    }
    if ty.len() == 1 && ATOMIC_PRIMS.contains(&ty[0].text.as_str()) {
        return Ok(SharedKind::Atomic { prim: ty[0].text.clone() });
    }
    if ty.len() >= 5 && ty[0].is("[") && ty[2].is(";") && ty.last().unwrap().is("]") {
        let prim = ty[1].text.clone();
        if ATOMIC_PRIMS.contains(&prim.as_str()) {
            return Ok(SharedKind::AtomicArray { prim, len: ty[3..ty.len() - 1].to_vec() });
        }
    }
    if ty.len() >= 5 && ty[0].is("[") && ty[1].is("Mutex") {
        if let [element, len] = &split_top(&ty[1..ty.len() - 1], ";")[..] {
            if let SharedKind::Mutex { inner, len: None } = shared_kind(element, line)? {
                return Ok(SharedKind::Mutex { inner, len: Some(len.clone()) });
            }
        }
    }
    if ty.len() >= 4 && ty[0].is("Mutex") && ty[1].is("<") {
        let mut inner = ty[2..].to_vec();
        match inner.last().map(|t| t.text.as_str()) {
            Some(">") => {
                inner.pop();
            }
            Some(">>") => {
                let last = inner.last_mut().unwrap();
                last.text = ">".into();
            }
            _ => return Err(Error::at(line, "malformed Mutex type")),
        }
        return Ok(SharedKind::Mutex { inner, len: None });
    }
    if crate::aux_int::is_int_ty(ty) {
        return Err(Error::at(line, "`Int` is an unbounded counter type for `aux` state only"));
    }
    Err(Error::at(
        line,
        format!(
            "shared state must be an atomic integer or bool, a Mutex<T>, an array of either, or a struct of these, not `{}`: \
             anything else could be accessed without an interleaving point",
            render(ty)
        ),
    ))
}

/// Declares what a bypass bound counts with, and its claim: [`Overtake`] says how the steps keep the count.
fn overtaken(program: &mut Program, over: Overtake) {
    let line = over.line;
    let at = |text: &str| -> Tokens {
        let mut tokens = crate::lexer::lex(text).unwrap_or_default();
        tokens.iter_mut().for_each(|t| t.line = line);
        tokens
    };
    program.auxes.push(AuxGlobal { name: over.count(), ty: at("u64"), init: at("0"), line });
    program.auxes.push(AuxGlobal { name: over.on(), ty: at("bool"), init: at("false"), line });
    let mut expr = at(&format!("{} <= (", over.count()));
    expr.extend(over.most.iter().cloned());
    expr.extend(at(") as u64"));
    program.invariants.push(Invariant { name: over.name.clone(), expr, when: Vec::new(), by: None, pre: PreScope::default() });
    program.overtakes.push(over);
}

/// Takes `decreases E1, E2, ..` off the end of a property: the entries of the measure, split at the commas
/// outside brackets.
fn measure(body: &mut Tokens) -> Vec<Tokens> {
    let mut depth = 0;
    let at = body.iter().position(|t| {
        if t.kind == Kind::Punct {
            depth += i32::from(["(", "[", "{"].iter().any(|c| t.is(c))) - i32::from([")", "]", "}"].iter().any(|c| t.is(c)));
        }
        depth == 0 && t.is("decreases")
    });
    let Some(at) = at else { return Vec::new() };
    let rest = body.split_off(at + 1);
    body.pop();
    split_top(&rest, ",")
}

/// Takes `within STEPS` off the end of a property. `within` is a word of its own only behind an
/// expression and before another.
fn bound(body: &mut Tokens) -> Option<Tokens> {
    let mut depth = 0;
    let ends = |t: &Token| t.kind != Kind::Punct || [")", "]", "}"].iter().any(|c| t.is(c));
    let begins = |t: &Token| t.kind != Kind::Punct || t.is("(");
    let at = body.iter().enumerate().rev().find_map(|(at, t)| {
        if t.kind == Kind::Punct {
            depth += i32::from([")", "]", "}"].iter().any(|c| t.is(c))) - i32::from(["(", "[", "{"].iter().any(|c| t.is(c)));
        }
        let word = depth == 0 && t.is("within") && at > 0 && ends(&body[at - 1]) && !body[at - 1].is("leads_to");
        (word && body.get(at + 1).is_some_and(begins)).then_some(at)
    })?;
    let steps = body.split_off(at + 1);
    body.pop();
    Some(steps)
}

fn literal_u32(token: Option<&Token>, line: u32, what: &str) -> Result<u32> {
    token
        .filter(|t| t.kind == Kind::Literal)
        .and_then(|t| t.text.replace('_', "").parse().ok())
        .ok_or_else(|| Error::at(line, format!("{what} takes an integer literal")))
}

fn stmt(line: u32, source: impl Into<String>, kind: StmtKind) -> Stmt {
    Stmt { line, source: source.into(), kind }
}

/// Puts `judge` before each `return` of a proc's body, so that a contract on its return is judged
/// at every one, as at the end.
fn at_each_return(body: &mut Vec<Stmt>, judge: &Stmt) {
    let mut k = 0;
    while k < body.len() {
        if matches!(body[k].kind, StmtKind::Return) {
            body.insert(k, judge.clone());
            k += 1;
        } else {
            body[k].children_mut().into_iter().for_each(|child| at_each_return(child, judge));
        }
        k += 1;
    }
}

/// `aux { assert!(EXPR, "MESSAGE"); }`: how a clause is checked in the model.
fn aux_assert(expr: &[Token], message: &str, line: u32) -> Stmt {
    let mut code = toks("assert!(", line);
    code.extend(expr.iter().cloned());
    code.extend(toks(&format!(", \"{}\");", escape(message)), line));
    stmt(line, message, StmtKind::Aux(code))
}

impl Parser {
    fn done(&self) -> bool {
        self.at >= self.tokens.len()
    }

    fn line(&self) -> u32 {
        self.tokens.get(self.at).or(self.tokens.last()).map_or(0, |t| t.line)
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.at)
    }

    fn peek_text(&self) -> String {
        self.peek().map(|t| t.text.clone()).unwrap_or_default()
    }

    fn peek_is(&self, text: &str) -> bool {
        self.peek().is_some_and(|t| t.is(text))
    }

    fn peek_at_is(&self, offset: usize, text: &str) -> bool {
        self.tokens.get(self.at + offset).is_some_and(|t| t.is(text))
    }

    fn bump(&mut self) -> Token {
        let token = self.tokens[self.at].clone();
        self.at += 1;
        token
    }

    fn eat(&mut self, text: &str) -> bool {
        if self.peek_is(text) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, text: &str) -> Result<()> {
        if self.eat(text) {
            Ok(())
        } else {
            Err(Error::at(self.line(), format!("expected `{text}`, found `{}`", self.peek_text())))
        }
    }

    fn ident(&mut self) -> Result<String> {
        match self.peek() {
            Some(t) if t.kind == Kind::Ident => Ok(self.bump().text),
            _ => Err(Error::at(self.line(), format!("expected a name, found `{}`", self.peek_text()))),
        }
    }

    fn hoister(&mut self, line: u32) -> Hoister<'_> {
        Hoister { host: self, line }
    }

    fn expect_attrs_empty(&self, attrs: &[Token], what: &str) -> Result<()> {
        if attrs.is_empty() {
            Ok(())
        } else {
            Err(Error::at(self.line(), format!("attributes are not allowed on `{what}`")))
        }
    }

    /// `#![panic(unwind)]`, which may only open the file, as a crate's options do in Rattle.
    fn panic_setting(&mut self) -> Result<bool> {
        if !(self.peek_is("#") && self.peek_at_is(1, "!") && self.peek_at_is(2, "[") && self.peek_at_is(3, "panic")) {
            return Ok(false);
        }
        let line = self.line();
        self.bump();
        self.bump();
        let group = self.balanced()?;
        match render(&group).as_str() {
            "[ panic ( unwind ) ]" => Ok(true),
            "[ panic ( abort ) ]" => Ok(false),
            other => Err(Error::at(line, format!("`#!{other}`: the panic setting is `#![panic(unwind)]` or `#![panic(abort)]`"))),
        }
    }

    fn attributes(&mut self) -> Result<Tokens> {
        let mut attrs = Vec::new();
        while self.peek_is("#") && self.peek_at_is(1, "[") {
            attrs.push(self.bump());
            attrs.extend(self.balanced()?);
        }
        Ok(attrs)
    }

    fn balanced(&mut self) -> Result<Tokens> {
        let start_line = self.line();
        let mut out = vec![self.bump()];
        let mut depth = 1;
        while depth > 0 {
            if self.done() {
                return Err(Error::at(start_line, "unbalanced delimiter"));
            }
            let t = self.bump();
            if matches!(t.text.as_str(), "(" | "[" | "{") && t.kind == Kind::Punct {
                depth += 1;
            } else if matches!(t.text.as_str(), ")" | "]" | "}") && t.kind == Kind::Punct {
                depth -= 1;
            }
            out.push(t);
        }
        Ok(out)
    }

    fn braced(&mut self) -> Result<Tokens> {
        if !self.peek_is("{") {
            return Err(Error::at(self.line(), format!("expected `{{`, found `{}`", self.peek_text())));
        }
        let mut inner = self.balanced()?;
        inner.remove(0);
        inner.pop();
        Ok(inner)
    }

    fn until(&mut self, stops: &[&str]) -> Result<Tokens> {
        let start_line = self.line();
        let mut out = Vec::new();
        let mut depth = 0i32;
        loop {
            let Some(t) = self.peek() else {
                return Err(Error::at(start_line, format!("expected one of {stops:?} before end of file")));
            };
            if depth == 0 && t.kind != Kind::Literal && stops.contains(&t.text.as_str()) {
                return Ok(out);
            }
            if t.kind == Kind::Punct {
                match t.text.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => {
                        depth -= 1;
                        if depth < 0 {
                            return Err(Error::at(t.line, format!("unexpected `{}`", t.text)));
                        }
                    }
                    _ => {}
                }
            }
            out.push(self.bump());
        }
    }

    /// A type inside angle brackets, up to a `,` or the closing `>` at depth 0. A `>>` that closes
    /// two levels is split.
    fn angled_type(&mut self) -> Result<Tokens> {
        let mut out = Vec::new();
        let mut depth = 0i32;
        loop {
            let line = self.line();
            let Some(t) = self.peek().cloned() else { return Err(Error::at(line, "unclosed `<`")) };
            match t.text.as_str() {
                "," | ">" if depth == 0 => return Ok(out),
                ">>" if depth == 0 => return Err(Error::at(line, "unbalanced `>>`")),
                ">>" if depth == 1 => {
                    out.push(Token { text: ">".into(), ..t });
                    self.tokens[self.at].text = ">".into();
                    return Ok(out);
                }
                "<" => depth += 1,
                ">" => depth -= 1,
                ">>" => depth -= 2,
                _ => {}
            }
            out.push(self.bump());
        }
    }

    /// `NAME: TYPE = VALUE;`
    fn declaration(&mut self) -> Result<(String, Tokens, Tokens)> {
        let name = self.ident()?;
        self.expect(":")?;
        let ty = self.until(&["="])?;
        self.expect("=")?;
        let value = self.until(&[";"])?;
        self.expect(";")?;
        Ok((name, ty, value))
    }

    fn shared(&mut self, attrs: &[Token], line: u32) -> Result<(Shared, crate::discipline::Rules)> {
        let name = self.ident()?;
        self.expect(":")?;
        let ty = cell_type(&self.until(&["=", "level", "held", "ascending", "gated"])?);
        let level = if self.eat("level") { Some(literal_u32(Some(&self.bump()), line, "`level`")?) } else { None };
        // After the level: `ascending`, `gated by CV`, `held across E, .. "WHY"` (src/discipline.rs).
        let mut rules = crate::discipline::Rules::read(&self.until(&["="])?, line)?;
        self.expect("=")?;
        let init = cell_value(&self.until(&[";"])?);
        self.expect(";")?;
        // `Semaphore` is a count of free units under a lock, which `acquire` takes and gives back.
        let ty = if rules.semaphore(&ty) { toks("Mutex<u64>", line) } else { ty };
        let kind = shared_kind(&ty, line)?;
        if level.is_some() && !matches!(kind, SharedKind::Mutex { .. }) {
            return Err(Error::at(line, format!("`{name}`: only a `Mutex` or a `Semaphore` has a level")));
        }
        let mut shared = Shared { name, ty, kind, init, level, align: None, havoc: false, durable: false, line };
        for group in attribute_groups(attrs) {
            let text = render(&group);
            if let Some(host) = crate::discipline::host_attribute(&group) {
                rules.host = Some(host.map_err(|why| Error::at(line, why))?);
            } else if text == "# [ model ( havoc ) ]" {
                shared.havoc = true;
            } else if text == "# [ durable ]" {
                shared.durable = true;
            } else if text == "# [ wake ]" {
            } else if text.starts_with("# [ align (") && group.len() == 7 {
                let align = literal_u32(group.get(4), line, "`#[align(N)]`")?;
                if !align.is_power_of_two() {
                    return Err(Error::at(line, "`#[align(N)]` takes a power of two"));
                }
                shared.align = Some(align);
            } else {
                return Err(Error::at(line, format!("a `shared` item takes `#[align(N)]`, `#[durable]`, `#[wake]`, `#[host(\"NAME\")]` or `#[model(havoc)]`, not `{text}`")));
            }
        }
        if shared.havoc && matches!(shared.kind, SharedKind::Mutex { .. }) {
            return Err(Error::at(line, "`#[model(havoc)]` applies to atomics, not to a `Mutex`"));
        }
        Ok((shared, rules))
    }

    fn rust_item(&mut self, attrs: Tokens) -> Result<RustItem> {
        let start_line = self.line();
        let mut only = None;
        let mut kept_attrs = Vec::new();
        let mut contract = FnContract::default();
        let mut not_shape = false;
        let mut model_only = false;
        for group in attribute_groups(&attrs) {
            match render(&group).as_str() {
                "# [ model ]" => only = Some(Only::Model),
                // Kept for `imports::resolve` and `danger lint`; stripped in `gen.rs` before Rust emission.
                "# [ not_shape ]" => {
                    not_shape = true;
                    kept_attrs.extend(group);
                }
                "# [ model_only ]" => {
                    model_only = true;
                    kept_attrs.extend(group);
                }
                "# [ native ]" => only = Some(Only::Native),
                _ => {
                    if !parse_fn_contract_attr(&group, &mut contract, &mut self.deprecations)? {
                        kept_attrs.extend(group);
                    }
                }
            }
        }
        let mut body = Vec::new();
        if self.peek_is("pub") {
            body.push(self.bump());
            if self.peek_is("(") {
                body.extend(self.balanced()?);
            }
        }
        let keyword = self.peek_text();
        if !RUST_ITEMS.contains(&keyword.as_str()) {
            return Err(Error::at(
                start_line,
                format!("expected an item (shared, aux, param, variant, proc, machine, invariant, property, spec, refines, monitor, model, expect, or a Rust item), found `{keyword}`"),
            ));
        }
        let mut keyword_at = self.at;
        // `extern "C" fn f() { .. }`, a function that code outside Danger calls: its keyword is `fn`.
        if self.tokens[keyword_at].is("extern")
            && self.tokens.get(keyword_at + 1).is_some_and(|t| t.text.starts_with('"'))
            && self.tokens.get(keyword_at + 2).is_some_and(|t| t.is("fn") || t.is("unsafe"))
        {
            keyword_at += 2;
        }
        while matches!(self.tokens[keyword_at].text.as_str(), "const" | "unsafe" | "async" | "extern")
            && self.tokens.get(keyword_at + 1).is_some_and(|t| t.is("fn") || t.is("unsafe") || t.is("async"))
        {
            keyword_at += 1;
        }
        let keyword = self.tokens[keyword_at].text.clone();
        let name = self.tokens.get(keyword_at + 1).filter(|t| t.is_ident()).map(|t| t.text.clone());
        let ends_at_semicolon_only = matches!(keyword.as_str(), "use" | "const" | "static" | "type");
        loop {
            if self.done() {
                return Err(Error::at(start_line, "unterminated item"));
            }
            if self.peek_is(";") {
                body.push(self.bump());
                break;
            }
            if self.peek_is("{") || self.peek_is("(") || self.peek_is("[") {
                let opener_is_brace = self.peek_is("{");
                body.extend(self.balanced()?);
                if opener_is_brace && !ends_at_semicolon_only {
                    break;
                }
                continue;
            }
            body.push(self.bump());
        }
        if not_shape && !matches!(keyword.as_str(), "const" | "fn") {
            return Err(Error::at(start_line, format!("`#[not_shape]` marks a `const` or `fn`, not a `{keyword}`")));
        }
        if model_only && keyword != "fn" {
            return Err(Error::at(start_line, format!("`#[model_only]` marks a `fn`, not a `{keyword}`")));
        }
        if model_only {
            self.deprecations.push(Deprecation {
                line: start_line,
                old: "#[model_only]".into(),
                replacement: "#[not_shape]".into(),
                message: "`#[model_only]` is deprecated (it still compiles into native builds, unlike `#[model]`); write `#[not_shape]` to skip shape linting, or `#[model]` for model-only code".into(),
            });
        }
        if !contract.is_empty() && keyword != "fn" {
            return Err(Error::at(
                start_line,
                format!("`#[requires]`, `#[ensures]`, `#[decreases]`, and `#[antt_proof]` only apply to `fn` items, not `{keyword}`"),
            ));
        }
        let inlined = keyword == "fn" && name.as_ref().is_some_and(|n| self.functions.get(n).is_some());
        Ok(RustItem { module_source: None, attrs: kept_attrs, body, only, keyword, name, inlined, contract })
    }

    fn index_range(&mut self) -> Result<Option<(String, Tokens, Tokens)>> {
        if !self.eat("[") {
            return Ok(None);
        }
        let var = self.ident()?;
        self.expect("in")?;
        let lo = self.until(&[".."])?;
        self.expect("..")?;
        let hi = self.until(&["]"])?;
        self.expect("]")?;
        Ok(Some((var, lo, hi)))
    }

    fn proc_header(&mut self, line: u32) -> Result<Proc> {
        self.lock_indexes.clear();
        let name = self.ident()?;
        let index = self.index_range()?;
        let mut proc = Proc {
            name,
            index,
            daemon: false,
            unfair: false,
            dormant: false,
            total: false,
            may_panic: false,
            environment: false,
            gpu_domain: None,
            mailbox: None,
            only: None,
            body: Vec::new(),
            hot_states: Vec::new(),
            line,
        };
        while !self.peek_is("{") && !CLAUSE_WORDS.contains(&self.peek_text().as_str()) {
            let at = self.line();
            match self.ident()?.as_str() {
                "daemon" => proc.daemon = true,
                "unfair" => proc.unfair = true,
                "dormant" => proc.dormant = true,
                "idle" => {
                    self.idle.insert(proc.name.clone());
                }
                "strong" => {
                    return Err(Error::at(at, format!("v2's `strong` modifier is an item in v3: `fair strong {};`", proc.name)))
                }
                "mailbox" => proc.mailbox = Some(self.mailbox(at)?),
                other => {
                    return Err(Error::at(at, format!("unknown modifier `{other}`: expected daemon, unfair, dormant, idle or mailbox<M>(..)")))
                }
            }
        }
        Ok(proc)
    }

    fn mailbox(&mut self, line: u32) -> Result<Mailbox> {
        if !self.eat("<") {
            return Err(Error::at(line, "v3's mailbox names its message type: `mailbox<M>(disciplines)`"));
        }
        let mut mailbox = Mailbox { message: self.angled_type()?, ..Mailbox::default() };
        if self.eat(",") {
            if !self.eat("reply") {
                return Err(Error::at(line, "expected `reply R` after the message type"));
            }
            mailbox.reply = Some(self.angled_type()?);
        }
        self.expect(">")?;
        if self.eat("(") {
            loop {
                match self.ident()?.as_str() {
                    "unordered" => mailbox.unordered = true,
                    "lossy" => mailbox.lossy = true,
                    "duplicating" => mailbox.duplicating = true,
                    other => {
                        return Err(Error::at(
                            line,
                            format!("unknown mailbox discipline `{other}`: expected unordered, lossy or duplicating"),
                        ))
                    }
                }
                if !self.eat(",") {
                    break;
                }
            }
            self.expect(")")?;
        }
        Ok(mailbox)
    }

    fn clauses(&mut self, words: &[&str]) -> Result<Vec<Clause>> {
        let mut clauses = Vec::new();
        while words.contains(&self.peek_text().as_str()) && (self.peek_at_is(1, "{") || self.peek_at_is(2, "{")) {
            let line = self.line();
            let word = self.bump().text;
            let name = if self.peek_is("{") { None } else { Some(self.ident()?) };
            let body = self.braced()?;
            clauses.push(Clause { word, name, body, line });
        }
        Ok(clauses)
    }

    /// Desugars a `requires` to a check before `body` and an `ensures` to one after it, both in the
    /// model only. `total_if` is parsed and not checked. `vars` gives the type of each variable a
    /// clause may read as `x.old`.
    fn apply_clauses(&self, clauses: &[Clause], body: &mut Vec<Stmt>, vars: &[(String, Tokens)], owner: &str) -> Result<()> {
        let mut before = Vec::new();
        let mut after = Vec::new();
        for clause in clauses {
            let title = match &clause.name {
                Some(name) => format!("{owner}: `{} {name}`", clause.word),
                None => format!("{owner}: `{}`", clause.word),
            };
            match clause.word.as_str() {
                "total_if" => continue,
                "requires" | "ensures" => {}
                other => return Err(Error::at(clause.line, format!("`{other}` does not apply here"))),
            }
            let mut olds = Vec::new();
            let expr = clause_expr(&clause.body, &mut olds)?;
            if clause.word == "requires" && !olds.is_empty() {
                return Err(Error::at(clause.line, "a `requires` cannot read `.old`"));
            }
            let mut forget = String::new();
            for old in olds {
                let Some((_, ty)) = vars.iter().find(|(n, _)| *n == old) else {
                    return Err(Error::at(clause.line, format!("`{old}.old`: `{old}` is not a variable this clause can see")));
                };
                before.push(stmt(
                    clause.line,
                    format!("{old}.old"),
                    StmtKind::Let {
                        name: format!("__old_{old}"),
                        ty: Some(ty.clone()),
                        mutable: true,
                        aux: true,
                        rhs: Rhs::Expr(toks(&format!("{old}.clone()"), clause.line)),
                    },
                ));
                forget.push_str(&format!("__old_{old} = Default::default(); "));
            }
            let check = aux_assert(&expr, &format!("{title} fails"), clause.line);
            if clause.word == "requires" {
                before.push(check);
            } else {
                after.push(check);
                if !forget.is_empty() {
                    after.push(stmt(clause.line, format!("{title} done"), StmtKind::Aux(toks(&forget, clause.line))));
                }
            }
        }
        before.append(body);
        before.extend(after);
        *body = before;
        Ok(())
    }

    fn proc_item(&mut self, line: u32) -> Result<Proc> {
        let mut proc = self.proc_header(line)?;
        let mut clauses = self.clauses(CLAUSE_WORDS)?;
        let mut returns = Vec::new();
        while let Some(contract) = self.return_contract()? {
            returns.push(contract);
            clauses.extend(self.clauses(CLAUSE_WORDS)?);
        }
        proc.body = self.block()?;
        let owner = format!("proc `{}`", proc.name);
        self.apply_clauses(&clauses, &mut proc.body, &[], &owner)?;
        for (name, expr, line) in returns {
            if self.returns.iter().any(|(_, claim)| claim.name == name) {
                return Err(Error::at(line, format!("a second `ensures {name} on return`: give each contract a name of its own")));
            }
            let word = format!("{RETURN_BROKE}{name}");
            let mut set = toks(&format!("{word} |= !("), line);
            set.extend(expr);
            set.extend(toks(");", line));
            let judge = stmt(line, format!("ensures {name} on return"), StmtKind::Aux(set));
            at_each_return(&mut proc.body, &judge);
            proc.body.push(judge);
            let aux = AuxGlobal { name: word.clone(), ty: toks("bool", line), init: toks("false", line), line };
            let claim = Invariant { name, expr: toks(&format!("!{word}"), line), when: Vec::new(), by: None, pre: PreScope::default() };
            self.returns.push((aux, claim));
        }
        Ok(proc)
    }

    /// `ensures NAME on return { P } unless { U } ..`: what holds each time the proc returns, once
    /// its last step is taken, unless one of the conditions does. Gives the name, the condition
    /// `(P) || (U) || ..` and the line.
    fn return_contract(&mut self) -> Result<Option<(String, Tokens, u32)>> {
        if !(self.peek_is("ensures") && self.peek_at_is(2, "on") && self.peek_at_is(3, "return")) {
            return Ok(None);
        }
        let line = self.line();
        self.bump();
        let name = self.ident()?;
        self.bump();
        self.bump();
        let body = self.braced()?;
        if body.is_empty() {
            return Err(Error::at(line, format!("`ensures {name} on return {{ .. }}` needs a condition")));
        }
        let mut expr = toks("(", line);
        expr.extend(clause_expr(&body, &mut Vec::new())?);
        expr.extend(toks(")", line));
        while self.eat("unless") {
            let unless = self.braced()?;
            if unless.is_empty() {
                return Err(Error::at(line, format!("`unless {{ .. }}` of `ensures {name} on return` needs a condition")));
            }
            expr.extend(toks(" || (", line));
            expr.extend(clause_expr(&unless, &mut Vec::new())?);
            expr.extend(toks(")", line));
        }
        Ok(Some((name, expr, line)))
    }

    /// A P-style machine, desugared to a `proc`: its `var`s become locals, and a loop runs the
    /// current state's `entry` once on arrival, then a `receive` over its handlers. A state with no
    /// handlers is final: the machine stops there. Each law is checked when the machine starts and
    /// after every handler.
    fn machine(&mut self, line: u32) -> Result<Proc> {
        let mut proc = self.proc_header(line)?;
        self.expect("{")?;
        let mut body = Vec::new();
        let mut vars: Vec<(String, Tokens)> = Vec::new();
        let mut laws: Vec<(String, Tokens, u32)> = Vec::new();
        let mut states: Vec<MachineState> = Vec::new();
        let mut start = None;
        let names = self.machine_state_names()?;
        self.machine_states = Some(names.clone());
        while !self.eat("}") {
            let at = self.line();
            if self.eat("var") {
                let name = self.ident()?;
                self.expect(":")?;
                let ty = self.until(&["="])?;
                self.expect("=")?;
                let init = self.until(&[";"])?;
                self.expect(";")?;
                vars.push((name.clone(), ty.clone()));
                body.push(stmt(at, format!("var {name}"), StmtKind::Let { name, ty: Some(ty), mutable: true, aux: false, rhs: Rhs::Expr(init) }));
                continue;
            }
            if self.eat("ghost") {
                let name = self.ident()?;
                self.expect(":")?;
                let law = self.braced()?;
                self.expect(";")?;
                laws.push((name, law, at));
                continue;
            }
            if self.eat("start") {
                if start.is_some() {
                    return Err(Error::at(at, "a machine has exactly one `start state`"));
                }
                start = Some(states.len());
            }
            let hot = self.eat("hot");
            self.expect("state")?;
            let name = self.ident()?;
            self.expect("{")?;
            let entry = if self.eat("entry") { Some(self.block()?) } else { None };
            let (mut arms, defers, timeout) = self.arms(true, &vars, &proc.name)?;
            for arm in &mut arms {
                for (law_name, law, law_line) in &laws {
                    let expr = clause_expr(law, &mut Vec::new())?;
                    arm.body.push(aux_assert(&expr, &format!("machine `{}`: law `{law_name}` fails after a handler", proc.name), *law_line));
                }
            }
            self.fresh += 1;
            if hot {
                proc.hot_states.push(states.len() as u32);
            }
            states.push(MachineState { name, line: at, id: self.fresh, entry, arms, defers, timeout });
        }
        self.machine_states = None;
        let start = start.ok_or_else(|| Error::at(line, format!("machine `{}` needs a `start state`", proc.name)))?;
        for (law_name, law, law_line) in &laws {
            let expr = clause_expr(law, &mut Vec::new())?;
            body.push(aux_assert(&expr, &format!("machine `{}`: law `{law_name}` fails at the start", proc.name), *law_line));
        }
        let rust = |line: u32, text: &str| stmt(line, "", StmtKind::Rust(toks(text, line)));
        body.push(stmt(
            line,
            "",
            StmtKind::Let { name: "__dg_state".into(), ty: Some(toks("u32", line)), mutable: true, aux: false, rhs: Rhs::Expr(toks(&start.to_string(), line)) },
        ));
        body.push(stmt(
            line,
            "",
            StmtKind::Let { name: "__dg_entered".into(), ty: Some(toks("bool", line)), mutable: true, aux: false, rhs: Rhs::Expr(toks("false", line)) },
        ));
        let mut entries: Vec<Stmt> = Vec::new();
        let mut dispatch: Vec<Stmt> = Vec::new();
        for (k, state) in states.into_iter().enumerate().rev() {
            let cond = toks(&format!("__dg_state == {k}"), state.line);
            if let Some(entry) = state.entry {
                let otherwise = (!entries.is_empty()).then(|| std::mem::take(&mut entries));
                entries = vec![stmt(state.line, "", StmtKind::If { cond: cond.clone(), then: entry, otherwise })];
            }
            let run = if state.arms.is_empty() && state.defers.is_empty() && state.timeout.is_none() {
                vec![stmt(state.line, "", StmtKind::Return)]
            } else {
                vec![stmt(
                    state.line,
                    format!("state {}", state.name),
                    StmtKind::Receive { id: state.id, arms: state.arms, defers: state.defers, timeout: state.timeout },
                )]
            };
            dispatch = if dispatch.is_empty() {
                run
            } else {
                vec![stmt(state.line, "", StmtKind::If { cond, then: run, otherwise: Some(dispatch) })]
            };
        }
        let mut arrive = vec![rust(line, "__dg_entered = true;")];
        arrive.extend(entries);
        let step = stmt(line, "", StmtKind::If { cond: toks("!__dg_entered", line), then: arrive, otherwise: Some(dispatch) });
        body.push(stmt(line, "", StmtKind::Loop { body: vec![step] }));
        walk_mut(&mut body, &mut |s| resolve_goto(s, &names))?;
        proc.body = body;
        Ok(proc)
    }

    fn machine_state_names(&self) -> Result<Vec<String>> {
        let mut names = Vec::new();
        let mut depth = 1;
        let mut i = self.at;
        while let Some(t) = self.tokens.get(i) {
            match t.text.as_str() {
                "{" | "(" | "[" if t.kind == Kind::Punct => depth += 1,
                "}" | ")" | "]" if t.kind == Kind::Punct => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                "state" if depth == 1 && t.is_ident() => {
                    if let Some(name) = self.tokens.get(i + 1).filter(|n| n.is_ident()) {
                        names.push(name.text.clone());
                    }
                }
                _ => {}
            }
            i += 1;
        }
        Ok(names)
    }

    /// The arms of a `receive`, or a machine state's handlers (`on PATTERN ..`): each is
    /// `PATTERN [from NAME] [if GUARD] {CLAUSE} => { .. }`, plus `defer PATTERN;` and one optional
    /// `else [after DURATION] => { .. }` for the timeout. Consumes the closing brace.
    fn arms(&mut self, machine: bool, vars: &[(String, Tokens)], owner: &str) -> Result<(Vec<ReceiveArm>, Vec<Tokens>, Option<Timeout>)> {
        let (mut arms, mut defers, mut timeout) = (Vec::new(), Vec::new(), None);
        while !self.eat("}") {
            let at = self.line();
            if self.done() {
                return Err(Error::at(at, "unclosed receive"));
            }
            let attrs = self.attributes()?;
            let total = match render(&attrs).as_str() {
                "" => false,
                "# [ total ]" if machine => true,
                _ => return Err(Error::at(at, "a handler takes only `#[total]`")),
            };
            if self.eat("defer") {
                defers.push(self.until(&[";"])?);
                self.expect(";")?;
                continue;
            }
            if self.eat("else") {
                if timeout.is_some() {
                    return Err(Error::at(at, "a receive has at most one `else` (timeout) arm"));
                }
                let duration = if self.eat("after") { Some(self.until(&["=>"])?) } else { None };
                self.expect("=>")?;
                timeout = Some(Timeout { duration, body: self.block()? });
                self.eat(",");
                continue;
            }
            if machine && !self.eat("on") {
                return Err(Error::at(at, format!("expected `on`, `defer`, `else` or `}}` in a state, found `{}`", self.peek_text())));
            }
            let mut stops = vec!["from", "if", "=>"];
            stops.extend(CLAUSE_WORDS);
            let pattern = self.until(&stops)?;
            if pattern.iter().any(|t| t.is("mut")) {
                return Err(Error::at(at, "a receive pattern's bindings are immutable in the checker: copy into a `let mut`"));
            }
            let from = if self.eat("from") { Some(self.ident()?) } else { None };
            let guard = if self.eat("if") {
                let mut stops = vec!["=>"];
                stops.extend(CLAUSE_WORDS);
                let guard = self.until(&stops)?;
                Some(self.hoister(at).forbid(&guard, "a guard")?)
            } else {
                None
            };
            let clauses = self.clauses(CLAUSE_WORDS)?;
            self.expect("=>")?;
            if !self.peek_is("{") {
                return Err(Error::at(self.line(), "a receive arm's body is a block: `=> { .. }`"));
            }
            let mut body = self.block()?;
            self.apply_clauses(&clauses, &mut body, vars, &format!("a handler of `{owner}` (line {at})"))?;
            self.eat(",");
            arms.push(ReceiveArm { pattern, from, guard, body, total, line: at });
        }
        Ok((arms, defers, timeout))
    }

    /// `cover NAME: EXPR;`, or `cover NAME[p in A..B]: EXPR;` for one goal `NAME[k]` per `k`.
    fn cover(&mut self) -> Result<Vec<Invariant>> {
        let line = self.line();
        let name = self.ident()?;
        let mut over: Option<(String, Vec<u64>)> = None;
        if self.eat("[") {
            let var = self.ident()?;
            self.expect("in")?;
            let range = self.until(&["]"])?;
            self.expect("]")?;
            let values = crate::coverage::range(&range).ok_or_else(|| Error::at(line, format!("`cover {name}[{var} in ..]` takes a range of integer literals, such as `1..23`")))?;
            over = Some((var, values));
        }
        self.expect(":")?;
        let expr = quantify(&self.until(&[";"])?)?;
        self.expect(";")?;
        Ok(match over {
            None => vec![Invariant { name, expr, when: Vec::new(), by: None, pre: PreScope::Declared }],
            Some((var, values)) => values
                .into_iter()
                .map(|k| {
                    let expr = expr.iter().map(|t| if t.is_ident() && t.text == var { Token { kind: Kind::Literal, text: k.to_string(), line: t.line } } else { t.clone() }).collect();
                    Invariant { name: format!("{name}[{k}]"), expr, when: Vec::new(), by: None, pre: PreScope::Declared }
                })
                .collect(),
        })
    }

    fn named_predicate(&mut self) -> Result<Invariant> {
        let name = self.ident()?;
        if self.peek_is("[") {
            return Err(Error::at(
                self.line(),
                format!("put variant guards before the name (`invariant [VARIANT] {name}: ...;`), or use `forall i in 0..N {{ ... }}` for indexed claims"),
            ));
        }
        // `lemma NAME self: pre all: ..;`: the pre-state of the claim's consecution carries the
        // whole invariant set, said explicitly (F6.10).
        let mut pre = PreScope::Declared;
        if self.peek_is("self") && self.peek_at_is(1, ":") {
            self.bump();
            self.bump();
            self.expect("pre")?;
            let line = self.line();
            if !self.eat("all") {
                return Err(Error::at(line, "the only pre-state scope is `all`: `lemma NAME self: pre all: EXPR;`"));
            }
            pre = PreScope::All;
        }
        let by = if self.eat("by") { Some(self.supports(&name)?) } else { None };
        if pre == PreScope::All && by.is_some() {
            return Err(Error::at(
                self.line(),
                format!("`{name}` says `by` and `self: pre all`: the first names the whole pre-state its proof may use, the second asks for every claim; say one"),
            ));
        }
        if pre == PreScope::All && self.peek_is(";") {
            return Err(Error::at(self.line(), format!("the claim's predicate follows the scope: `lemma {name} self: pre all: EXPR;`")));
        }
        self.expect(":")?;
        let expr = quantify(&self.until(&[";"])?)?;
        self.expect(";")?;
        Ok(Invariant { name, expr, when: Vec::new(), by, pre })
    }

    /// The claims after `by`, or `()` for none.
    fn supports(&mut self, claim: &str) -> Result<Vec<String>> {
        let mut out: Vec<String> = Vec::new();
        if self.eat("(") {
            self.expect(")")?;
            return Ok(out);
        }
        loop {
            let line = self.line();
            let name = self.ident()?;
            if name == claim {
                return Err(Error::at(line, format!("the proof of `{claim}` may always use `{claim}` before the step: leave it out, or write `by ()` for nothing else")));
            }
            if out.contains(&name) {
                return Err(Error::at(line, format!("`{name}` stands twice after `by`")));
            }
            out.push(name);
            if !self.eat(",") {
                return Ok(out);
            }
        }
    }

    /// The same behind `[VARIANT, !VARIANT]`, if that stands there.
    fn claim(&mut self) -> Result<Invariant> {
        let line = self.line();
        let mut when: Vec<(String, bool)> = Vec::new();
        if self.eat("[") {
            while !self.eat("]") {
                let wanted = !self.eat("!");
                let variant = self.ident()?;
                if when.iter().any(|(known, _)| *known == variant) {
                    return Err(Error::at(line, format!("`{variant}` stands twice in the brackets of this claim")));
                }
                when.push((variant, wanted));
                if !self.peek_is("]") {
                    self.expect(",")?;
                }
            }
            if when.is_empty() {
                return Err(Error::at(line, "name a variant in the brackets, or leave them out: `invariant [VARIANT] NAME: ..;`"));
            }
        }
        let mut claim = self.named_predicate()?;
        if !when.is_empty() {
            let unless = when.iter().map(|(variant, wanted)| format!("{}{variant} || ", if *wanted { "!" } else { "" })).collect::<String>();
            let mut expr = crate::lexer::lex(&format!("{unless}("))?;
            expr.extend(claim.expr);
            expr.extend(crate::lexer::lex(")")?);
            let line = expr.iter().map(|t| t.line).max().unwrap_or(line);
            expr.iter_mut().filter(|t| t.line <= 1).for_each(|t| t.line = line);
            claim = Invariant { name: claim.name, expr, when, by: claim.by, pre: claim.pre };
        }
        Ok(claim)
    }

    /// `NAME: W overtaken by E at most Y until D;`, if the property is one; otherwise nothing is taken.
    fn overtake(&mut self) -> Result<Option<Overtake>> {
        let start = self.at;
        let line = self.line();
        let Some(name) = self.tokens.get(self.at).filter(|t| t.is_ident()).map(|t| t.text.clone()) else { return Ok(None) };
        if !self.tokens.get(self.at + 1).is_some_and(|t| t.is(":")) {
            return Ok(None);
        }
        let end = (self.at..self.tokens.len()).find(|&k| self.tokens[k].is(";")).unwrap_or(self.tokens.len());
        let body: Tokens = self.tokens[self.at + 2..end].to_vec();
        let mut depth = 0;
        let mut words = Vec::new();
        for (k, t) in body.iter().enumerate() {
            if t.kind == Kind::Punct {
                depth += i32::from(["(", "[", "{"].iter().any(|c| t.is(c))) - i32::from([")", "]", "}"].iter().any(|c| t.is(c)));
            }
            let next = |w: &str| body.get(k + 1).is_some_and(|n| n.is(w));
            if depth == 0 && (t.is("overtaken") && next("by") || t.is("at") && next("most") || t.is("until")) {
                words.push(k);
            }
        }
        let Some(&first) = words.first().filter(|&&k| body[k].is("overtaken")) else { return Ok(None) };
        let shape = || Error::at(line, format!("property `{name}`: a bypass bound is `W overtaken by E at most Y until D;`"));
        let [over, most, until] = words[..] else { return Err(shape()) };
        if over != first || !body[most].is("at") || !body[until].is("until") {
            return Err(shape());
        }
        let (waits, by, bound, done) = (&body[..over], &body[over + 2..most], &body[most + 2..until], &body[until + 1..]);
        if [waits, by, bound, done].iter().any(|part| part.is_empty()) {
            return Err(shape());
        }
        self.at = start + 2 + body.len();
        self.expect(";")?;
        Ok(Some(Overtake { name, waits: quantify(waits)?, by: quantify(by)?, most: bound.to_vec(), until: quantify(done)?, line }))
    }

    fn property(&mut self) -> Result<Property> {
        let name = self.ident()?;
        if self.peek_is("[") {
            return Err(Error::at(
                self.line(),
                format!("`property` indexes with `for`, not brackets: write `property {name} for i in 0..N: ...;`"),
            ));
        }
        let mut forall = None;
        if self.eat("for") {
            let var = self.ident()?;
            self.expect("in")?;
            let domain = self.until(&[":"])?;
            forall = Some((var, domain));
        }
        self.expect(":")?;
        let line = self.line();
        let mut body = self.until(&[";"])?;
        self.expect(";")?;
        let decreases = measure(&mut body).iter().map(|e| quantify(e)).collect::<Result<Vec<_>>>()?;
        if decreases.iter().any(Vec::is_empty) {
            return Err(Error::at(line, format!("property `{name}`: `decreases` takes a list of expressions, `decreases E1, E2;`")));
        }
        let steps = bound(&mut body);
        let starts = |a: &str, b: &str| body.first().is_some_and(|t| t.is(a)) && body.get(1).is_some_and(|t| t.is(b));
        let formula = if starts("always", "eventually") {
            Temporal::AlwaysEventually { p: quantify(&body[2..])? }
        } else if starts("eventually", "always") {
            Temporal::EventuallyAlways { p: quantify(&body[2..])? }
        } else if body.first().is_some_and(|t| t.is("eventually")) {
            Temporal::Eventually { p: quantify(&body[1..])? }
        } else {
            if body.iter().any(|t| t.is("~")) {
                return Err(Error::at(line, "v2's `P ~> Q` is `P leads_to Q` in v3"));
            }
            let sides = split_top(&body, "leads_to");
            if sides.len() != 2 || sides.iter().any(|s| s.is_empty()) {
                return Err(Error::at(
                    line,
                    format!("property `{name}` must be `P leads_to Q`, `always eventually P`, `eventually always P` or `eventually P`"),
                ));
            }
            Temporal::LeadsTo { p: quantify(&sides[0])?, q: quantify(&sides[1])? }
        };
        let formula = match steps {
            Some(_) if matches!(formula, Temporal::EventuallyAlways { .. }) => {
                return Err(Error::at(line, format!("property `{name}`: `eventually always P` has no `within`, as it promises no one state")));
            }
            Some(mut ticks) if ticks.last().is_some_and(|t| t.is("ticks")) && ticks.len() > 1 => {
                ticks.pop();
                Temporal::WithinTicks { formula: Box::new(formula), ticks }
            }
            Some(steps) => Temporal::Within { formula: Box::new(formula), steps },
            None => formula,
        };
        if !decreases.is_empty() && !matches!(formula, Temporal::LeadsTo { .. } | Temporal::AlwaysEventually { .. } | Temporal::Eventually { .. } | Temporal::WithinTicks { .. }) {
            return Err(Error::at(line, format!("property `{name}`: `decreases` measures what is left before an answer, so it goes with `leads_to` or `eventually`, without `within` steps")));
        }
        Ok(Property { name, forall, formula, decreases })
    }

    fn fair_item(&mut self, line: u32) -> Result<FairItem> {
        let strength = if self.bump().is("strong") { Fairness::Strong } else { Fairness::Weak };
        let proc = self.ident()?;
        let member = if self.peek_is("[") {
            let mut inner = self.balanced()?;
            inner.remove(0);
            inner.pop();
            Some(inner)
        } else {
            None
        };
        if self.peek_is(".") {
            return Err(Error::at(
                line,
                "fairness on a label, a `choose` branch or a mailbox action is not supported yet: name a proc set or a member",
            ));
        }
        self.expect(";")?;
        Ok(FairItem { strength, proc, member, line })
    }

    fn var(&mut self) -> Result<Var> {
        let (name, ty, init) = self.declaration()?;
        Ok(Var { name, ty, init })
    }

    fn spec(&mut self, line: u32) -> Result<Spec> {
        let name = self.ident()?;
        self.expect("{")?;
        let mut spec = Spec { name, vars: Vec::new(), actions: Vec::new(), invariants: Vec::new(), lemmas: Vec::new(), properties: Vec::new(), covers: Vec::new(), normal: None, line };
        let mut storage = storage::Storage::default();
        let mut faults = faults::Faults::default();
        let mut network = network::Network::default();
        while !self.eat("}") {
            let at = self.line();
            match self.peek_text().as_str() {
                "durable" | "volatile" => {
                    let durable = self.bump().is("durable");
                    let var = self.var()?;
                    storage.word(&var, durable, at)?;
                    spec.vars.push(var);
                }
                "crash" => {
                    self.bump();
                    self.expect("epochs")?;
                    storage.limit(&self.until(&[";"])?, at)?;
                    self.expect(";")?;
                }
                "fsync" => {
                    self.bump();
                    self.expect("failures")?;
                    storage.failures(&self.until(&[";"])?, at)?;
                    self.expect(";")?;
                }
                "recovery" => {
                    self.bump();
                    let mut stages = Vec::new();
                    if self.peek_is("{") && self.peek_at_is(1, "step") && self.peek_at_is(2, "{") {
                        self.expect("{")?;
                        while !self.eat("}") {
                            let line = self.line();
                            self.expect("step")?;
                            stages.push((self.braced()?, line));
                        }
                    } else {
                        stages.push((self.braced()?, at));
                    }
                    storage.recover(stages, at)?;
                }
                "fault" => {
                    self.bump();
                    faults.parse(&self.tokens, &mut self.at, at)?;
                }
                "network" => {
                    self.bump();
                    network.parse(&self.tokens, &mut self.at, at)?;
                }
                "mailbox" => {
                    self.bump();
                    self.deprecations.push(Deprecation {
                        line: at,
                        old: "mailbox".into(),
                        replacement: "network".into(),
                        message: "`mailbox` inside a `spec` is deprecated (it collides with `proc ... mailbox<M>`); write `network NAME(msg: Type, peers N, capacity C) ... { .. }`".into(),
                    });
                    network.parse(&self.tokens, &mut self.at, at)?;
                }
                "canonicalize" => {
                    self.bump();
                    let fn_name = self.ident()?;
                    self.expect(";")?;
                    if spec.normal.replace(fn_name).is_some() {
                        return Err(Error::at(at, format!("duplicate `canonicalize` declaration in `spec {}`", spec.name)));
                    }
                }
                "normal" => {
                    self.bump();
                    let fn_name = self.ident()?;
                    self.expect(";")?;
                    self.deprecations.push(Deprecation {
                        line: at,
                        old: "normal".into(),
                        replacement: "canonicalize".into(),
                        message: "`normal FN;` in a spec is deprecated; write `canonicalize FN;`".into(),
                    });
                    if spec.normal.replace(fn_name).is_some() {
                        return Err(Error::at(at, format!("duplicate `canonicalize` declaration in `spec {}`", spec.name)));
                    }
                }
                "var" => {
                    self.bump();
                    spec.vars.push(self.var()?);
                }
                "invariant" => {
                    self.bump();
                    spec.invariants.push(self.claim()?);
                }
                "lemma" => {
                    self.bump();
                    spec.lemmas.push(self.named_predicate()?);
                }
                "cover" if self.tokens.get(self.at + 1).is_some_and(|t| t.is_ident()) => {
                    self.bump();
                    spec.covers.extend(self.cover()?);
                }
                "property" => {
                    self.bump();
                    spec.properties.push(self.property()?);
                }
                "fair" | "action" => {
                    let fair = if self.eat("fair") {
                        Some(if self.eat("strong") { Fairness::Strong } else { Fairness::Weak })
                    } else {
                        None
                    };
                    self.expect("action")?;
                    let name = self.ident()?;
                    self.expect("(")?;
                    let mut params = Vec::new();
                    let mut types = Vec::new();
                    while !self.eat(")") {
                        let param = self.ident()?;
                        types.push(if self.eat(":") { Some(self.until(&["in"])?) } else { None });
                        self.expect("in")?;
                        params.push((param, self.until(&[",", ")"])?));
                        self.eat(",");
                    }
                    let guard = if self.eat("when") {
                        let mut guard = self.until(&["{", "split"])?;
                        while self.peek_is("split") && !self.peek_at_is(1, "on") {
                            guard.push(self.bump());
                            guard.extend(self.until(&["{", "split"])?);
                        }
                        Some(quantify(&guard)?)
                    } else {
                        None
                    };
                    let mut split = Vec::new();
                    if self.peek_is("split") && self.peek_at_is(1, "on") {
                        self.bump();
                        self.bump();
                        loop {
                            let on = self.until(&["in"])?;
                            self.expect("in")?;
                            split.push((on, self.until(&[",", "{"])?));
                            if !self.eat(",") {
                                break;
                            }
                        }
                    }
                    let body = crate::sugar::schedule::lower(self.braced()?)?;
                    spec.actions.push(Action { name, fair, params, types, guard, split, body, line: at });
                }
                other => {
                    return Err(Error::at(at, format!("expected `var`, `action`, `invariant`, `lemma` or `property` in a spec, found `{other}`")))
                }
            }
        }
        storage.lower(&mut spec)?;
        faults.lower(&mut spec, &mut self.deprecations)?;
        network.lower(&mut spec, &mut self.deprecations)?;
        if spec.actions.is_empty() {
            return Err(Error::at(line, format!("spec `{}` has no actions", spec.name)));
        }
        Ok(spec)
    }

    fn abstraction(&mut self, line: u32) -> Result<Abstraction> {
        let spec = self.ident()?;
        self.expect("(")?;
        let param = self.ident()?;
        self.expect(":")?;
        let input_ty = self.until(&[")"])?;
        if input_ty.is_empty() {
            return Err(Error::at(line, "expected a type in `project SPEC(param: Type) { .. }`"));
        }
        self.expect(")")?;
        self.expect("{")?;
        let mut fields = Vec::new();
        while !self.eat("}") {
            let field = self.ident()?;
            self.expect(":")?;
            fields.push((field, self.until(&[",", "}"])?));
            self.eat(",");
        }
        Ok(Abstraction { spec, param, input_ty, fields, line })
    }

    fn refines(&mut self, line: u32) -> Result<Refines> {
        let spec = self.ident()?;
        let from = if self.eat("from") { Some(self.ident()?) } else { None };
        self.expect("{")?;
        let mut fields = Vec::new();
        while !self.eat("}") {
            let field = self.ident()?;
            self.expect(":")?;
            fields.push((field, quantify(&self.until(&[",", "}"])?)?));
            self.eat(",");
        }
        Ok(Refines { spec, from, fields, line, linearizable: Vec::new() })
    }

    fn monitor(&mut self, line: u32) -> Result<Monitor> {
        let name = self.ident()?;
        self.expect("observes")?;
        let observes = self.until(&["{"])?;
        self.expect("{")?;
        let mut monitor = Monitor { name, observes, vars: Vec::new(), start: 0, states: Vec::new(), line };
        let mut start = None;
        while !self.eat("}") {
            let at = self.line();
            if self.eat("var") {
                monitor.vars.push(self.var()?);
                continue;
            }
            if self.eat("start") {
                if start.is_some() {
                    return Err(Error::at(at, "a monitor has at most one `start state`"));
                }
                start = Some(monitor.states.len());
            }
            let hot = self.eat("hot");
            self.expect("state")?;
            let state = self.ident()?;
            self.expect("{")?;
            let mut handlers = Vec::new();
            while !self.eat("}") {
                self.expect("on")?;
                let pattern = self.until(&["if", "=>"])?;
                let guard = if self.eat("if") { Some(self.until(&["=>"])?) } else { None };
                self.expect("=>")?;
                let body = self.braced()?;
                self.eat(",");
                handlers.push(Handler { pattern, guard, body });
            }
            monitor.states.push(MonitorState { name: state, hot, handlers });
        }
        if monitor.states.is_empty() {
            return Err(Error::at(line, format!("monitor `{}` has no states", monitor.name)));
        }
        monitor.start = start.unwrap_or(0);
        let names: Vec<String> = monitor.states.iter().map(|s| s.name.clone()).collect();
        let state_enum = format!("__{}State", monitor.name);
        for state in &mut monitor.states {
            for handler in &mut state.handlers {
                handler.body = monitor_gotos(&handler.body, &names, &state_enum)?;
            }
        }
        Ok(monitor)
    }

    fn model_config(&mut self, line: u32) -> Result<ModelConfig> {
        let name = if self.peek_is("{") { None } else { Some(self.ident()?) };
        self.expect("{")?;
        let mut values = Vec::new();
        let mut constraints = Vec::new();
        while !self.eat("}") {
            if self.eat("constraint") {
                constraints.push(quantify(&self.until(&[";"])?)?);
                self.expect(";")?;
                continue;
            }
            let param = self.ident()?;
            self.expect("=")?;
            values.push((param, self.until(&[";"])?));
            self.expect(";")?;
        }
        Ok(ModelConfig { name, values, constraints, line })
    }

    fn acceptance(&mut self, line: u32) -> Result<Acceptance> {
        let claim = self.ident()?;
        self.expect(":")?;
        let at = self.line();
        let text = self.tokens.get(self.at).filter(|t| t.kind == Kind::Literal).and_then(|t| crate::cargo::unquote(&t.text));
        let reason = text.filter(|r| !r.trim().is_empty()).ok_or_else(|| {
            Error::at(at, format!("say why the gap is acceptable, in quotes and without escapes: `accept {claim}: \"REASON\";`"))
        })?;
        self.bump();
        self.expect(";")?;
        Ok(Acceptance { claim, reason, line })
    }

    fn expectation(&mut self, attrs: &[Token], line: u32) -> Result<Expectation> {
        let mut slow = false;
        let mut local_verdict = None;
        for tokens in attribute_groups(attrs) {
            let mut attr = Parser { tokens, at: 2, ..Parser::default() };
            let at = attr.line();
            match attr.ident()?.as_str() {
                "slow" if slow => return Err(Error::at(at, "duplicate `#[slow]`")),
                "slow" => slow = true,
                "expect_local" => {
                    if local_verdict.is_some() {
                        return Err(Error::at(at, "duplicate `#[expect_local(...)]`"));
                    }
                    attr.expect("(")?;
                    // Rattle's attribute grammar requires a nested argument
                    // for the name, unlike the two words after the arrow.
                    local_verdict = Some(if attr.eat("violates") {
                        if !attr.eat("(") {
                            return Err(Error::at(at, "name a rule with `#[expect_local(violates(NAME))]`"));
                        }
                        let names = attr.violated()?;
                        attr.expect(")")?;
                        Verdict::Violates(names)
                    } else {
                        attr.verdict()?
                    });
                    attr.expect(")")?;
                }
                other => return Err(Error::at(at, format!(
                    "unknown attribute `{other}` on `expect`. Use `#[slow]` or `#[expect_local(VERDICT)]`"
                ))),
            }
            attr.expect("]")?;
            if !attr.done() {
                return Err(Error::at(at, "unexpected tokens after expectation attribute"));
            }
        }
        self.expect("[")?;
        let mut variants = Vec::new();
        while !self.eat("]") {
            variants.push(self.ident()?);
            self.eat(",");
        }
        let model = if self.eat("model") { Some(self.ident()?) } else { None };
        let mut spec: Option<String> = if self.eat("spec") { Some(self.ident()?) } else { None };
        self.expect("=>")?;
        let verdict = self.verdict()?;
        self.expect(";")?;
        // `Spec.claim` names a claim of a spec; the verdict keeps the claim's own name.
        let mut bare = |name: &mut String| -> Result<()> {
            if let Some((qualifier, claim)) = name.split_once('.') {
                if spec.as_deref().is_some_and(|s| s != qualifier) {
                    return Err(Error::at(line, format!("this `expect` names claims of two specs, `{}` and `{qualifier}`: write one `expect` for each", spec.as_deref().unwrap_or(""))));
                }
                spec = Some(qualifier.to_owned());
                *name = claim.to_owned();
            }
            Ok(())
        };
        let mut verdict = verdict;
        match &mut verdict {
            Verdict::Violates(names) => names.iter_mut().try_for_each(&mut bare)?,
            Verdict::Proved { claim, .. } | Verdict::Unproved(claim) => bare(claim)?,
            _ => {}
        }
        Ok(Expectation { variants, model, spec, verdict, local_verdict, slow, line })
    }

    /// The claims after `violates`.
    fn violated(&mut self) -> Result<Vec<String>> {
        let mut claims: Vec<String> = Vec::new();
        loop {
            let line = self.line();
            let claim = self.claim_name()?;
            if matches!(claim.as_str(), "assertion" | "overflow" | "deadlock" | "leak" | "barrier") {
                return Err(Error::at(line, format!("`{claim}` is a verdict of its own: write `=> {claim}`. `violates` takes the name of a claim")));
            }
            if claims.contains(&claim) {
                return Err(Error::at(line, format!("`{claim}` is named twice in this `violates`")));
            }
            claims.push(claim);
            if !self.eat(",") {
                return Ok(claims);
            }
        }
    }

    /// A claim in a verdict: `NAME`, or `SPEC.NAME` for a claim of a spec.
    fn claim_name(&mut self) -> Result<String> {
        let name = self.ident()?;
        if self.eat(".") {
            return Ok(format!("{name}.{}", self.ident()?));
        }
        Ok(name)
    }

    fn verdict(&mut self) -> Result<Verdict> {
        let line = self.line();
        Ok(match self.ident()?.as_str() {
            "pass" => Verdict::Pass,
            "violates" => Verdict::Violates(self.violated()?),
            "assertion" => Verdict::Assertion,
            "overflow" => Verdict::Overflow,
            "deadlock" => Verdict::Deadlock,
            "leak" => Verdict::Leak,
            "barrier" => Verdict::Barrier,
            "unproved" => Verdict::Unproved(self.claim_name()?),
            "proved" => {
                let claim = self.claim_name()?;
                let every_size = self.eat("for");
                if every_size && !(self.eat("every") && self.eat("size")) {
                    return Err(Error::at(line, format!("after `proved {claim} for` comes `every size`")));
                }
                let mut given = Vec::new();
                if self.eat("given") {
                    given.push(self.ident()?);
                    while self.eat(",") {
                        given.push(self.ident()?);
                    }
                }
                Verdict::Proved { claim, every_size, given }
            }
            "panic" => {
                return Err(Error::at(
                    line,
                    "in `expect` verdicts, panics and failed assertions are written `assertion`: write `=> assertion;`",
                ))
            }
            "race" => {
                return Err(Error::at(
                    line,
                    "`race` needs an `unsafe` cell of non-atomic data, which Danger does not have: its shared state is atomics and locks",
                ))
            }
            other => {
                return Err(Error::at(line, format!("unknown verdict `{other}`: expected pass, violates NAME, assertion, overflow, deadlock, leak, barrier, proved CLAIM or unproved CLAIM")))
            }
        })
    }

    fn block(&mut self) -> Result<Vec<Stmt>> {
        self.expect("{")?;
        let mut stmts = Vec::new();
        while !self.peek_is("}") {
            if self.done() {
                return Err(Error::at(self.line(), "unclosed block"));
            }
            stmts.extend(self.stmt()?);
        }
        self.expect("}")?;
        Ok(stmts)
    }

    /// A loop head: everything up to the body's `{` or a loop clause (`invariant {` or `measure {`).
    fn loop_head(&mut self) -> Result<Tokens> {
        let line = self.line();
        let mut out = Vec::new();
        let mut depth = 0i32;
        loop {
            let Some(t) = self.peek() else { return Err(Error::at(line, "unterminated loop head")) };
            let clause = (t.is("invariant") || t.is("measure")) && self.peek_at_is(1, "{");
            if depth == 0 && (t.is("{") || clause) {
                return Ok(out);
            }
            if t.kind == Kind::Punct {
                match t.text.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    _ => {}
                }
            }
            out.push(self.bump());
        }
    }

    /// `invariant { P }` is checked at the start of every iteration, and `measure { N }` must
    /// stay non-negative and strictly decrease from one iteration to the next; both in the model
    /// only. Returns the statements that go before the loop.
    fn loop_clauses(&mut self, body: &mut Vec<Stmt>) -> Result<Vec<Stmt>> {
        let clauses = self.clauses(&["invariant", "measure"])?;
        let mut before = Vec::new();
        let mut checks = Vec::new();
        for clause in clauses {
            let expr = clause_expr(&clause.body, &mut Vec::new())?;
            if clause.word == "invariant" {
                checks.push(aux_assert(&expr, &format!("the loop invariant at line {} fails", clause.line), clause.line));
                continue;
            }
            self.fresh += 1;
            let last = format!("__dg_measure_{}", self.fresh);
            before.push(stmt(
                clause.line,
                "measure",
                StmtKind::Let { name: last.clone(), ty: Some(toks("Option<i128>", clause.line)), mutable: true, aux: true, rhs: Rhs::Expr(toks("None", clause.line)) },
            ));
            let mut code = toks("let __dg_now: i128 = (", clause.line);
            code.extend(expr);
            code.extend(toks(
                &format!(
                    ") as i128; assert!(__dg_now >= 0, \"the loop measure at line {0} is negative\"); \
                     if let Some(__dg_before) = {last} {{ assert!(__dg_now < __dg_before, \"the loop measure at line {0} did not decrease\"); }} \
                     {last} = Some(__dg_now);",
                    clause.line
                ),
                clause.line,
            ));
            checks.push(stmt(clause.line, "measure", StmtKind::Aux(code)));
        }
        checks.append(body);
        *body = checks;
        Ok(before)
    }

    fn stmt(&mut self) -> Result<Vec<Stmt>> {
        let line = self.line();
        let start = self.at;
        let mut stmts = self.stmt_kinds()?;
        let source = pretty(&self.tokens[start..self.at.min(start + 24)]);
        for s in &mut stmts {
            if s.source.is_empty() {
                s.source = source.clone();
            }
            if s.line == 0 {
                s.line = line;
            }
        }
        Ok(stmts)
    }

    fn one(&self, kind: StmtKind) -> Result<Vec<Stmt>> {
        Ok(vec![stmt(0, "", kind)])
    }

    fn acts_at(&self, tokens: &[Token], i: usize) -> bool {
        starts_op(tokens, i) || self.functions.call_at(tokens, i)
    }

    /// A statement, and after a loop that an inlined function returns from, the `break` that
    /// carries the return outward.
    fn stmt_kinds(&mut self) -> Result<Vec<Stmt>> {
        let (line, looped) = (self.line(), matches!(self.peek_text().as_str(), "loop" | "while" | "for"));
        let before = self.inline.as_ref().map_or(0, |i| i.early);
        let mut stmts = self.stmt_kind()?;
        if let Some(inline) = self.inline.as_ref().filter(|i| looped && i.early > before) {
            let cond = toks(&format!("{}.is_some()", inline.ret), line);
            stmts.push(stmt(line, "return", StmtKind::If { cond, then: vec![stmt(line, "return", StmtKind::Break)], otherwise: None }));
        }
        Ok(stmts)
    }

    /// `return VALUE;` in an inlined function: note the value, and leave the loop around it.
    fn early_return(&mut self, value: Tokens, line: u32) -> Vec<Stmt> {
        self.inline.as_mut().expect("inside a function").early += 1;
        vec![tail(value, line), stmt(line, "return", StmtKind::Break)]
    }

    fn stmt_kind(&mut self) -> Result<Vec<Stmt>> {
        let line = self.line();
        let word = self.peek_text();
        let next = self.tokens.get(self.at + 1).map(|t| t.text.clone()).unwrap_or_default();
        if self.peek_is("{") {
            let body = self.block()?;
            return self.one(StmtKind::Block(body));
        }
        match word.as_str() {
            "let" => self.let_stmt(line),
            "aux" if next == "let" => {
                self.bump();
                self.bump();
                let mutable = self.eat("mut");
                let name = self.ident()?;
                let ty = if self.eat(":") { Some(self.until(&["="])?) } else { None };
                self.expect("=")?;
                let expr = self.until(&[";"])?;
                self.expect(";")?;
                let expr = self.hoister(line).forbid(&expr, "`aux` code")?;
                self.one(StmtKind::Let { name, ty, mutable, aux: true, rhs: Rhs::Expr(expr) })
            }
            "aux" if next == "{" => {
                self.bump();
                let code = self.braced()?;
                let code = self.hoister(line).forbid(&code, "`aux` code")?;
                self.one(StmtKind::Aux(code))
            }
            "ghost" if next == "{" || next == "let" => Err(Error::at(line, format!("v2's `ghost {next}` is `aux {next}` in v3"))),
            // `acquire POOL [(UNITS)] { .. }`: hold units of a `Semaphore` for the block (src/discipline.rs).
            "acquire" if self.tokens.get(self.at + 1).is_some_and(Token::is_ident) && self.tokens.get(self.at + 2).is_some_and(|t| t.is("{") || t.is("(")) => {
                self.bump();
                let pool = self.ident()?;
                let units = if self.peek_is("(") {
                    let inner = self.balanced()?;
                    self.hoister(line).forbid(&inner[1..inner.len() - 1], "the units of an `acquire`")?
                } else {
                    toks("1", line)
                };
                // A timed acquire took the units already (src/parser/host.rs); a semaphore that one
                // waits on wakes it at every release.
                let taken = if self.eat("__dg_taken") { Some(self.ident()?) } else { None };
                let hook = format!("__host_released_{pool}");
                let hook = self.names.contains(&hook).then_some(hook);
                let body = self.block()?;
                self.fresh += 1;
                crate::discipline::acquire(&pool, units, body, self.fresh, line, taken.as_deref(), hook.as_deref())
            }
            "lock" if self.tokens.get(self.at + 1).is_some_and(Token::is_ident) => {
                self.bump();
                let guard = self.ident()?;
                if !self.eat("=") {
                    return Err(Error::at(line, format!("v3 names the guard: `lock g = {guard} {{ .. }}`")));
                }
                let lock = self.ident()?;
                let mut before = Vec::new();
                let index = if self.peek_is("[") {
                    let inner = self.balanced()?;
                    let (temps, value) = self.hoister(line).hoist(&inner[1..inner.len() - 1])?;
                    before = temps;
                    let at = self.lock_index(&guard);
                    let mut cast = toks("(", line);
                    cast.extend(value);
                    cast.extend(toks(") as usize", line));
                    let kind = StmtKind::Let { name: at.clone(), ty: Some(toks("usize", line)), mutable: false, aux: false, rhs: Rhs::Expr(cast) };
                    before.push(stmt(line, "", kind));
                    Some(toks(&at, line))
                } else {
                    None
                };
                let until = if self.eat("until") {
                    let cond = self.until(&["{"])?;
                    if cond.first().is_some_and(|t| t.is("|") || t.is("||")) {
                        return Err(Error::at(
                            line,
                            format!(
                                "`lock {guard} = {lock} until ...` takes a boolean expression using `{guard}`, not a closure (drop `|{guard}|`, e.g. `lock {guard} = {lock} until {guard}.len() > 0 {{ .. }}`)"
                            ),
                        ));
                    }
                    Some(self.hoister(line).forbid(&cond, "a `lock .. until` condition")?)
                } else {
                    None
                };
                let body = self.block()?;
                before.push(stmt(0, "", StmtKind::Lock { guard, lock, index, until, body }));
                Ok(before)
            }
            "send" if next == "to" => {
                self.bump();
                self.bump();
                let target = self.until(&[":"])?;
                self.expect(":")?;
                let message = self.until(&[";"])?;
                self.expect(";")?;
                if target.is_empty() || message.is_empty() {
                    return Err(Error::at(line, "`send to TARGET: MESSAGE;`"));
                }
                let mut hoister = self.hoister(line);
                let (mut temps, target) = hoister.hoist(&target)?;
                let (more, message) = hoister.hoist(&message)?;
                temps.extend(more);
                temps.push(stmt(0, "", StmtKind::Send { target, message, when: crate::ast::Sending::Joined }));
                Ok(temps)
            }
            "send" if self.tokens.get(self.at + 1).is_some_and(|t| t.kind != Kind::Punct || t.is("(")) => {
                Err(Error::at(line, "v2's `send MESSAGE to TARGET;` is `send to TARGET: MESSAGE;` in v3"))
            }
            "receive" if next == "{" => {
                self.bump();
                self.bump();
                let (arms, defers, timeout) = self.arms(false, &[], "receive")?;
                self.fresh += 1;
                self.one(StmtKind::Receive { id: self.fresh, arms, defers, timeout })
            }
            "choose" if next == "{" => self.choose_branches(line),
            "announce" if next != "(" => Err(Error::at(line, "v2's `announce E;` is `announce(E)` in v3, called from `aux` code")),
            "assert" if next != "!" => Err(Error::at(line, "v2's `assert e;` is `assert!(e);` in v3")),
            "goto" if self.machine_states.is_some() => {
                self.bump();
                let target = self.ident()?;
                self.expect(";")?;
                if !self.peek_is("}") {
                    return Err(Error::at(line, format!("`goto {target};` must be the last statement of its block")));
                }
                self.one(StmtKind::Goto(target))
            }
            "label" if self.tokens.get(self.at + 1).is_some_and(Token::is_ident) => {
                self.bump();
                let name = self.ident()?;
                self.expect(";")?;
                self.one(StmtKind::Label(name))
            }
            "start" if self.tokens.get(self.at + 1).is_some_and(Token::is_ident) => {
                self.bump();
                let proc = self.ident()?;
                let member = if self.peek_is("[") {
                    let mut inner = self.balanced()?;
                    inner.remove(0);
                    inner.pop();
                    Some(self.hoister(line).forbid(&inner, "the member of a `start`")?)
                } else {
                    None
                };
                self.expect(";")?;
                self.one(StmtKind::Start { proc, member })
            }
            "fence" if next == ";" => {
                self.bump();
                self.bump();
                self.one(StmtKind::OpStmt(Op::Fence { order: Ordering::SeqCst, scope: None }))
            }
            "fence" if next == "@" => {
                self.bump();
                self.bump();
                let word = self.ident()?;
                let (order, scope) = if let Some(order) = Ordering::parse(&word) {
                    if order == Ordering::Relaxed {
                        return Err(Error::at(
                            line,
                            "a `fence` cannot be `@relaxed`: write `@acquire`, `@release`, `@acqrel`, or `@seqcst`",
                        ));
                    }
                    let scope = if self.eat(".") {
                        let sc = self.ident()?;
                        Some(MemScope::parse(&sc).ok_or_else(|| {
                            Error::at(
                                line,
                                format!("`.{sc}` is not a memory scope: write cta, workgroup, queue_family, gpu, device or sys"),
                            )
                        })?)
                    } else {
                        None
                    };
                    (order, scope)
                } else if let Some(scope) = MemScope::parse(&word) {
                    self.deprecations.push(Deprecation {
                        line,
                        old: format!("fence @{word};"),
                        replacement: format!("fence@seqcst.{word};"),
                        message: format!("`fence @{word};` is deprecated (atomics put ordering after `@`); write `fence@seqcst.{word};`"),
                    });
                    (Ordering::SeqCst, Some(scope))
                } else {
                    return Err(Error::at(
                        line,
                        format!("`fence@{word}`: expected an ordering (`acquire`, `release`, `acqrel`, `seqcst`), optionally followed by `.scope` (`cta`, `workgroup`, `queue_family`, `gpu`, `device`, `sys`)"),
                    ));
                };
                self.expect(";")?;
                self.one(StmtKind::OpStmt(Op::Fence { order, scope }))
            }
            "if" => {
                self.bump();
                let cond = self.until(&["{"])?;
                let (mut temps, cond) = self.hoister(line).hoist(&cond)?;
                let then = self.block()?;
                let otherwise = if self.eat("else") {
                    if self.peek_is("if") {
                        Some(self.stmt()?)
                    } else {
                        Some(self.block()?)
                    }
                } else {
                    None
                };
                let lowered = then.iter().chain(otherwise.iter().flatten()).any(Stmt::needs_lowering);
                let kind = if cond.first().is_some_and(|t| t.is("let")) && lowered {
                    let (pattern, scrutinee) = let_condition(&cond, line)?;
                    self.matched(scrutinee, vec![(pattern, then), (toks("_", line), otherwise.unwrap_or_default())])
                } else {
                    StmtKind::If { cond, then, otherwise }
                };
                temps.push(stmt(0, "", kind));
                Ok(temps)
            }
            "while" => {
                self.bump();
                let cond = self.loop_head()?;
                let (temps, cond) = self.hoister(line).hoist(&cond)?;
                let mut pending = Vec::new();
                let before = self.loop_clauses(&mut pending)?;
                let mut body = self.block()?;
                let mut checks_then_body = pending;
                checks_then_body.append(&mut body);
                let mut out = before;
                let binds = cond.first().is_some_and(|t| t.is("let"));
                if binds && (!temps.is_empty() || checks_then_body.iter().any(Stmt::needs_lowering)) {
                    let (pattern, scrutinee) = let_condition(&cond, line)?;
                    let leave = vec![stmt(line, "", StmtKind::Break)];
                    let kind = self.matched(scrutinee, vec![(pattern, checks_then_body), (toks("_", line), leave)]);
                    let mut looped = temps;
                    looped.push(stmt(line, "", kind));
                    out.push(stmt(0, "", StmtKind::Loop { body: looped }));
                } else if temps.is_empty() {
                    out.push(stmt(0, "", StmtKind::While { cond, body: checks_then_body }));
                } else {
                    let mut negated = toks("!(", line);
                    negated.extend(cond);
                    negated.extend(toks(")", line));
                    let mut looped = temps;
                    looped.push(stmt(line, "", StmtKind::If { cond: negated, then: vec![stmt(line, "", StmtKind::Break)], otherwise: None }));
                    looped.extend(checks_then_body);
                    out.push(stmt(0, "", StmtKind::Loop { body: looped }));
                }
                Ok(out)
            }
            "loop" => {
                self.bump();
                let mut pending = Vec::new();
                let mut out = self.loop_clauses(&mut pending)?;
                let mut body = self.block()?;
                pending.append(&mut body);
                out.push(stmt(0, "", StmtKind::Loop { body: pending }));
                Ok(out)
            }
            "for" => {
                self.bump();
                let pattern = self.until(&["in", ":"])?;
                if self.peek_is(":") {
                    return Err(Error::at(line, "v3's `for` takes a pattern, not a type: Danger infers the type from the range"));
                }
                self.expect("in")?;
                let iter = self.loop_head()?;
                let (mut temps, iter) = self.hoister(line).hoist(&iter)?;
                let mut pending = Vec::new();
                temps.extend(self.loop_clauses(&mut pending)?);
                let from = self.at;
                let mut body = self.block()?;
                let written = self.tokens[from..self.at].to_vec();
                pending.append(&mut body);
                let (var, iter, pending) = by_index(render(&pattern), iter, pending, &written, line, from)?;
                temps.push(stmt(0, "", StmtKind::For { var, iter, body: pending }));
                Ok(temps)
            }
            "match" => {
                self.bump();
                let scrutinee = self.until(&["{"])?;
                let (mut temps, scrutinee) = self.hoister(line).hoist(&scrutinee)?;
                self.expect("{")?;
                let mut arms = Vec::new();
                while !self.eat("}") {
                    let pattern = self.until(&["=>"])?;
                    if let Some(t) = pattern.iter().enumerate().find_map(|(i, t)| self.acts_at(&pattern, i).then_some(t)) {
                        return Err(Error::at(t.line, "a `match` guard may not contain an operation: bind its result with `let` before the `match`"));
                    }
                    self.expect("=>")?;
                    let body = if self.peek_is("{") {
                        self.block()?
                    } else {
                        let arm_line = self.line();
                        let expr = self.until(&[",", "}"])?;
                        self.arm_expression(expr, arm_line)?
                    };
                    self.eat(",");
                    arms.push((pattern, body));
                }
                let kind = self.matched(scrutinee, arms);
                temps.push(stmt(0, "", kind));
                Ok(temps)
            }
            TAIL => {
                self.bump();
                let value = self.until(&[";"])?;
                self.expect(";")?;
                let (mut temps, value) = self.hoister(line).hoist(&value)?;
                temps.push(tail(value, line));
                Ok(temps)
            }
            "return" if self.inline.is_some() => {
                self.bump();
                let value = self.until(&[";"])?;
                self.expect(";")?;
                let unit = self.inline.as_ref().is_some_and(|i| i.returns.is_none());
                if unit != value.is_empty() {
                    return Err(Error::at(line, "`return` must carry a value exactly when its function returns one"));
                }
                let (mut temps, value) = self.hoister(line).hoist(&value)?;
                temps.extend(self.early_return(if unit { toks("()", line) } else { value }, line));
                Ok(temps)
            }
            "break" | "continue" | "return" if next == ";" => {
                self.bump();
                self.bump();
                self.one(match word.as_str() {
                    "break" => StmtKind::Break,
                    "continue" => StmtKind::Continue,
                    _ => StmtKind::Return,
                })
            }
            _ => self.expression_stmt(line),
        }
    }

    fn matched(&mut self, scrutinee: Tokens, arms: Vec<(Tokens, Vec<Stmt>)>) -> StmtKind {
        self.fresh += 1;
        StmtKind::Match { id: self.fresh, scrutinee, arms }
    }

    /// A `match` arm without braces: `P => store x = 1,` means `P => { store x = 1; }`.
    fn arm_expression(&mut self, mut expr: Tokens, line: u32) -> Result<Vec<Stmt>> {
        let plain = !(0..expr.len()).any(|i| self.acts_at(&expr, i)) && leaves(&expr).is_none();
        if plain {
            let mut expr = self.hoister(line).forbid(&expr, "a `match` arm without braces")?;
            let source = render(&expr);
            expr.push(Token { kind: Kind::Punct, text: ";".into(), line });
            return Ok(vec![stmt(line, source, StmtKind::Rust(expr))]);
        }
        expr.push(Token { kind: Kind::Punct, text: ";".into(), line });
        self.nested(expr, |p| {
            let mut stmts = Vec::new();
            while !p.done() {
                if !p.eat(";") {
                    stmts.extend(p.stmt()?);
                }
            }
            Ok(stmts)
        })
    }

    /// A name after the guard, which a reader meets in proofs. Locks elsewhere do not change it.
    fn lock_index(&mut self, guard: &str) -> String {
        let first = format!("__at_{guard}");
        let mut name = first.clone();
        let mut nth = 2;
        while !self.lock_indexes.insert(name.clone()) {
            name = format!("{first}_{nth}");
            nth += 1;
        }
        name
    }

    /// Parses `tokens` in place of this parser's own, sharing its fresh names.
    fn nested<T>(&mut self, tokens: Tokens, parse: impl FnOnce(&mut Parser) -> Result<T>) -> Result<T> {
        let outer = (std::mem::replace(&mut self.tokens, tokens), std::mem::replace(&mut self.at, 0));
        let result = parse(self);
        (self.tokens, self.at) = outer;
        result
    }

    fn let_stmt(&mut self, line: u32) -> Result<Vec<Stmt>> {
        let simple = self.tokens.get(self.at + 1).is_some_and(|t| t.is("mut") || t.is_ident())
            && self.tokens.get(self.at + if self.peek_at_is(1, "mut") { 3 } else { 2 }).is_some_and(|t| t.is(":") || t.is("="));
        if !simple {
            return self.expression_stmt(line);
        }
        self.bump();
        let mutable = self.eat("mut");
        let name = self.ident()?;
        let ty = if self.eat(":") { Some(self.until(&["="])?) } else { None };
        self.expect("=")?;
        let expr = self.until(&[";"])?;
        self.expect(";")?;
        let (mut temps, expr) = self.hoister(line).hoist(&expr)?;
        if name == "_" {
            if is_just_last_temp(&temps, &expr) {
                let Some(Stmt { kind: StmtKind::Let { rhs: Rhs::Op(op), .. }, .. }) = temps.pop() else { unreachable!() };
                temps.push(stmt(0, "", StmtKind::OpStmt(op)));
            } else {
                let mut code = toks("let _", line);
                if let Some(ty) = ty {
                    code.extend(toks(":", line));
                    code.extend(ty);
                }
                code.extend(toks("=", line));
                code.extend(expr);
                code.extend(toks(";", line));
                temps.push(stmt(0, "", StmtKind::Rust(code)));
            }
            return Ok(temps);
        }
        if is_just_last_temp(&temps, &expr) {
            let Some(Stmt { kind: StmtKind::Let { rhs, .. }, .. }) = temps.pop() else { unreachable!() };
            temps.push(stmt(0, "", StmtKind::Let { name, ty, mutable, aux: false, rhs }));
        } else {
            temps.push(stmt(0, "", StmtKind::Let { name, ty, mutable, aux: false, rhs: Rhs::Expr(expr) }));
        }
        Ok(temps)
    }

    /// A statement that is an expression: an operation (`store x = 1;`), an assignment from one
    /// (`pos = load head;`), or Rust with operations inside it.
    fn expression_stmt(&mut self, line: u32) -> Result<Vec<Stmt>> {
        let mut tokens = self.until(&[";"])?;
        tokens.push(self.bump());
        let body = &tokens[..tokens.len() - 1];
        let (mut temps, rewritten) = self.hoister(line).hoist(body)?;
        if is_just_last_temp(&temps, &rewritten) {
            let Some(Stmt { kind: StmtKind::Let { rhs: Rhs::Op(op), .. }, .. }) = temps.pop() else { unreachable!() };
            temps.push(stmt(0, "", StmtKind::OpStmt(op)));
            return Ok(temps);
        }
        if render(&rewritten) == "( )" && !temps.is_empty() {
            return Ok(temps);
        }
        let assigns_temp = rewritten.len() == 3 && rewritten[0].is_ident() && rewritten[1].is("=") && is_just_last_temp(&temps, &rewritten[2..]);
        if assigns_temp {
            let Some(Stmt { kind: StmtKind::Let { rhs: Rhs::Op(op), .. }, .. }) = temps.pop() else { unreachable!() };
            temps.push(stmt(0, "", StmtKind::Assign { name: rewritten[0].text.clone(), op }));
            return Ok(temps);
        }
        let mut rust = rewritten;
        rust.push(tokens.last().unwrap().clone());
        temps.push(stmt(0, "", StmtKind::Rust(rust)));
        Ok(temps)
    }

    fn choose_branches(&mut self, line: u32) -> Result<Vec<Stmt>> {
        self.bump();
        self.bump();
        let mut branches: Vec<(String, Vec<Stmt>)> = Vec::new();
        while !self.eat("}") {
            let name = self.ident()?;
            if branches.iter().any(|(n, _)| *n == name) {
                return Err(Error::at(self.line(), format!("`choose` has two branches named `{name}`")));
            }
            self.expect("=>")?;
            branches.push((name, self.block()?));
            self.eat(",");
        }
        if branches.len() < 2 {
            return Err(Error::at(line, "`choose { .. }` needs at least two named branches"));
        }
        self.fresh += 1;
        let var = format!("__dg_choice_{}", self.fresh);
        let names: Vec<String> = branches.iter().map(|(n, _)| n.clone()).collect();
        let mut chain: Option<Vec<Stmt>> = None;
        for (k, (name, body)) in branches.into_iter().enumerate().rev() {
            let cond = if chain.is_none() { "true".to_owned() } else { format!("{var} == {k}") };
            let kind = StmtKind::If { cond: toks(&cond, line), then: body, otherwise: chain.take() };
            chain = Some(vec![stmt(line, format!("choose {name}"), kind)]);
        }
        let pick = stmt(
            line,
            format!("choose {{ {} }}", names.join(", ")),
            StmtKind::Let {
                name: var,
                ty: Some(toks("usize", line)),
                mutable: false,
                aux: false,
                rhs: Rhs::Op(Op::Choose(toks(&format!("0..{}", names.len()), line))),
            },
        );
        let mut body = vec![pick];
        body.extend(chain.unwrap());
        self.one(StmtKind::Block(body))
    }
}

fn tail(value: Tokens, line: u32) -> Stmt {
    let source = pretty(&value);
    stmt(line, source, StmtKind::Let { name: TAIL.into(), ty: None, mutable: false, aux: false, rhs: Rhs::Expr(value) })
}

/// Calls to a function with operations in it from code that no process runs step by step.
fn misplaced_calls(program: &Program, functions: &Functions) -> Vec<Error> {
    let predicates = program.invariants.iter().chain(&program.transitions).chain(&program.lemmas).map(|p| (&p.expr, "a predicate"));
    let items = program.rust_items.iter().filter(|i| !i.inlined).map(|i| (&i.body, "an item other than a function or a process"));
    let direct = program.rust_items.iter().filter(|i| i.keyword != "fn").filter_map(|item| {
        let acts = |i: &usize| starts_op(&item.body, *i) && item.body[i + 1..].iter().find(|t| t.is_ident()).is_some_and(|t| program.shared.iter().any(|s| s.name == t.text));
        let t = &item.body[(0..item.body.len()).find(acts)?];
        Some(Error::at(t.line, format!("`{}` is an operation inside a method or a nested item: write it in a function at the top of the file", t.text)))
    });
    let called = predicates
        .chain(items)
        .filter_map(|(tokens, place)| {
            let t = (0..tokens.len()).find(|i| functions.call_at(tokens, *i)).map(|i| &tokens[i])?;
            Some(Error::at(t.line, format!("`{}` contains an operation, so {place} cannot call it", t.text)))
        });
    direct.chain(called).collect()
}

impl Host for Parser {
    fn fresh(&mut self) -> usize {
        self.fresh += 1;
        self.fresh
    }

    fn call_at(&self, tokens: &[Token], i: usize) -> bool {
        self.functions.call_at(tokens, i)
    }

    fn returns_early(&self) -> bool {
        self.inline.is_some()
    }

    fn call(&mut self, name: &Token, arguments: Vec<Tokens>, line: u32, temps: &mut Vec<Stmt>) -> Result<Option<Tokens>> {
        let functions = Rc::clone(&self.functions);
        let function = functions.get(&name.text).expect("the hoister found the call");
        let refusal = function.refusal.clone().or_else(|| {
            (function.params.len() != arguments.len())
                .then(|| format!("it takes {} arguments and this call passes {}", function.params.len(), arguments.len()))
        });
        if let Some(why) = refusal {
            self.not_inlined.push(cannot_inline(&name.text, line, &why));
            return Ok(None);
        }
        let mut local = BTreeMap::new();
        for n in function.locals() {
            let base = format!("{}_{n}", name.text);
            let new = if self.names.contains(&base) { unused_name(&base, &mut self.names.clone()) } else { base };
            local.insert(n, new);
        }
        let mut before = Vec::new();
        let mut values = Vec::new();
        for argument in &arguments {
            let (more, value) = self.hoister(line).hoist(argument)?;
            if !more.is_empty() {
                for (earlier, param) in values.iter_mut().zip(&function.params) {
                    let held = format!("__dg_op_{}", self.fresh());
                    let value = std::mem::replace(earlier, toks(&held, line));
                    before.push(stmt(line, "", StmtKind::Let { name: held, ty: Some(param.ty.clone()), mutable: false, aux: false, rhs: Rhs::Expr(value) }));
                }
            }
            before.extend(more);
            values.push(value);
        }
        for (param, value) in function.params.iter().zip(values) {
            before.push(stmt(
                line,
                format!("{}({}: ..)", name.text, param.name),
                StmtKind::Let { name: local[&param.name].clone(), ty: Some(param.ty.clone()), mutable: param.mutable, aux: false, rhs: Rhs::Expr(value) },
            ));
        }
        let failed = self.not_inlined.len();
        let ret = format!("__dg_ret_{}", self.fresh());
        let outer = self.inline.replace(Inline { ret: ret.clone(), returns: function.returns.clone(), early: 0 });
        let parsed = mark_tail(&function.body, function.returns.is_some()).map_err(|why| cannot_inline(&name.text, line, &why)).and_then(|body| {
            let body = local.iter().fold(body, |body, (from, to)| rename(&body, from, to));
            self.nested(body, |p| {
                let mut stmts = Vec::new();
                while !p.done() {
                    if !p.eat(";") {
                        stmts.extend(p.stmt()?);
                    }
                }
                Ok(stmts)
            })
        });
        let inline = std::mem::replace(&mut self.inline, outer).expect("set above");
        let mut body = match parsed {
            Ok(body) => body,
            Err(e) => {
                self.not_inlined.insert(failed, e);
                return Ok(None);
            }
        };
        temps.extend(before);
        let is_tail = |s: &Stmt| matches!(&s.kind, StmtKind::Let { name, .. } if name == TAIL);
        let result = format!("__dg_op_{}", self.fresh());
        let tails = {
            let mut n = 0;
            walk(&body, &mut |s| n += usize::from(is_tail(s)));
            n
        };
        if inline.early == 0 && tails == 1 && body.last().is_some_and(is_tail) {
            let Some(Stmt { kind: StmtKind::Let { name, ty, .. }, .. }) = body.last_mut() else { unreachable!() };
            *name = result.clone();
            *ty = function.returns.clone();
            temps.extend(body);
            return Ok(Some(toks(&result, line)));
        }
        if tails == 0 && inline.early == 0 && function.returns.is_none() {
            temps.extend(body);
            return Ok(Some(toks("()", line)));
        }
        walk_mut(&mut body, &mut |s| {
            if let StmtKind::Let { name, rhs: Rhs::Expr(value), .. } = &s.kind {
                if name == TAIL {
                    let mut code = toks(&format!("{ret} = Some("), s.line);
                    code.extend(value.iter().cloned());
                    code.extend(toks(");", s.line));
                    s.kind = StmtKind::Rust(code);
                }
            }
            Ok(())
        })?;
        let returns = function.returns.clone().unwrap_or_else(|| toks("()", line));
        let mut held = toks("Option<", line);
        held.extend(returns.iter().cloned());
        held.extend(toks(">", line));
        temps.push(stmt(line, "", StmtKind::Let { name: ret.clone(), ty: Some(held), mutable: true, aux: false, rhs: Rhs::Expr(toks("None", line)) }));
        if inline.early > 0 {
            body.push(stmt(line, "", StmtKind::Break));
            temps.push(stmt(line, "", StmtKind::Loop { body }));
        } else {
            temps.extend(body);
        }
        if function.returns.is_none() {
            temps.push(stmt(line, "", StmtKind::Rust(toks(&format!("{ret} = None;"), line))));
            return Ok(Some(toks("()", line)));
        }
        let taken = Rhs::Expr(toks(&format!("{ret}.take().unwrap()"), line));
        temps.push(stmt(line, "", StmtKind::Let { name: result.clone(), ty: Some(returns), mutable: false, aux: false, rhs: taken }));
        Ok(Some(toks(&result, line)))
    }

    fn question(&mut self, value: Tokens, line: u32, temps: &mut Vec<Stmt>) -> Result<Tokens> {
        let shape = self.inline.as_ref().and_then(|i| i.returns.as_ref()).map(|t| t[0].text.clone());
        let tried = format!("__dg_try_{}", self.fresh());
        let result = format!("__dg_op_{}", self.fresh());
        let (failed, error, ok) = match shape.as_deref() {
            Some("Result") => ("is_err", format!("Err(From::from({tried}.err().unwrap()))"), format!("{tried}.ok().unwrap()")),
            Some("Option") => ("is_none", "None".to_string(), format!("{tried}.unwrap()")),
            _ => return Err(Error::at(line, "`?` needs its function to return a `Result` or an `Option`")),
        };
        let source = format!("{}?", pretty(&value));
        temps.push(stmt(line, source.clone(), StmtKind::Let { name: tried.clone(), ty: None, mutable: false, aux: false, rhs: Rhs::Expr(value) }));
        let then = self.early_return(toks(&error, line), line);
        temps.push(stmt(line, source.clone(), StmtKind::If { cond: toks(&format!("{tried}.{failed}()"), line), then, otherwise: None }));
        temps.push(stmt(line, source, StmtKind::Let { name: result.clone(), ty: None, mutable: false, aux: false, rhs: Rhs::Expr(toks(&ok, line)) }));
        Ok(toks(&result, line))
    }
}

fn cannot_inline(name: &str, line: u32, why: &str) -> Error {
    Error::at(line, format!("`{name}` contains operations, and this call to it cannot be inlined: {why}. The MIR explorer (--explorer mir) checks the function as it is"))
}

/// The pattern and the value of an `if let` or `while let` condition.
fn let_condition(cond: &[Token], line: u32) -> Result<(Tokens, Tokens)> {
    if split_top(cond, "&&").len() > 1 {
        return Err(Error::at(line, "a `let` condition joined by `&&` may not guard an interleaving point: nest an `if` inside the `if let`"));
    }
    let eq = split_top(cond, "=");
    let [head, value] = &eq[..] else {
        return Err(Error::at(line, "expected `let PATTERN = VALUE`"));
    };
    Ok((head[1..].to_vec(), value.clone()))
}

struct MachineState {
    name: String,
    line: u32,
    id: usize,
    entry: Option<Vec<Stmt>>,
    arms: Vec<ReceiveArm>,
    defers: Vec<Tokens>,
    timeout: Option<Timeout>,
}

/// Replaces a `goto STATE;` with the assignments that make the machine's loop enter `STATE`.
fn resolve_goto(s: &mut Stmt, states: &[String]) -> Result<()> {
    let StmtKind::Goto(target) = &s.kind else { return Ok(()) };
    let Some(k) = states.iter().position(|n| n == target) else {
        return Err(Error::at(s.line, format!("`goto {target}`: this machine has no state `{target}`")));
    };
    s.kind = StmtKind::Block(vec![
        stmt(s.line, s.source.clone(), StmtKind::Rust(toks(&format!("__dg_state = {k};"), s.line))),
        stmt(s.line, s.source.clone(), StmtKind::Rust(toks("__dg_entered = false;", s.line))),
    ]);
    Ok(())
}

#[cfg(test)]
mod return_contracts {
    use crate::ast::StmtKind;

    fn parsed(source: &str) -> crate::ast::Program {
        super::parse(crate::lexer::lex(source).unwrap()).unwrap()
    }

    /// A contract on return is a claim of its own name, over an aux word that each return of the
    /// proc sets when neither the condition nor an `unless` holds there.
    #[test]
    fn a_contract_on_return_is_judged_at_every_return_and_names_a_claim() {
        let program = parsed(
            "shared x: u64 = 0;\nshared failed: bool = false;\n\
             proc p[i in 0..2] ensures wrote on return { x >= 1 } unless { failed } unless { i == 7 } {\n\
             if load failed { return; }\n store x = 1;\n}\n",
        );
        let claim = program.invariants.iter().find(|c| c.name == "wrote").expect("the contract is a claim");
        assert_eq!(crate::lexer::render(&claim.expr), "! __dg_ret_wrote");
        assert!(program.auxes.iter().any(|a| a.name == "__dg_ret_wrote"));
        let mut judges = Vec::new();
        fn find(body: &[crate::ast::Stmt], out: &mut Vec<String>) {
            for s in body {
                if let StmtKind::Aux(t) = &s.kind {
                    out.push(crate::lexer::render(t));
                }
                s.children().into_iter().for_each(|c| find(c, out));
            }
        }
        find(&program.procs[0].body, &mut judges);
        assert_eq!(judges.len(), 2, "one before the `return`, one at the end: {judges:?}");
        assert!(judges.iter().all(|j| j.contains("__dg_ret_wrote |= ! ( ( x >= 1 ) || ( failed ) || ( i == 7 ) )")), "{judges:?}");
    }

    #[test]
    fn two_contracts_on_return_with_one_name_are_refused() {
        let source = "shared x: u64 = 0;\nproc p ensures a on return { x == 1 } { store x = 1; }\nproc q ensures a on return { x == 1 } { store x = 1; }\n";
        let Err(error) = super::parse(crate::lexer::lex(source).unwrap()) else { panic!("a second contract of one name is refused") };
        let error = error.to_string();
        assert!(error.contains("a second `ensures a on return`"), "{error}");
    }
}
