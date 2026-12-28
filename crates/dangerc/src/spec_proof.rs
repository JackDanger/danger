//! A `spec` as a program that `danger prove` reads: its variables are the fields of one locked
//! struct, named after the spec, and each action is a process that, in one step under that lock,
//! picks its parameters and applies the action when its guard holds. A step is then exactly one
//! action, so the induction over the program's steps is the induction over the spec's actions:
//! `init => inv` and `inv(s) && guard_a(s) => inv(a(s))` for every action `a`, with the state
//! symbolic. A step whose guard is false changes nothing, which keeps every invariant.
//!
//! Each piece is written as source and parsed, with its tokens put on the line of the spec item
//! that it comes from, so that what the prover says points into the spec.

use crate::ast::{Action, Program, Spec, Tokens};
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

/// `program` with the spec in place of its processes and claims.
pub(crate) fn lower(program: &Program, spec: &Spec) -> Result<Program, String> {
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
    let mut items: Vec<(u32, String)> = Vec::new();
    let fields: String = spec.vars.iter().map(|v| format!("pub {}: {}, ", v.name, render(&v.ty))).collect();
    let inits: Vec<String> = spec.vars.iter().map(|v| format!("{}: {}", v.name, render(&v.init))).collect();
    let inits = inits.join(", ");
    let derive = if copy { "Clone, Copy, PartialEq, Eq, Hash, Debug" } else { "Clone, PartialEq, Eq, Hash, Debug" };
    items.push((spec.line, format!("#[derive({derive})] struct {ty} {{ {fields}}}")));
    items.push((spec.line, format!("impl Default for {ty} {{ fn default() -> Self {{ {ty} {{ {inits} }} }} }}")));
    items.push((spec.line, format!("shared {n}: Mutex<{ty}> = {ty} {{ {inits} }};")));
    let take = |name: &str| if copy { format!("{STATE}.{name}") } else { format!("{STATE}.{name}.clone()") };
    for a in &spec.actions {
        let mut f = format!("#[allow(unused_mut, unused_variables)] fn spec_{lower}_{}({STATE}: {ty}", a.name);
        for (k, (param, domain)) in a.params.iter().enumerate() {
            write!(f, ", {param}: {}", param_type(program, spec, a, k, domain)).unwrap();
        }
        f.push_str(&format!(") -> {ty} {{ "));
        for v in &spec.vars {
            write!(f, "let mut {}: {} = {}; ", v.name, render(&v.ty), take(&v.name)).unwrap();
        }
        let guard = a.guard.as_ref().map_or_else(|| "true".to_owned(), |g| render(g));
        write!(f, "if {guard} {{ {} }} {ty} {{ {} }} }}", render(&a.body), vars.join(", ")).unwrap();
        items.push((a.line, f));
        let picks: String = a.params.iter().map(|(_, domain)| format!(", choose({})", render(&reading(domain, &vars)))).collect();
        // An empty range of a parameter leaves the action disabled, as the explorer has it.
        let some: Vec<String> = a.params.iter().filter_map(|(_, domain)| nonempty(&reading(domain, &vars))).collect();
        let now = if copy { format!("*{STATE}") } else { format!("(*{STATE}).clone()") };
        let apply = format!("*{STATE} = spec_{lower}_{}({now}{picks});", a.name);
        let apply = if some.is_empty() { apply } else { format!("if {} {{ {apply} }}", some.join(" && ")) };
        items.push((a.line, format!("proc {} {{ loop {{ lock {STATE} = {n} {{ {apply} }} }} }}", a.name)));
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
    let mut tokens: Vec<Token> = Vec::new();
    for (line, text) in &items {
        let lexed = lex(text).map_err(|e| format!("`spec {n}` cannot be written for the prover: {}", e.message))?;
        tokens.extend(lexed.into_iter().map(|t| Token { line: *line, ..t }));
    }
    let made = crate::parser::parse(tokens).map_err(|e| format!("`spec {n}` cannot be written for the prover: line {}: {}", e.line, e.message))?;
    let mut out = program.clone();
    out.procs = made.procs;
    out.shared = made.shared;
    out.invariants = made.invariants;
    out.lemmas = made.lemmas;
    out.rust_items.extend(made.rust_items);
    out.auxes.clear();
    out.transitions.clear();
    out.properties.clear();
    out.fairness.clear();
    out.specs.clear();
    out.refinements.clear();
    out.monitors.clear();
    out.expectations.clear();
    out.contracts.clear();
    out.bindings.clear();
    out.recoveries.clear();
    out.invariant_scopes.clear();
    let names: Vec<&str> = spec.invariants.iter().chain(&spec.lemmas).map(|c| c.name.as_str()).collect();
    out.acceptances.retain(|a| names.contains(&a.claim.as_str()));
    Ok(out)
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
    if text.ends_with('\n') {
        joined.push('\n');
    }
    joined
}

/// The name of the state inside the proof's steps and claims.
const STATE: &str = "spec_state";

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

/// The type of an action's parameter: as written, or the type of what bounds its domain, or `u64`.
fn param_type(program: &Program, spec: &Spec, a: &Action, k: usize, domain: &Tokens) -> String {
    if let Some(Some(ty)) = a.types.get(k) {
        return render(ty);
    }
    if let Some(at) = domain.iter().rposition(|t| t.is("as")) {
        if let Some(t) = domain.get(at + 1) {
            return t.text.clone();
        }
    }
    const SUFFIXES: [&str; 12] = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];
    for t in domain {
        if t.kind == Kind::Literal {
            if let Some(s) = SUFFIXES.iter().find(|s| t.text.ends_with(*s)) {
                return (*s).to_owned();
            }
        }
        if let Some(p) = program.params.iter().find(|p| p.name == t.text) {
            return render(&p.ty);
        }
        if let Some(v) = spec.vars.iter().find(|v| v.name == t.text) {
            let ty = render(&v.ty);
            if SUFFIXES.contains(&ty.as_str()) {
                return ty;
            }
        }
    }
    "u64".to_owned()
}

/// Whether a value of type `ty` is `Copy`: numbers, `bool`, `char`, arrays and tuples of them, and
/// the file's own types that derive `Copy`.
fn copyable(program: &Program, ty: &Tokens) -> bool {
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
