use std::collections::{BTreeMap, BTreeSet, HashSet};

use crate::ast::*;
use crate::diag::{Error, Result};
use crate::lexer::{render, Kind, Token};
use crate::rename::{arm_parts, binders, group_end, leaves, let_pattern, Leaves};
use crate::sugar::split_top;

/// What a `send to` can name: a process set, whether it is indexed, and what its mailbox takes.
pub struct ProcSym {
    pub indexed: bool,
    pub dormant: bool,
    pub message: Option<String>,
}

pub struct Symbols {
    pub procs: BTreeMap<String, ProcSym>,
    /// Each atomic `shared` item: its primitive type and whether it is an array.
    pub atomics: BTreeMap<String, (String, bool)>,
    /// Each `Mutex` `shared` item: the type it protects and its level.
    pub mutexes: BTreeMap<String, (String, Option<u32>)>,
    /// The `Mutex` items that are arrays of locks.
    pub lock_arrays: BTreeSet<String>,
    pub auxes: BTreeMap<String, String>,
    pub params: BTreeMap<String, String>,
    pub consts: BTreeMap<String, String>,
    pub fn_returns: BTreeMap<String, String>,
    /// The `shared` items some operation accesses with an ordering weaker than `seqcst`.
    pub weak: BTreeSet<String>,
    pub havoc: BTreeSet<String>,
    /// Every type some mailbox receives, in the order of first declaration.
    pub message_types: Vec<String>,
}

impl Symbols {
    pub fn weak_orderings(&self) -> bool {
        self.weak.iter().any(|w| !self.havoc.contains(w))
    }
}

pub struct Hoisted {
    pub name: String,
    pub ty: String,
    pub aux: bool,
    pub line: u32,
}

pub struct ProcInfo {
    pub hoisted: Vec<Hoisted>,
    pub aux_locals: BTreeSet<String>,
    pub real_locals: BTreeSet<String>,
    pub linearization_labels: BTreeMap<String, bool>,
}

pub const RESERVED: &[&str] = &["me", "pc"];

/// Analyzes the program and then drops its lemmas, which a search does not judge. So no state of it keeps a
/// local that only a lemma reads.
pub fn analyze_for_search(program: &mut Program) -> Result<(Symbols, Vec<ProcInfo>)> {
    let found = analyze(program)?;
    if std::mem::take(&mut program.lemmas).is_empty() { Ok(found) } else { analyze(program) }
}

pub fn analyze(program: &Program) -> Result<(Symbols, Vec<ProcInfo>)> {
    analyzed(program).map_err(|mut e| {
        if e.message.contains("interleaving point") && crate::moments::placed(program) {
            e.message.push_str(". A `send` is one if a claim, `aux` code or a panic can tell the moment before it from the next step");
        }
        e
    })
}

fn analyzed(program: &Program) -> Result<(Symbols, Vec<ProcInfo>)> {
    let mut symbols = symbols(program)?;
    check_params(program, &symbols)?;
    check_restarts(program)?;
    check_expectations(program)?;
    check_predicates(program)?;
    crate::messages::check(program)?;
    check_fairness(program, &symbols)?;
    check_mailboxes(program, &symbols)?;
    for item in &program.rust_items {
        if item.keyword == "fn" && item.name.as_deref() == Some("main") {
            let line = item.body.first().map_or(1, |t| t.line);
            return Err(Error::at(
                line,
                "a `.dg` model cannot define `fn main()` (the checker generates its own entry point): declare concurrent processes with `proc name { .. }` and shared state with `shared x: T = ..;`",
            ));
        }
    }
    for proc in &program.procs {
        walk(&proc.body, &mut |s| {
            if let Some(op) = s.op() {
                if let (Some(place), true) = (op.place(), op.is_weak() && !program.in_order) {
                    symbols.weak.insert(place.name.clone());
                }
            }
        });
    }
    let mut infos = Vec::new();
    let mut missing_types: Vec<Error> = Vec::new();
    for proc in &program.procs {
        let linearization_labels = program
            .refinements
            .iter()
            .flat_map(|r| &r.linearizable)
            .filter(|point| point.proc == proc.name)
            .filter_map(|point| point.label.clone().map(|label| (label, point.repeated)))
            .collect();
        let mut info = ProcInfo { hoisted: Vec::new(), aux_locals: BTreeSet::new(), real_locals: BTreeSet::new(), linearization_labels };
        let mut types = BTreeMap::new();
        if let Some((var, _, _)) = &proc.index {
            info.hoisted.push(Hoisted { name: var.clone(), ty: "usize".into(), aux: false, line: proc.line });
            info.real_locals.insert(var.clone());
            types.insert(var.clone(), "usize".to_string());
        }
        collect_hoisted(&proc.body, &mut info, &symbols, &mut types, true, &mut missing_types)?;
        infos.push(info);
    }
    if !missing_types.is_empty() {
        let mut first = missing_types.remove(0);
        for extra in missing_types {
            first.message.push_str(&format!("\n  line {}: {}", extra.line, extra.message));
        }
        return Err(first);
    }
    crate::discipline::check_declarations(program)?;
    let held = crate::formal::dormant::held_values(program);
    for (proc, info) in program.procs.iter().zip(&infos) {
        let mut initial = HashSet::new();
        if let Some((var, _, _)) = &proc.index {
            initial.insert(var.clone());
        }
        let mut checker = Checker { program, symbols: &symbols, info, proc, locks: Vec::new(), loops: 0, scopes: vec![initial], indexes: BTreeMap::new(), facts: Vec::new(), held: &held, dead: 0 };
        checker.stmts(&proc.body)?;
    }
    check_linearizable(program, &infos)?;
    Ok((symbols, infos))
}

fn symbols(program: &Program) -> Result<Symbols> {
    let mut symbols = Symbols {
        procs: BTreeMap::new(),
        atomics: BTreeMap::new(),
        mutexes: BTreeMap::new(),
        lock_arrays: BTreeSet::new(),
        auxes: BTreeMap::new(),
        params: BTreeMap::new(),
        consts: BTreeMap::new(),
        fn_returns: BTreeMap::new(),
        weak: BTreeSet::new(),
        havoc: BTreeSet::new(),
        message_types: Vec::new(),
    };
    let mut seen = BTreeSet::new();
    let mut declare = |name: &str, line: u32| -> Result<()> {
        if seen.insert(name.to_string()) {
            Ok(())
        } else {
            Err(Error::at(line, format!("`{name}` is declared twice")))
        }
    };
    for proc in &program.procs {
        declare(&proc.name, proc.line)?;
        let message = proc.mailbox.as_ref().map(|m| render(&m.message));
        if let Some(message) = &message {
            if !symbols.message_types.contains(message) {
                symbols.message_types.push(message.clone());
            }
        }
        // A reply travels too, to a process or to the host that called (`STEM_call`), which no
        // mailbox of the program declares.
        if let Some(reply) = proc.mailbox.as_ref().and_then(|m| m.reply.as_ref()).map(|r| render(r)) {
            if !symbols.message_types.contains(&reply) {
                symbols.message_types.push(reply);
            }
        }
        symbols.procs.insert(
            proc.name.clone(),
            ProcSym {
                indexed: proc.index.is_some(),
                dormant: proc.dormant,
                message,
            },
        );
    }
    for s in &program.shared {
        declare(&s.name, s.line)?;
        if s.havoc {
            symbols.havoc.insert(s.name.clone());
        }
        match &s.kind {
            SharedKind::Atomic { prim } => {
                if prim == "Int" || prim == "danger_rt::Int" {
                    return Err(Error::at(s.line, "`Int` is an unbounded counter type for `aux` state only"));
                }
                symbols.atomics.insert(s.name.clone(), (prim.clone(), false));
            }
            SharedKind::AtomicArray { prim, .. } => {
                if prim == "Int" || prim == "danger_rt::Int" {
                    return Err(Error::at(s.line, "`Int` is an unbounded counter type for `aux` state only"));
                }
                symbols.atomics.insert(s.name.clone(), (prim.clone(), true));
            }
            SharedKind::Mutex { inner, len } => {
                if crate::aux_int::is_int_ty(inner) {
                    return Err(Error::at(s.line, "`Int` is an unbounded counter type for `aux` state only"));
                }
                if len.is_some() {
                    symbols.lock_arrays.insert(s.name.clone());
                }
                symbols.mutexes.insert(s.name.clone(), (render(inner), s.level));
            }
        }
    }
    for a in &program.auxes {
        declare(&a.name, a.line)?;
        symbols.auxes.insert(a.name.clone(), render(&a.ty));
    }
    for p in &program.params {
        if ["me", "pid"].contains(&p.name.as_str()) {
            return Err(Error::at(p.line, format!("`{}` is a name that Danger gives to a process: call the param something else", p.name)));
        }
        if crate::aux_int::is_int_ty(&p.ty) {
            return Err(Error::at(p.line, "`Int` is an unbounded counter type for `aux` state only"));
        }
        declare(&p.name, p.line)?;
        symbols.params.insert(p.name.clone(), render(&p.ty));
    }
    for v in &program.variants {
        declare(&v.name, v.line)?;
    }
    for item in &program.rust_items {
        let Some(name) = &item.name else { continue };
        let body = &item.body;
        let start = body.iter().position(|t| t.text == *name).unwrap_or(0);
        match item.keyword.as_str() {
            "const" | "static" => {
                if let Some(eq) = body.iter().position(|t| t.is("=")) {
                    if body.get(start + 1).is_some_and(|t| t.is(":")) {
                        symbols.consts.insert(name.clone(), render(&body[start + 2..eq]));
                    }
                }
            }
            "fn" => {
                let arrow = body.iter().position(|t| t.is("->"));
                let open = body.iter().position(|t| t.is("{") || t.is("where"));
                if let (Some(arrow), Some(open)) = (arrow, open) {
                    if arrow < open {
                        symbols.fn_returns.insert(name.clone(), render(&body[arrow + 1..open]));
                    }
                }
            }
            _ => {}
        }
    }
    Ok(symbols)
}

/// A `param` is a value fixed at start-up in a model build, so it may not reach a type or a
/// `const`; neither may a variant.
fn check_params(program: &Program, symbols: &Symbols) -> Result<()> {
    let variants: BTreeSet<&str> = program.variants.iter().map(|v| v.name.as_str()).collect();
    for item in &program.rust_items {
        if matches!(item.keyword.as_str(), "const" | "static") {
            if let Some(t) = item.body.iter().find(|t| symbols.params.contains_key(&t.text) || variants.contains(t.text.as_str())) {
                return Err(Error::at(
                    t.line,
                    format!("`{}` reads `{}`, which differs between builds: write a function instead of a `{}`", item.name.as_deref().unwrap_or("this item"), t.text, item.keyword),
                ));
            }
        }
        // The state of a spec that effects bind (`parser::effects`) has the spec's own types, whose
        // array lengths may read params as a spec's `var` may.
        if item.name.as_deref().is_some_and(|n| n.starts_with("__dg_spec_") || n.starts_with("__dg_eff_")) {
            continue;
        }
        let signature: &[Token] = if item.keyword == "fn" {
            let open = item.body.iter().position(|t| t.is("{")).unwrap_or(item.body.len());
            &item.body[..open]
        } else if matches!(item.keyword.as_str(), "struct" | "enum" | "type" | "trait") {
            &item.body
        } else {
            &[]
        };
        for (i, t) in signature.iter().enumerate() {
            let in_array_length = i >= 1 && signature[i - 1].is(";") && signature.get(i + 1).is_some_and(|n| n.is("]"));
            if in_array_length && symbols.params.contains_key(&t.text) {
                return Err(Error::at(
                    t.line,
                    format!("param `{}` is an array length in a type: only a `shared`, `aux` or local array may be declared with a param", t.text),
                ));
            }
        }
    }
    for p in &program.params {
        if p.value.iter().any(|t| symbols.params.contains_key(&t.text) && t.text != p.name) {
            return Err(Error::at(p.line, format!("param `{}`'s value reads another param: give it a literal", p.name)));
        }
    }
    Ok(())
}

fn check_expectations(program: &Program) -> Result<()> {
    for e in &program.expectations {
        for v in &e.variants {
            if !program.variants.iter().any(|d| d.name == *v) {
                return Err(Error::at(e.line, format!("`expect` names `{v}`, which is not a `variant`")));
            }
        }
    }
    Ok(())
}

/// Every predicate over the program's states.
pub fn predicates(program: &Program) -> Vec<&Tokens> {
    let mut all: Vec<&Tokens> = program.invariants.iter().chain(&program.transitions).chain(&program.lemmas).map(|p| &p.expr).collect();
    for p in &program.properties {
        all.extend(p.exprs());
    }
    for o in &program.overtakes {
        all.extend(o.parts());
    }
    all.extend(program.refinements.iter().flat_map(|r| r.fields.iter().map(|(_, e)| e)));
    all
}

/// A bound on steps is one number for the whole search.
fn check_bounds(program: &Program) -> Result<()> {
    let consts = program.rust_items.iter().filter(|i| i.keyword == "const").filter_map(|i| i.name.as_deref());
    let fixed: Vec<&str> = consts.chain(program.params.iter().map(|p| p.name.as_str())).collect();
    for p in program.properties.iter().chain(program.specs.iter().flat_map(|s| &s.properties)) {
        let Temporal::Within { steps, .. } = &p.formula else { continue };
        let own = p.forall.as_ref().map(|(var, _)| var.as_str());
        if let Some(t) = free_identifiers(steps).into_iter().find(|t| !t.is("as") && !crate::gen::is_copy_prim(&t.text) && !fixed.contains(&t.text.as_str()) && own != Some(&t.text)) {
            return Err(Error::at(t.line, format!("`within` takes a number of steps made of literals, `param`s and `const`s, and `{}` is none of these", t.text)));
        }
    }
    Ok(())
}

/// A process answers a predicate only through its locals and `at(LABEL)`, `after(LABEL)`, `started()`, `done()`
/// and `panicked()`.
fn check_process_methods(program: &Program) -> Result<()> {
    for tokens in predicates(program) {
        for (i, t) in tokens.iter().enumerate() {
            let named = t.is_ident() && !(i > 0 && matches!(tokens[i - 1].text.as_str(), "." | "::"));
            let Some(proc) = program.procs.iter().find(|p| named && t.is(&p.name)) else { continue };
            let member = tokens.get(i + 1).is_some_and(|n| n.is("["));
            let end = if member { group_end(tokens, i + 1) } else { i + 1 };
            let [dot, method, open, ..] = &tokens[end..] else { continue };
            let known = matches!(method.text.as_str(), "started" | "done" | "panicked" | "at") || method.text.starts_with("at_") || method.text.starts_with("after_");
            if dot.is(".") && open.is("(") && !known && (member || method.is("enabled")) {
                return Err(Error::at(
                    method.line,
                    format!("a process has no `{}()`: a predicate reads the locals of `{}`, `at(LABEL)`, `at(\"STATEMENT\")`, `after(LABEL)`, `started()`, `done()` and `panicked()`", method.text, proc.name),
                ));
            }
        }
    }
    Ok(())
}

fn check_predicates(program: &Program) -> Result<()> {
    check_bounds(program)?;
    check_process_methods(program)?;
    let proc_names: BTreeSet<&str> = program.procs.iter().map(|p| p.name.as_str()).collect();
    for t in &program.transitions {
        if let Some(bad) = free_identifiers(&t.expr).into_iter().find(|i| proc_names.contains(i.text.as_str())) {
            return Err(Error::at(
                bad.line,
                format!(
                    "transition `{}` reads process `{}`: a transition may read only shared and aux state, whose steps are the same in both atomicity modes",
                    t.name, bad.text
                ),
            ));
        }
    }
    for r in &program.refinements {
        let Some(spec) = program.specs.iter().find(|s| s.name == r.spec) else {
            return Err(Error::at(r.line, format!("`refines {}`: no spec of that name", r.spec)));
        };
        let mapped: Vec<&str> = r.fields.iter().map(|(f, _)| f.as_str()).collect();
        let vars: Vec<&str> = spec.vars.iter().map(|v| v.name.as_str()).collect();
        if let Some(missing) = vars.iter().find(|v| !mapped.contains(v)) {
            return Err(Error::at(r.line, format!("`refines {}` must map `{missing}`", r.spec)));
        }
        if let Some(extra) = mapped.iter().find(|f| !vars.contains(f)) {
            return Err(Error::at(r.line, format!("spec `{}` has no variable `{extra}`", r.spec)));
        }
    }
    for spec in &program.specs {
        if let Some(f) = &spec.normal {
            if !program.rust_items.iter().any(|i| i.keyword == "fn" && i.name.as_deref() == Some(f.as_str())) {
                return Err(Error::at(spec.line, format!("`canonicalize {f}` in `spec {}`: no function `{f}`", spec.name)));
            }
        }
    }
    let mut abs_specs = BTreeSet::new();
    for abs in &program.abstractions {
        let Some(spec) = program.specs.iter().find(|s| s.name == abs.spec) else {
            return Err(Error::at(abs.line, format!("`project {}`: no spec of that name", abs.spec)));
        };
        if !abs_specs.insert(&abs.spec) {
            return Err(Error::at(abs.line, format!("two `project` mappings for `{}`", abs.spec)));
        }
        if abs.fields.is_empty() {
            return Err(Error::at(abs.line, format!("`project {}` must map at least one variable", abs.spec)));
        }
        let vars: Vec<&str> = spec.vars.iter().map(|v| v.name.as_str()).collect();
        if let Some((extra, _)) = abs.fields.iter().find(|(f, _)| !vars.contains(&f.as_str())) {
            return Err(Error::at(abs.line, format!("`project {}`: spec `{}` has no variable `{extra}`", abs.spec, abs.spec)));
        }
    }
    for r in &program.spec_refinements {
        let source = r.from.as_deref().unwrap_or_default();
        let Some(spec) = program.specs.iter().find(|s| s.name == r.spec) else {
            return Err(Error::at(r.line, format!("`refines {} from {source}`: no spec `{}`", r.spec, r.spec)));
        };
        let Some(from) = program.specs.iter().find(|s| s.name == source) else {
            return Err(Error::at(r.line, format!("`refines {} from {source}`: no spec `{source}`", r.spec)));
        };
        if from.name == spec.name {
            return Err(Error::at(r.line, format!("`refines {0} from {0}`: a spec refines another spec", r.spec)));
        }
        let mapped: Vec<&str> = r.fields.iter().map(|(f, _)| f.as_str()).collect();
        let vars: Vec<&str> = spec.vars.iter().map(|v| v.name.as_str()).collect();
        if let Some(missing) = vars.iter().find(|v| !mapped.contains(v)) {
            return Err(Error::at(r.line, format!("`refines {} from {source}` must map `{missing}`", r.spec)));
        }
        if let Some(extra) = mapped.iter().find(|f| !vars.contains(f)) {
            return Err(Error::at(r.line, format!("spec `{}` has no variable `{extra}`", r.spec)));
        }
    }
    Ok(())
}

fn check_linearizable(program: &Program, infos: &[ProcInfo]) -> Result<()> {
    for r in &program.refinements {
        let Some(spec) = program.specs.iter().find(|s| s.name == r.spec) else {
            continue;
        };
        let mut proc_modes: BTreeMap<&str, bool> = BTreeMap::new();
        let mut proc_labels: BTreeSet<(&str, &str)> = BTreeSet::new();
        for LinearizationPoint { proc, label, action, arguments, response, repeated } in &r.linearizable {
            match proc_modes.insert(proc.as_str(), *repeated) {
                Some(prev) if !prev || !*repeated => {
                    return Err(Error::at(r.line, format!("two linearization points for `{proc}`")));
                }
                _ => {}
            }
            if *repeated {
                let Some(label) = label else {
                    return Err(Error::at(
                        r.line,
                        format!("repeated linearization point `each {proc}` needs a label (`each {proc} @ label => {action}`)"),
                    ));
                };
                if !proc_labels.insert((proc.as_str(), label.as_str())) {
                    return Err(Error::at(r.line, format!("two linearization points for `{proc} @ {label}`")));
                }
            }
            let Some((proc_idx, process)) = program.procs.iter().enumerate().find(|(_, p)| &p.name == proc) else {
                return Err(Error::at(r.line, format!("no process named `{proc}` to linearize")));
            };
            let info = &infos[proc_idx];
            if process.may_panic || process.dormant {
                return Err(Error::at(r.line, "a linearized process must start active and may not declare `#[may_panic]`"));
            }
            let Some(operation) = spec.actions.iter().find(|a| &a.name == action) else {
                return Err(Error::at(r.line, format!("spec `{}` has no action `{action}`", r.spec)));
            };
            if let Some(label) = label {
                let mut found = 0;
                walk(&process.body, &mut |stmt| {
                    if matches!(&stmt.kind, StmtKind::Label(name) if name == label) {
                        found += 1;
                    }
                });
                if found != 1 {
                    return Err(Error::at(r.line, format!("expected exactly one `label {label};` in `{proc}`, found {found}")));
                }
            }
            let is_index = |name: &str| matches!(&process.index, Some((index, _, _)) if index == name);
            let is_hoisted = |name: &str| info.hoisted.iter().any(|h| h.name == name);
            for arg in arguments {
                if !is_index(arg) && !is_hoisted(arg) {
                    return Err(Error::at(r.line, format!("linearization argument `{arg}` must be the index or a local variable of `{proc}`")));
                }
            }
            let mut resp_binds_param = false;
            if let Some(resp) = response {
                if !is_hoisted(&resp.local) {
                    return Err(Error::at(r.line, format!("linearization response `{}` must be a local variable of `{proc}`", resp.local)));
                }
                match &resp.spec_var {
                    Some(spec_var) => {
                        if !spec.vars.iter().any(|v| &v.name == spec_var) {
                            return Err(Error::at(r.line, format!("spec `{}` has no variable `{spec_var}`", r.spec)));
                        }
                    }
                    None => resp_binds_param = true,
                }
            }
            let bound_params = arguments.len() + usize::from(resp_binds_param);
            if bound_params != operation.params.len() {
                if bound_params == 0 && !operation.params.is_empty() {
                    return Err(Error::at(r.line, "a parameterized action needs the process index or local arguments at its linearization point"));
                }
                return Err(Error::at(
                    r.line,
                    format!(
                        "action `{action}` takes {} parameter{}, but the linearization point binds {bound_params}",
                        operation.params.len(),
                        if operation.params.len() == 1 { "" } else { "s" }
                    ),
                ));
            }
            for (k, (param_name, domain)) in operation.params.iter().enumerate() {
                if spec.vars.iter().any(|v| &v.name == param_name) {
                    return Err(Error::at(r.line, "the linearization argument must not shadow a spec variable"));
                }
                let explicit = operation.types.get(k).and_then(|t| t.as_ref()).map(|t| render(t));
                if let Some(arg) = arguments.get(k) {
                    if is_index(arg) && explicit.as_deref().is_some_and(|t| t != "usize") {
                        return Err(Error::at(r.line, "an indexed linearization needs a usize action parameter"));
                    }
                }
                if explicit.is_none() && crate::spec_proof::param_type(program, spec, operation, k, domain).is_none() {
                    return Err(Error::at(
                        r.line,
                        format!("linearization action `{action}` parameter `{param_name}` needs an explicit type (`{param_name}: T in ...`)"),
                    ));
                }
            }
        }
    }
    Ok(())
}

/// `restarts N keeps NAME, ..`: each kept name is a `shared` item, which a restart would reset.
fn check_restarts(program: &Program) -> Result<()> {
    let Some(r) = &program.restarts else { return Ok(()) };
    for name in &r.keeps {
        if program.auxes.iter().any(|a| &a.name == name) {
            return Err(Error::at(r.line, format!("`restarts .. keeps {name}`: aux state is always kept")));
        }
        if !program.shared.iter().any(|s| &s.name == name) {
            return Err(Error::at(r.line, format!("`restarts .. keeps {name}`: no `shared` item is named `{name}`")));
        }
    }
    Ok(())
}

fn check_fairness(program: &Program, symbols: &Symbols) -> Result<()> {
    for f in &program.fairness {
        let Some(proc) = program.procs.iter().find(|p| p.name == f.proc) else {
            return Err(Error::at(f.line, format!("`fair`: no proc or machine named `{}`", f.proc)));
        };
        if proc.unfair {
            return Err(Error::at(f.line, format!("`{}` is `unfair`, so it cannot also be fair", f.proc)));
        }
        if f.member.is_some() && !symbols.procs[&f.proc].indexed {
            return Err(Error::at(f.line, format!("`{}` is a single process: name it without an index", f.proc)));
        }
    }
    Ok(())
}

/// A message type is linear unless it is `Copy` or has an `impl Drop`, as in Rattle. A type the
/// file does not declare is taken to be droppable.
pub fn is_droppable(program: &Program, ty: &str) -> bool {
    let declared = program.rust_items.iter().find(|i| matches!(i.keyword.as_str(), "struct" | "enum") && i.name.as_deref() == Some(ty));
    let Some(item) = declared else { return true };
    let copy = item.attrs.windows(2).any(|w| w[0].is("derive")) && item.attrs.iter().any(|t| t.is("Copy"));
    let drop = program.rust_items.iter().any(|i| {
        i.keyword == "impl" && i.body.windows(3).any(|w| w[0].is("Drop") && w[1].is("for") && w[2].text == ty)
    });
    copy || drop
}

fn check_mailboxes(program: &Program, symbols: &Symbols) -> Result<()> {
    for proc in &program.procs {
        let Some(mailbox) = &proc.mailbox else { continue };
        let message = render(&mailbox.message);
        if mailbox.lossy && !is_droppable(program, &message) {
            return Err(Error::at(
                proc.line,
                format!("`{}`'s mailbox is lossy, so the network drops `{message}` values, but `{message}` is linear: derive `Copy` or implement `Drop`", proc.name),
            ));
        }
        let Some(reply) = &mailbox.reply else { continue };
        let reply = render(reply);
        for sender in &program.procs {
            let mut sends_here = false;
            walk(&sender.body, &mut |s| {
                if let StmtKind::Send { target, .. } = &s.kind {
                    sends_here |= target.first().is_some_and(|t| t.text == proc.name);
                }
            });
            if sends_here && symbols.procs[&sender.name].message.as_deref() != Some(reply.as_str()) {
                return Err(Error::at(
                    sender.line,
                    format!("`{}` sends to `{}`, whose senders must receive its replies, `{reply}`: declare `mailbox<{reply}>`", sender.name, proc.name),
                ));
            }
        }
    }
    Ok(())
}

/// The type of an operation's result, from the type of its place.
pub fn op_type(op: &Op, symbols: &Symbols, types: &BTreeMap<String, String>) -> Option<String> {
    let prim = op.place().and_then(|p| symbols.atomics.get(&p.name)).map(|(prim, _)| prim.clone());
    match op {
        Op::Load { .. } | Op::Swap { .. } | Op::Fetch { .. } => prim,
        Op::Cas { .. } => prim.map(|p| format!("Result<{p}, {p}>")),
        Op::Store { .. } | Op::Fence { .. } => Some("()".into()),
        Op::Choose(range) => infer(range, symbols, types),
    }
}

const PRIMS: &[&str] = &["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "bool"];

fn is_int_prim(ty: &str) -> bool {
    matches!(ty.trim(), "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32" | "i64" | "i128" | "isize")
}

/// Whether `tokens` is an unsuffixed bitwise-`!` integer literal expression (such as `!255`)
/// whose concrete integer type is decided by its uses.
fn is_untyped_int_expr(tokens: &[Token]) -> bool {
    if tokens.is_empty() {
        return false;
    }
    let mut has_num = false;
    let mut has_bang = false;
    for t in tokens {
        if t.kind == Kind::Literal && t.text.starts_with(|c: char| c.is_ascii_digit()) {
            if PRIMS.iter().any(|p| t.text.ends_with(*p) && t.text.len() > p.len()) {
                return false;
            }
            has_num = true;
        } else if t.text == "!" {
            has_bang = true;
        } else if matches!(t.text.as_str(), "-" | "+" | "*" | "/" | "%" | "&" | "|" | "^" | "<<" | ">>" | "(" | ")") {
            continue;
        } else {
            return false;
        }
    }
    has_num && has_bang
}

/// Infers the integer type of an untyped integer binding `name` from its uses in `rest`.
fn infer_int_from_uses(name: &str, rest: &[Stmt], symbols: &Symbols, types: &BTreeMap<String, String>) -> Option<String> {
    let atomic_ty = |place: &Place| symbols.atomics.get(&place.name).map(|(p, _)| p.clone()).filter(|p| is_int_prim(p));
    for s in rest {
        match &s.kind {
            StmtKind::OpStmt(op) | StmtKind::Let { rhs: Rhs::Op(op), .. } | StmtKind::Assign { op, .. } => match op {
                Op::Store { place, value, .. } | Op::Swap { place, value, .. } | Op::Fetch { place, value, .. } => {
                    if let Some(ty) = infer_int_from_expr(name, value, atomic_ty(place).as_deref(), symbols, types) {
                        return Some(ty);
                    }
                }
                Op::Cas { place, old, new, .. } => {
                    let expected = atomic_ty(place);
                    if let Some(ty) = infer_int_from_expr(name, old, expected.as_deref(), symbols, types)
                        .or_else(|| infer_int_from_expr(name, new, expected.as_deref(), symbols, types))
                    {
                        return Some(ty);
                    }
                }
                _ => {}
            },
            StmtKind::Let { name: bound, ty, rhs: Rhs::Expr(e), .. } => {
                let expected = ty.as_ref().map(|t| render(t)).filter(|t| is_int_prim(t));
                if let Some(ty) = infer_int_from_expr(name, e, expected.as_deref(), symbols, types) {
                    return Some(ty);
                }
                if bound == name {
                    return None;
                }
            }
            StmtKind::If { cond, then, otherwise } => {
                if let Some(ty) = infer_int_from_expr(name, cond, None, symbols, types)
                    .or_else(|| infer_int_from_uses(name, then, symbols, types))
                    .or_else(|| otherwise.as_deref().and_then(|o| infer_int_from_uses(name, o, symbols, types)))
                {
                    return Some(ty);
                }
            }
            StmtKind::While { cond, body } => {
                if let Some(ty) = infer_int_from_expr(name, cond, None, symbols, types)
                    .or_else(|| infer_int_from_uses(name, body, symbols, types))
                {
                    return Some(ty);
                }
            }
            StmtKind::Loop { body } | StmtKind::Block(body) | StmtKind::Lock { body, .. } | StmtKind::For { body, .. } => {
                if let Some(ty) = infer_int_from_uses(name, body, symbols, types) {
                    return Some(ty);
                }
            }
            StmtKind::Match { scrutinee, arms, .. } => {
                if let Some(ty) = infer_int_from_expr(name, scrutinee, None, symbols, types) {
                    return Some(ty);
                }
                for (_, body) in arms {
                    if let Some(ty) = infer_int_from_uses(name, body, symbols, types) {
                        return Some(ty);
                    }
                }
            }
            StmtKind::Rust(tokens) | StmtKind::Aux(tokens) => {
                if let Some(ty) = infer_int_from_expr(name, tokens, None, symbols, types) {
                    return Some(ty);
                }
            }
            _ => {}
        }
    }
    None
}

fn infer_int_from_expr(
    name: &str,
    tokens: &[Token],
    expected: Option<&str>,
    symbols: &Symbols,
    types: &BTreeMap<String, String>,
) -> Option<String> {
    let positions: Vec<usize> = tokens
        .iter()
        .enumerate()
        .filter(|&(i, t)| {
            t.is_ident()
                && t.text == name
                && !tokens.get(i.wrapping_sub(1)).is_some_and(|p| p.is(".") || p.is("::"))
        })
        .map(|(i, _)| i)
        .collect();
    if positions.is_empty() {
        return None;
    }
    let binop = |t: &Token| matches!(t.text.as_str(), "&" | "|" | "^" | "+" | "-" | "*" | "/" | "%" | "==" | "!=" | "<" | "<=" | ">" | ">=");
    let token_int_ty = |t: &Token| -> Option<String> {
        if t.is_ident() {
            return types
                .get(&t.text)
                .or(symbols.params.get(&t.text))
                .or(symbols.consts.get(&t.text))
                .or(symbols.auxes.get(&t.text))
                .filter(|ty| is_int_prim(ty))
                .cloned();
        }
        if t.kind == Kind::Literal {
            return PRIMS
                .iter()
                .filter(|p| is_int_prim(p))
                .find(|p| t.text.ends_with(**p) && t.text.len() > p.len())
                .map(|p| (*p).to_string());
        }
        None
    };
    for &pos in &positions {
        if pos >= 2 && binop(&tokens[pos - 1]) {
            if let Some(ty) = token_int_ty(&tokens[pos - 2]) {
                return Some(ty);
            }
        }
        if pos + 2 < tokens.len() && binop(&tokens[pos + 1]) {
            if let Some(ty) = token_int_ty(&tokens[pos + 2]) {
                return Some(ty);
            }
        }
    }
    if let Some(expected) = expected.filter(|e| is_int_prim(e)) {
        let cast_or_indexed = positions.iter().any(|&pos| {
            tokens.get(pos + 1).is_some_and(|t| t.is("as"))
                || (pos > 0 && tokens[pos - 1].is("["))
        });
        if !cast_or_indexed {
            return Some(expected.to_string());
        }
    }
    None
}

/// The type of an expression, when its first operand or its shape says it: a typed local, a param,
/// a `const`, a function's declared return type, a suffixed literal, a trailing `as T`, a
/// comparison, or one end of a range. `rustc` checks every guess, so a wrong one fails to compile
/// rather than changing the program.
pub fn infer(tokens: &[Token], symbols: &Symbols, types: &BTreeMap<String, String>) -> Option<String> {
    let range = split_top(tokens, "..");
    if range.len() == 2 {
        return infer(&range[0], symbols, types).filter(|t| t != "i32").or_else(|| infer(&range[1], symbols, types));
    }
    let first = tokens.first()?;
    if first.is("if") || first.is("match") {
        return None;
    }
    if first.is("(") && matching_close(tokens, 0) == Some(tokens.len() - 1) {
        let parts: Vec<Tokens> = split_top(&tokens[1..tokens.len() - 1], ",").into_iter().filter(|p| !p.is_empty()).collect();
        if let [one] = &parts[..] {
            return infer(one, symbols, types);
        }
        let parts: Option<Vec<String>> = parts.iter().map(|p| infer(p, symbols, types)).collect();
        return parts.map(|p| format!("({})", p.join(", ")));
    }
    if tokens.len() == 1 {
        if first.is("true") || first.is("false") {
            return Some("bool".into());
        }
        if first.kind == Kind::Literal {
            return PRIMS.iter().find(|p| first.text.ends_with(*p) && first.text.len() > p.len()).map(|p| p.to_string());
        }
    }
    let top_level: Vec<&Token> = {
        let mut depth = 0;
        let mut out = Vec::new();
        for t in tokens {
            if matches!(t.text.as_str(), "(" | "[" | "{") && t.kind == Kind::Punct {
                depth += 1;
            } else if matches!(t.text.as_str(), ")" | "]" | "}") && t.kind == Kind::Punct {
                depth -= 1;
            } else if depth == 0 {
                out.push(t);
            }
        }
        out
    };
    let comparison = top_level.iter().enumerate().any(|(i, t)| {
        matches!(t.text.as_str(), "==" | "!=" | "<=" | ">=" | "&&" | "||" | "<" | ">")
            && t.kind == Kind::Punct
            && !(i > 0 && top_level[i - 1].is("::"))
            && !top_level.get(i + 1).is_some_and(|n| n.is("::"))
    });
    if comparison {
        return Some("bool".into());
    }
    if first.is("!") && tokens.len() > 1 {
        return infer(&tokens[1..], symbols, types);
    }
    if top_level.len() >= 2 && top_level[top_level.len() - 2].is("as") {
        let last = &top_level[top_level.len() - 1].text;
        if PRIMS.contains(&last.as_str()) {
            return Some(last.clone());
        }
    }
    let arithmetic = |t: Option<&Token>| t.is_none_or(|t| matches!(t.text.as_str(), "+" | "-" | "*" | "/" | "%" | "<<" | ">>" | "&" | "|" | "^"));
    let asks = top_level.len() >= 3
        && top_level[top_level.len() - 2].is(".")
        && matches!(top_level[top_level.len() - 1].text.as_str(), "is_ok" | "is_err" | "is_some" | "is_none" | "is_empty")
        && top_level.iter().all(|t| t.is_ident() || t.is(".") || t.is("::"));
    if asks {
        return Some("bool".into());
    }
    if let Some(ty) = types.get(&first.text) {
        let unwrapped = match render(&tokens[1..]).as_str() {
            ". ok ( ) . unwrap ( )" => type_arguments(ty, "Result").map(|a| a[0].clone()),
            ". unwrap ( )" => type_arguments(ty, "Option").or_else(|| type_arguments(ty, "Result")).map(|a| a[0].clone()),
            _ => None,
        };
        if unwrapped.is_some() {
            return unwrapped;
        }
    }
    if first.is("(") {
        if let Some(close) = matching_close(tokens, 0) {
            if close + 1 < tokens.len() && arithmetic(tokens.get(close + 1)) {
                return infer(&tokens[1..close], symbols, types);
            }
        }
    }
    if first.is_ident() {
        let known = types.get(&first.text).or(symbols.params.get(&first.text)).or(symbols.consts.get(&first.text)).or(symbols.auxes.get(&first.text));
        if let Some(ty) = known {
            if arithmetic(tokens.get(1)) {
                return Some(ty.clone());
            }
        }
        if tokens.get(1).is_some_and(|t| t.is("(")) {
            let close = matching_close(tokens, 1)?;
            if arithmetic(tokens.get(close + 1)) {
                return symbols.fn_returns.get(&first.text).cloned();
            }
        }
    }
    if !top_level.iter().any(|t| matches!(t.text.as_str(), "<<" | ">>") && t.kind == Kind::Punct) {
        let parts = split_same_int_ops(tokens);
        if parts.len() >= 2 {
            for part in parts {
                if !part.is_empty() {
                    if let Some(ty) = infer(part, symbols, types) {
                        if is_int_prim(&ty) {
                            return Some(ty);
                        }
                    }
                }
            }
        }
    }
    None
}

fn split_same_int_ops(tokens: &[Token]) -> Vec<&[Token]> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, t) in tokens.iter().enumerate() {
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth = depth.saturating_sub(1),
                "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" if depth == 0 => {
                    parts.push(&tokens[start..i]);
                    start = i + 1;
                }
                _ => {}
            }
        }
    }
    parts.push(&tokens[start..]);
    parts
}

fn matching_close(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0;
    for (i, t) in tokens.iter().enumerate().skip(open) {
        if t.is("(") || t.is("[") || t.is("{") {
            depth += 1;
        } else if t.is(")") || t.is("]") || t.is("}") {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

/// The arguments of the generic type `ty` when it is a `name<..>`.
fn type_arguments(ty: &str, name: &str) -> Option<Vec<String>> {
    let inner = ty.replace(' ', "").strip_prefix(name)?.strip_prefix('<')?.strip_suffix('>')?.to_string();
    let mut parts = vec![String::new()];
    let mut depth = 0;
    for c in inner.chars() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth -= 1,
            _ => {}
        }
        if c == ',' && depth == 0 {
            parts.push(String::new());
        } else {
            parts.last_mut().unwrap().push(c);
        }
    }
    Some(parts)
}

/// Notes the type of the name that `Some(x)`, `Ok(x)`, `Err(x)` or a plain `x` binds, from the
/// type it matches.
fn type_pattern(pattern: &[Token], ty: &str, types: &mut BTreeMap<String, String>) {
    for name in binders(pattern) {
        types.remove(&name);
    }
    let plain = |t: &Token| t.is_ident() && !t.is("_") && t.text.starts_with(|c: char| c.is_lowercase());
    match pattern {
        [name] if plain(name) => drop(types.insert(name.text.clone(), ty.to_string())),
        [head, open, name, _] if open.is("(") && plain(name) => {
            let (generic, at) = match head.text.as_str() {
                "Some" => ("Option", 0),
                "Ok" => ("Result", 0),
                "Err" => ("Result", 1),
                _ => return,
            };
            if let Some(ty) = type_arguments(ty, generic).and_then(|a| a.get(at).cloned()) {
                types.insert(name.text.clone(), ty);
            }
        }
        _ => {}
    }
}

/// The names that the destructuring `let` at `i` binds, and the first place that reads one of them after
/// an interleaving point.
pub(crate) fn read_later(stmts: &[Stmt], i: usize) -> Option<(Vec<String>, Token)> {
    let StmtKind::Rust(tokens) = &stmts[i].kind else { return None };
    let names = binders(let_pattern(tokens)?);
    let mut interleaved = false;
    for later in &stmts[i + 1..] {
        let mut read: Tokens = Vec::new();
        let same_step = matches!(later.kind, StmtKind::If { .. } | StmtKind::Match { .. } | StmtKind::For { .. });
        if interleaved || (later.needs_lowering() && !same_step) {
            read.extend(later.tokens().into_iter().flatten().cloned());
        }
        interleaved |= later.needs_lowering();
        if interleaved {
            for child in later.children() {
                walk(child, &mut |inner| read.extend(inner.tokens().into_iter().flatten().cloned()));
            }
        }
        if let Some(t) = free_identifiers(&read).into_iter().find(|t| names.contains(&t.text)) {
            return Some((names, t.clone()));
        }
    }
    None
}

/// The model keeps locals by name, so a name that a destructuring `let` binds reaches no step
/// after the one that binds it, unless `unpack` could turn the pattern into names of their own.
fn check_destructured(stmts: &[Stmt]) -> Result<()> {
    for (i, s) in stmts.iter().enumerate() {
        if let Some((_, t)) = read_later(stmts, i) {
            return Err(Error::at(
                s.line,
                format!("`{0}` is bound by a pattern and read at line {1}, after an interleaving point: bind it with its own `let {0}: T = ..;`, or write the types of a tuple, as in `let (a, b): (u8, bool) = ..;`", t.text, t.line),
            ));
        }
    }
    Ok(())
}

fn collect_hoisted(
    stmts: &[Stmt],
    info: &mut ProcInfo,
    symbols: &Symbols,
    types: &mut BTreeMap<String, String>,
    lowered_level: bool,
    missing_types: &mut Vec<Error>,
) -> Result<()> {
    if lowered_level {
        check_destructured(stmts)?;
    }
    for (idx, s) in stmts.iter().enumerate() {
        if let (true, Some((leaves, t))) = (lowered_level, s.leaves()) {
            let instead = match leaves {
                Leaves::Process if t.is("?") => "a process returns nothing, so `match` on the value".to_string(),
                _ => format!("write `{0}` as its own statement, `{0};`, in an arm of an `if` or a `match`", t.text),
            };
            return Err(Error::at(t.line, format!("`{}` inside an expression would leave the statement around it: {instead}", t.text)));
        }
        match &s.kind {
            StmtKind::Match { id, scrutinee, arms } if lowered_level && s.needs_lowering() => {
                if let Some(ty) = infer(scrutinee, symbols, types) {
                    for (head, _) in arms {
                        let (pattern, _) = arm_parts(head);
                        if let Some(t) = pattern.iter().find(|t| t.is("mut") || t.is("ref")) {
                            return Err(Error::at(
                                t.line,
                                format!("`{}` in a pattern whose arm contains an interleaving point (checker limit): bind the name, then copy it with `let`", t.text),
                            ));
                        }
                        type_pattern(&pattern, &ty, types);
                        info.real_locals.extend(binders(&pattern));
                    }
                    hoist(info, &format!("__dg_match_{id}"), ty, false, s.line)?;
                    hoist(info, &format!("__dg_arm_{id}"), "usize".into(), false, s.line)?;
                } else {
                    missing_types.push(Error::at(
                        s.line,
                        "this matches a value across an interleaving point, so the value is part of the model state, and Danger cannot infer its type: \
                         bind it first, `let v: T = ..;`, and match on `v`",
                    ));
                }
            }
            StmtKind::Let { name, ty, aux, rhs, .. } => {
                if RESERVED.contains(&name.as_str()) {
                    return Err(Error::at(s.line, format!("`{name}` is a reserved name")));
                }
                if symbols.atomics.contains_key(name) || symbols.mutexes.contains_key(name) || symbols.auxes.contains_key(name) {
                    return Err(Error::at(s.line, format!("local `{name}` shadows a shared or aux variable")));
                }
                if *aux {
                    info.aux_locals.insert(name.clone());
                } else {
                    info.real_locals.insert(name.clone());
                }
                let ty = match (ty, rhs) {
                    (Some(ty), _) => Some(render(ty)),
                    (None, Rhs::Op(op)) => op_type(op, symbols, types),
                    (None, Rhs::Expr(e)) => infer(e, symbols, types).or_else(|| {
                        is_untyped_int_expr(e)
                            .then(|| infer_int_from_uses(name, &stmts[idx + 1..], symbols, types))
                            .flatten()
                    }),
                };
                if let Some(ty) = &ty {
                    types.insert(name.clone(), ty.clone());
                }
                if lowered_level || *aux {
                    if let Some(ty) = ty {
                        hoist(info, name, ty, *aux, s.line)?;
                    } else {
                        let what = if name.starts_with("__dg_") { format!("`{}`", s.source) } else { format!("`let {name}`") };
                        missing_types.push(Error::at(
                            s.line,
                            format!("{what} needs a type: it lives across an interleaving point, so it is part of the model state, and Danger cannot infer it"),
                        ));
                    }
                }
            }
            StmtKind::For { var, iter, .. } if lowered_level && s.needs_lowering() => {
                if !var.chars().all(|c| c.is_alphanumeric() || c == '_') {
                    return Err(Error::at(s.line, "a `for` loop containing an interleaving point binds one name (checker limit)"));
                }
                if split_top(iter, "..").len() != 2 {
                    return Err(Error::at(s.line, "a `for` loop containing an interleaving point must range over `lo..hi` (checker limit)"));
                }
                if let Some(ty) = infer(iter, symbols, types) {
                    let name = for_var(var, s.line);
                    info.real_locals.insert(name.clone());
                    types.insert(name.clone(), ty.clone());
                    hoist(info, &name, ty.clone(), false, s.line)?;
                    hoist(info, &format!("__end_{name}"), ty, false, s.line)?;
                } else {
                    missing_types.push(Error::at(
                        s.line,
                        format!("`for {var}` contains an interleaving point, so `{var}` is model state, and Danger cannot infer its type: suffix a literal (`0u64..`) or cast an end (`..n as u64`)"),
                    ));
                }
            }
            StmtKind::For { var, iter, .. } => {
                if let Some(ty) = infer(iter, symbols, types) {
                    types.insert(var.clone(), ty);
                }
            }
            _ => {}
        }
        let lower_children = lowered_level
            && if matches!(s.kind, StmtKind::Receive { .. }) { s.receive_needs_arm_lowering() } else { s.needs_lowering() };
        if let StmtKind::Receive { id, .. } = &s.kind {
            if lowered_level && s.receive_needs_arm_lowering() {
                hoist(info, &format!("__dg_received_{id}"), "Option<(usize, __Message)>".into(), false, s.line)?;
                hoist(info, &format!("__dg_arm_{id}"), "usize".into(), false, s.line)?;
            }
        }
        for child in s.children() {
            collect_hoisted(child, info, symbols, types, lower_children, missing_types)?;
        }
    }
    Ok(())
}

/// Synthetic hoisted name for a lowered `for` loop binding (`_` cannot be a struct field or local).
pub(crate) fn for_var(var: &str, line: u32) -> String {
    if var == "_" { format!("__dg_for_{line}") } else { var.to_owned() }
}

fn hoist(info: &mut ProcInfo, name: &str, ty: String, aux: bool, line: u32) -> Result<()> {
    if let Some(existing) = info.hoisted.iter().find(|h| h.name == name) {
        if existing.ty != ty || existing.aux != aux {
            return Err(Error::at(line, format!("`{name}` is declared again with a different type")));
        }
        return Ok(());
    }
    info.hoisted.push(Hoisted { name: name.to_string(), ty, aux, line });
    Ok(())
}

/// A lock the checker is inside: the guard's name, the lock and its level. For an element of an
/// array, the index expression as written, when no statement of the lock's body can change its value.
/// A semaphore's units held by an `acquire` have no guard.
struct Held {
    guard: String,
    lock: String,
    level: Option<u32>,
    index: Option<Tokens>,
}

struct Checker<'a> {
    program: &'a Program,
    symbols: &'a Symbols,
    info: &'a ProcInfo,
    proc: &'a Proc,
    locks: Vec<Held>,
    loops: usize,
    scopes: Vec<HashSet<String>>,
    /// The index expression of each lock's index local (`__at_g`), and the units of each `acquire`.
    indexes: BTreeMap<String, Tokens>,
    /// The conditions of the `if`s around this point that no statement inside changes.
    facts: Vec<Tokens>,
    /// The params that decide the scenario, at their values (src/formal/dormant.rs, `held_values`).
    held: &'a BTreeMap<String, i128>,
    /// How many of the branches around this point those params decide against: no run of the scenario
    /// gets here, so an `acquire` here may ask for more units than the model gives.
    dead: usize,
}

/// Identifiers bound inline inside a raw Rust/aux token slice (`let x`, `let (a, b)`, `for x in`, `|x|`, `|(a, _)|`).
fn opens_struct_fields(tokens: &[Token], open: usize) -> bool {
    let Some(first) = tokens.get(open + 1).filter(|t| t.is_ident()) else { return false };
    let Some(second) = tokens.get(open + 2) else { return false };
    if second.is(":") || second.is(",") {
        return true;
    }
    if !second.is("}") || first.is("_") {
        return false;
    }
    let named = open > 0 && tokens[open - 1].is_ident() && tokens[open - 1].text.starts_with(|c: char| c.is_uppercase());
    let head = tokens[..open]
        .iter()
        .rev()
        .take_while(|t| !matches!(t.text.as_str(), ";" | "{" | "}" | "=>" | "="))
        .any(|t| matches!(t.text.as_str(), "if" | "while" | "for" | "match" | "in"));
    named && !head
}

fn pattern_binders_in(pattern: &[Token], typed_list: bool, in_struct: bool, out: &mut Vec<String>) {
    let mut i = 0;
    while i < pattern.len() {
        let t = &pattern[i];
        if t.is("{") {
            let end = group_end(pattern, i);
            pattern_binders_in(&pattern[i + 1..end.saturating_sub(1)], false, true, out);
            i = end;
            continue;
        }
        if t.is("(") || t.is("[") {
            let end = group_end(pattern, i);
            pattern_binders_in(&pattern[i + 1..end.saturating_sub(1)], false, false, out);
            i = end;
            continue;
        }
        if typed_list && !in_struct && t.is(":") {
            let mut angle = 0i32;
            let mut j = i + 1;
            while j < pattern.len() {
                let p = &pattern[j];
                if p.is("(") || p.is("[") || p.is("{") {
                    j = group_end(pattern, j);
                    continue;
                }
                if p.is("<") {
                    angle += 1;
                } else if p.is(">") && angle > 0 {
                    angle -= 1;
                } else if angle == 0 && p.is(",") {
                    break;
                }
                j += 1;
            }
            i = j + 1;
            continue;
        }
        if t.is_ident() && !matches!(t.text.as_str(), "_" | "ref" | "mut" | "true" | "false" | "None" | "box") {
            let before = i.checked_sub(1).map(|j| pattern[j].text.as_str());
            let after = pattern.get(i + 1).map(|n| n.text.as_str());
            let skipped = before == Some("::")
                || matches!(after, Some("::" | "(" | "{" | "!"))
                || (in_struct && after == Some(":"));
            if !skipped {
                let s = t.text.as_str();
                if !out.iter().any(|x| x == s) {
                    out.push(s.to_owned());
                }
            }
        }
        i += 1;
    }
}

fn pattern_binders(pattern: &[Token], typed_list: bool) -> Vec<String> {
    let mut out = Vec::new();
    pattern_binders_in(pattern, typed_list, false, &mut out);
    out
}

fn prev_ends_expr(tokens: &[Token], i: usize) -> bool {
    let Some(prev) = i.checked_sub(1).and_then(|j| tokens.get(j)) else {
        return false;
    };
    if prev.kind == Kind::Literal || matches!(prev.text.as_str(), ")" | "]" | "}") {
        return true;
    }
    prev.is_ident()
        && !matches!(
            prev.text.as_str(),
            "move" | "return" | "break" | "in" | "if" | "while" | "match" | "else" | "yield" | "async"
        )
}

fn find_top(tokens: &[Token], start: usize, needles: &[&str]) -> Option<usize> {
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(start) {
        if depth == 0 && needles.contains(&t.text.as_str()) {
            return Some(k);
        }
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => {
                    if depth == 0 {
                        return None;
                    }
                    depth -= 1;
                }
                _ => {}
            }
        }
    }
    None
}

fn closure_close(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    let mut angle = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(open + 1) {
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => {
                    if depth == 0 {
                        return None;
                    }
                    depth -= 1;
                }
                "<" if depth == 0 => angle += 1,
                ">" if depth == 0 && angle > 0 => angle -= 1,
                "|" if depth == 0 && angle == 0 => return Some(k),
                ";" | "=>" | "=" | "&&" | "||" if depth == 0 => return None,
                _ => {}
            }
        }
    }
    None
}

fn closure_body_end(tokens: &[Token], start: usize) -> usize {
    let mut i = start;
    let mut depth = 0i32;
    while i < tokens.len() {
        let t = &tokens[i];
        if depth == 0 && matches!(t.text.as_str(), "," | ")" | "]" | "}" | ";") {
            return i;
        }
        if t.is("move") && tokens.get(i + 1).is_some_and(|n| n.is("|")) {
            i += 1;
            continue;
        }
        if depth == 0 && t.is("|") && !prev_ends_expr(tokens, i) {
            if let Some(end_bar) = closure_close(tokens, i) {
                let mut body = end_bar + 1;
                if tokens.get(body).is_some_and(|tok| tok.is("->")) {
                    if let Some(open) = find_top(tokens, body + 1, &["{"]) {
                        body = open;
                    }
                }
                i = if tokens.get(body).is_some_and(|tok| tok.is("{")) {
                    group_end(tokens, body)
                } else {
                    closure_body_end(tokens, body)
                };
                continue;
            }
        }
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth -= 1,
                _ => {}
            }
        }
        i += 1;
    }
    tokens.len()
}

fn is_bound(scopes: &[HashSet<&str>], name: &str) -> bool {
    scopes.iter().any(|s| s.contains(name))
}

fn push_binders<'a>(scopes: &mut Vec<HashSet<&'a str>>, tokens: &'a [Token], pat_range: std::ops::Range<usize>, typed: bool) {
    let mut frame = HashSet::new();
    for name in pattern_binders(&tokens[pat_range.clone()], typed) {
        if let Some(tok) = tokens[pat_range.clone()].iter().find(|t| t.is_ident() && t.text == name) {
            frame.insert(tok.text.as_str());
        }
    }
    scopes.push(frame);
}

fn insert_binders<'a>(scopes: &mut [HashSet<&'a str>], tokens: &'a [Token], pat_range: std::ops::Range<usize>, typed: bool) {
    let Some(frame) = scopes.last_mut() else { return };
    for name in pattern_binders(&tokens[pat_range.clone()], typed) {
        if let Some(tok) = tokens[pat_range.clone()].iter().find(|t| t.is_ident() && t.text == name) {
            frame.insert(tok.text.as_str());
        }
    }
}

fn walk_scope<'a>(tokens: &'a [Token], scopes: &mut Vec<HashSet<&'a str>>, out: &mut Vec<&'a Token>) {
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if t.is("let") {
            let eq = find_top(tokens, i + 1, &["="]);
            let semi = find_top(tokens, i + 1, &[";"]).unwrap_or(tokens.len());
            if let Some(eq_at) = eq.filter(|&e| e < semi) {
                let pat_end = find_top(&tokens[..eq_at], i + 1, &[":"]).unwrap_or(eq_at);
                walk_scope(&tokens[eq_at + 1..semi], scopes, out);
                insert_binders(scopes, tokens, i + 1..pat_end, false);
                i = (semi + 1).min(tokens.len());
                continue;
            }
            let pat_end = find_top(&tokens[..semi], i + 1, &[":"]).unwrap_or(semi);
            insert_binders(scopes, tokens, i + 1..pat_end, false);
            i = (semi + 1).min(tokens.len());
            continue;
        }
        if (t.is("if") || t.is("while")) && tokens.get(i + 1).is_some_and(|n| n.is("let")) {
            if let Some(eq_at) = find_top(tokens, i + 2, &["="]) {
                if let Some(open) = find_top(tokens, eq_at + 1, &["{"]) {
                    let close = group_end(tokens, open);
                    walk_scope(&tokens[eq_at + 1..open], scopes, out);
                    push_binders(scopes, tokens, i + 2..eq_at, false);
                    walk_scope(&tokens[open + 1..close.saturating_sub(1)], scopes, out);
                    scopes.pop();
                    i = close;
                    continue;
                }
            }
        }
        if t.is("for") {
            if let Some(in_at) = find_top(tokens, i + 1, &["in"]) {
                if let Some(open) = find_top(tokens, in_at + 1, &["{"]) {
                    let close = group_end(tokens, open);
                    walk_scope(&tokens[in_at + 1..open], scopes, out);
                    push_binders(scopes, tokens, i + 1..in_at, false);
                    walk_scope(&tokens[open + 1..close.saturating_sub(1)], scopes, out);
                    scopes.pop();
                    i = close;
                    continue;
                }
            }
        }
        if t.is("match") {
            if let Some(open) = find_top(tokens, i + 1, &["{"]) {
                let close = group_end(tokens, open);
                walk_scope(&tokens[i + 1..open], scopes, out);
                let mut a = open + 1;
                let body_end = close.saturating_sub(1);
                while a < body_end {
                    let Some(arrow) = find_top(&tokens[..body_end], a, &["=>"]) else {
                        walk_scope(&tokens[a..body_end], scopes, out);
                        break;
                    };
                    let head = &tokens[a..arrow];
                    let guard_at = find_top(head, 0, &["if"]);
                    let pat_end = guard_at.map_or(arrow, |g| a + g);
                    push_binders(scopes, tokens, a..pat_end, false);
                    if let Some(g) = guard_at {
                        walk_scope(&tokens[a + g + 1..arrow], scopes, out);
                    }
                    let arm_body_start = arrow + 1;
                    let arm_end = if tokens.get(arm_body_start).is_some_and(|tok| tok.is("{")) {
                        let bclose = group_end(tokens, arm_body_start);
                        walk_scope(&tokens[arm_body_start + 1..bclose.saturating_sub(1)], scopes, out);
                        if tokens.get(bclose).is_some_and(|tok| tok.is(",")) { bclose + 1 } else { bclose }
                    } else {
                        let comma = find_top(&tokens[..body_end], arm_body_start, &[","]).unwrap_or(body_end);
                        walk_scope(&tokens[arm_body_start..comma], scopes, out);
                        (comma + 1).min(body_end)
                    };
                    scopes.pop();
                    a = arm_end;
                }
                i = close;
                continue;
            }
        }
        if t.is("move") && tokens.get(i + 1).is_some_and(|n| n.is("|") || n.is("||")) {
            i += 1;
            continue;
        }
        if t.is("|") && !prev_ends_expr(tokens, i) {
            if let Some(end_bar) = closure_close(tokens, i) {
                let mut body_start = end_bar + 1;
                if tokens.get(body_start).is_some_and(|tok| tok.is("->")) {
                    if let Some(open) = find_top(tokens, body_start + 1, &["{"]) {
                        body_start = open;
                    }
                }
                push_binders(scopes, tokens, i + 1..end_bar, true);
                let next_i = if tokens.get(body_start).is_some_and(|tok| tok.is("{")) {
                    let bclose = group_end(tokens, body_start);
                    walk_scope(&tokens[body_start + 1..bclose.saturating_sub(1)], scopes, out);
                    bclose
                } else {
                    let expr_end = closure_body_end(tokens, body_start);
                    walk_scope(&tokens[body_start..expr_end], scopes, out);
                    expr_end
                };
                scopes.pop();
                i = next_i;
                continue;
            }
        }
        if t.is("{") {
            let close = group_end(tokens, i);
            let inner = &tokens[i + 1..close.saturating_sub(1)];
            if opens_struct_fields(tokens, i) {
                walk_scope(inner, scopes, out);
            } else {
                scopes.push(HashSet::new());
                walk_scope(inner, scopes, out);
                scopes.pop();
            }
            i = close;
            continue;
        }
        if t.is_ident()
            && !matches!(
                t.text.as_str(),
                "if" | "else" | "while" | "loop" | "match" | "for" | "in" | "let" | "mut" | "ref" | "move" | "return" | "break" | "continue" | "as" | "true" | "false" | "self" | "Self" | "super" | "crate" | "where" | "type" | "fn" | "const" | "static" | "async" | "await" | "unsafe" | "pub" | "use" | "mod" | "struct" | "enum" | "impl" | "trait" | "dyn" | "box" | "yield" | "_"
            )
        {
            let before = i.checked_sub(1).map(|j| tokens[j].text.as_str());
            let after = tokens.get(i + 1).map(|n| n.text.as_str());
            if !matches!(before, Some(".") | Some("::"))
                && !matches!(after, Some("::") | Some("!") | Some(":"))
                && !is_bound(scopes, &t.text)
            {
                out.push(t);
            }
        }
        i += 1;
    }
}

fn scoped_free_identifiers(tokens: &[Token]) -> Vec<&Token> {
    let mut scopes = vec![HashSet::new()];
    let mut out = Vec::new();
    walk_scope(tokens, &mut scopes, &mut out);
    out
}

const ASSIGNMENT_OPS: &[&str] = &["=", "+=", "-=", "*=", "/=", "%=", "^=", "&=", "|=", "<<=", ">>="];

pub fn free_identifiers(tokens: &[Token]) -> Vec<&Token> {
    let mut out = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        if !t.is_ident() {
            continue;
        }
        let before = i.checked_sub(1).map(|j| tokens[j].text.as_str());
        let after = tokens.get(i + 1).map(|t| t.text.as_str());
        if matches!(before, Some(".") | Some("::")) || matches!(after, Some("::") | Some("!") | Some(":")) {
            continue;
        }
        out.push(t);
    }
    out
}

/// The variants of the enum `ty`, when the file declares it.
fn enum_variants(program: &Program, ty: &str) -> Option<Vec<String>> {
    let item = program.rust_items.iter().find(|i| i.keyword == "enum" && i.name.as_deref() == Some(ty))?;
    let open = item.body.iter().position(|t| t.is("{"))?;
    let inner = &item.body[open + 1..item.body.len() - 1];
    Some(split_top(inner, ",").iter().filter_map(|v| v.iter().find(|t| t.is_ident()).map(|t| t.text.clone())).collect())
}

/// Whether an arm, taking any message, matches every message of the variants it names: what each
/// unguarded alternative covers, `None` for all of them.
fn arm_covers(pattern: &[Token]) -> Vec<Option<String>> {
    split_top(pattern, "|")
        .iter()
        .filter_map(|alt| {
            if alt.len() == 1 && (alt[0].is("_") || alt[0].is_ident()) {
                return Some(None);
            }
            let variant = alt.iter().position(|t| t.is("::")).and_then(|i| alt.get(i + 1))?;
            let rest = &alt[alt.iter().position(|t| t.is("::"))? + 2..];
            let irrefutable = rest.iter().all(|t| t.is_ident() || matches!(t.text.as_str(), "_" | ".." | "," | ":" | "{" | "}" | "(" | ")"));
            irrefutable.then(|| Some(variant.text.clone()))
        })
        .collect()
}

impl Checker<'_> {
    fn held(&self, name: &str) -> Option<&Held> {
        self.locks.iter().find(|h| h.guard == name)
    }

    /// A `let` written as Rust, such as `let (a, b) = f();`, binds its names for what follows in the
    /// block, as a `let` of one name does.
    fn bind_let(&mut self, tokens: &[Token]) {
        if !tokens.first().is_some_and(|t| t.is("let")) {
            return;
        }
        let names = if let Some(pat) = let_pattern(tokens) {
            pattern_binders(pat, false)
        } else {
            let end = tokens.iter().position(|t| t.is("=")).unwrap_or(tokens.len());
            pattern_binders(&tokens[1..end], false)
        };
        if let Some(frame) = self.scopes.last_mut() {
            frame.extend(names);
        }
    }

    fn in_scope(&self, name: &str) -> bool {
        self.scopes.iter().any(|s| s.contains(name))
    }

    fn is_global_name(&self, name: &str) -> bool {
        self.symbols.params.contains_key(name)
            || self.symbols.consts.contains_key(name)
            || self.symbols.fn_returns.contains_key(name)
            || self.symbols.procs.contains_key(name)
            || self.symbols.atomics.contains_key(name)
            || self.symbols.mutexes.contains_key(name)
            || self.symbols.auxes.contains_key(name)
    }

    fn check_hoisted_scope(&self, name: &str, line: u32) -> Result<()> {
        if self.info.hoisted.iter().any(|h| h.name == name)
            && !self.in_scope(name)
            && self.held(name).is_none()
            && !self.is_global_name(name)
        {
            return Err(Error::at(line, format!("`{name}` is not in scope here")));
        }
        Ok(())
    }

    fn check_tokens_scope(&self, tokens: &[Token]) -> Result<()> {
        for t in scoped_free_identifiers(tokens) {
            self.check_hoisted_scope(t.text.as_str(), t.line)?;
        }
        Ok(())
    }

    fn scoped<F>(&mut self, extra: &[String], f: F) -> Result<()>
    where
        F: FnOnce(&mut Self) -> Result<()>,
    {
        let mut frame = HashSet::new();
        for name in extra {
            if name != "_" {
                frame.insert(name.clone());
            }
        }
        self.scopes.push(frame);
        let res = f(self);
        self.scopes.pop();
        res
    }

    fn real(&self, tokens: &[Token]) -> Result<()> {
        for (i, t) in tokens.iter().enumerate() {
            if t.is("announce") && tokens.get(i + 1).is_some_and(|n| n.is("(")) {
                return Err(Error::at(t.line, "`announce(..)` is callable only in `aux` code"));
            }
        }
        self.check_tokens_scope(tokens)?;
        for t in free_identifiers(tokens) {
            let name = t.text.as_str();
            if self.symbols.atomics.contains_key(name) {
                return Err(Error::at(
                    t.line,
                    format!("shared `{name}` is used outside an atomic operation: write `load {name}` (each access is an interleaving point)"),
                ));
            }
            if self.symbols.mutexes.contains_key(name) {
                return Err(Error::at(t.line, format!("`{name}` is protected by its lock: reach it through `lock g = {name} {{ .. }}`")));
            }
            if self.symbols.auxes.contains_key(name) || self.info.aux_locals.contains(name) {
                return Err(Error::at(
                    t.line,
                    format!("aux `{name}` is used by real code: aux state may only flow into aux code, or erasing it would change the program"),
                ));
            }
        }
        Ok(())
    }

    fn aux(&self, tokens: &[Token]) -> Result<()> {
        if let Some((_, t)) = leaves(tokens) {
            return Err(Error::at(t.line, format!("aux code may not `{}` out of its block: erasing it would change the program", t.text)));
        }
        self.check_tokens_scope(tokens)?;
        for (i, t) in tokens.iter().enumerate() {
            let assigned = tokens.get(i + 1).is_some_and(|n| ASSIGNMENT_OPS.contains(&n.text.as_str()));
            let free = i == 0 || !matches!(tokens[i - 1].text.as_str(), "." | "::" | "let" | "mut");
            if assigned && free && t.is_ident() && self.info.real_locals.contains(&t.text) && !self.info.aux_locals.contains(&t.text) {
                return Err(Error::at(t.line, format!("aux code assigns real variable `{}`", t.text)));
            }
            if assigned && free && (self.symbols.atomics.contains_key(&t.text) || self.symbols.mutexes.contains_key(&t.text)) {
                return Err(Error::at(t.line, format!("aux code assigns shared variable `{}`", t.text)));
            }
            if assigned && free && self.held(&t.text).is_some() {
                return Err(Error::at(t.line, format!("aux code assigns through the guard `{}`", t.text)));
            }
        }
        Ok(())
    }

    fn place(&self, place: &Place, line: u32) -> Result<()> {
        let Some((_, is_array)) = self.symbols.atomics.get(&place.name) else {
            return Err(Error::at(line, format!("`{}` is not a shared atomic", place.name)));
        };
        match (&place.index, is_array) {
            (Some(index), true) => self.real(index),
            (None, false) => Ok(()),
            (Some(_), false) => Err(Error::at(line, format!("`{}` is not an array", place.name))),
            (None, true) => Err(Error::at(line, format!("`{}` is an array: index it", place.name))),
        }
    }

    fn leveled_lock(&self) -> Option<&Held> {
        self.locks.iter().find(|h| h.level.is_some())
    }

    fn not_under_level(&self, what: &str, line: u32) -> Result<()> {
        match self.leveled_lock() {
            Some(held) => Err(Error::at(
                line,
                format!("{what} while holding `{}`, a leveled lock: a leveled lock is held only across steps that cannot block", held.lock),
            )),
            None => Ok(()),
        }
    }

    fn op(&mut self, op: &Op, line: u32) -> Result<()> {
        if let Some(place) = op.place() {
            self.place(place, line)?;
        }
        match op {
            Op::Load { until, .. } => {
                if let Some((var, cond)) = until {
                    self.not_under_level("`load .. until` waits", line)?;
                    self.scoped(std::slice::from_ref(var), |s| s.real(cond))?;
                }
                Ok(())
            }
            Op::Store { value, .. } | Op::Swap { value, .. } | Op::Fetch { value, .. } => self.real(value),
            Op::Cas { old, new, .. } => {
                self.real(old)?;
                self.real(new)
            }
            Op::Fence { .. } => Ok(()),
            Op::Choose(range) => self.real(range),
        }
    }

    fn stmts(&mut self, stmts: &[Stmt]) -> Result<()> {
        for s in stmts {
            self.stmt(s)?;
        }
        Ok(())
    }

    fn message_type(&self, line: u32, what: &str) -> Result<String> {
        match &self.proc.mailbox {
            Some(mailbox) => Ok(render(&mailbox.message)),
            None => Err(Error::at(line, format!("{what} needs a mailbox: declare `{} mailbox<M>`", self.proc.name))),
        }
    }

    fn receive(&mut self, s: &Stmt, arms: &[ReceiveArm], timeout: &Option<Timeout>) -> Result<()> {
        let message = self.message_type(s.line, "`receive`")?;
        self.not_under_level("`receive` waits", s.line)?;
        let linear = !is_droppable(self.program, &message);
        for arm in arms {
            if arm.from.is_some() && self.proc.mailbox.as_ref().is_some_and(|m| m.unordered) {
                return Err(Error::at(arm.line, format!("`from` needs the sender, which `{}`'s unordered mailbox does not keep", self.proc.name)));
            }
            if linear && arm.pattern.iter().any(|t| t.is("..") || t.is("_")) {
                return Err(Error::at(
                    arm.line,
                    format!("`{message}` is linear, so an arm must consume every field: this pattern discards some with `_` or `..` (derive `Copy` or implement `Drop` to allow it)"),
                ));
            }
            let mut extra = crate::rename::binders(&arm.pattern);
            if let Some(from) = &arm.from {
                extra.push(from.clone());
            }
            self.scoped(&extra, |s| {
                if let Some(guard) = &arm.guard {
                    s.real(guard)?;
                }
                if arm.total || s.proc.total {
                    s.total(&arm.body, arm.line)?;
                }
                s.stmts(&arm.body)
            })?;
        }
        if self.proc.total {
            self.exhaustive(arms, timeout, &message, s.line)?;
        }
        if let Some(timeout) = timeout {
            if let Some(duration) = &timeout.duration {
                self.real(duration)?;
            }
            self.scoped(&[], |s| s.stmts(&timeout.body))?;
        }
        Ok(())
    }

    /// `#[total]`: every receive handles every variant of its message type with an arm that has no
    /// guard, or has an unguarded catch-all.
    fn exhaustive(&self, arms: &[ReceiveArm], timeout: &Option<Timeout>, message: &str, line: u32) -> Result<()> {
        let covered: Vec<Option<String>> = arms.iter().filter(|a| a.guard.is_none()).flat_map(|a| arm_covers(&a.pattern)).collect();
        if covered.contains(&None) || timeout.is_some() {
            return Ok(());
        }
        let Some(variants) = enum_variants(self.program, message) else {
            return Err(Error::at(line, format!("`#[total]` `{}`: this receive needs a catch-all arm, since `{message}` is not an enum in this file", self.proc.name)));
        };
        if let Some(missing) = variants.iter().find(|v| !covered.contains(&Some((*v).clone()))) {
            return Err(Error::at(
                line,
                format!("`#[total]` `{}`: this receive has no unguarded arm for `{message}::{missing}`", self.proc.name),
            ));
        }
        Ok(())
    }

    /// `#[total]`: every lock taken in `body` has a level.
    fn total(&self, body: &[Stmt], line: u32) -> Result<()> {
        let mut unleveled = None;
        walk(body, &mut |s| {
            if let StmtKind::Lock { lock, .. } = &s.kind {
                if self.symbols.mutexes.get(lock).is_some_and(|(_, level)| level.is_none()) {
                    unleveled.get_or_insert((lock.clone(), s.line));
                }
            }
        });
        match unleveled {
            Some((lock, at)) => Err(Error::at(at, format!("`#[total]` code (from line {line}) takes `{lock}`, which has no level"))),
            None => Ok(()),
        }
    }

    fn stmt(&mut self, s: &Stmt) -> Result<()> {
        match &s.kind {
            StmtKind::Let { name, aux: true, rhs: Rhs::Expr(e), .. } => {
                self.aux(e)?;
                if name != "_" {
                    if let Some(frame) = self.scopes.last_mut() {
                        frame.insert(name.clone());
                    }
                }
                Ok(())
            }
            StmtKind::Let { name, rhs: Rhs::Expr(e), .. } => {
                self.real(e)?;
                if name.starts_with("__at_") || name.starts_with("__dg_units_") {
                    self.indexes.insert(name.clone(), crate::discipline::uncast(e));
                }
                if name != "_" {
                    if let Some(frame) = self.scopes.last_mut() {
                        frame.insert(name.clone());
                    }
                }
                Ok(())
            }
            StmtKind::Let { name, rhs: Rhs::Op(op), .. } => {
                self.op(op, s.line)?;
                if name != "_" {
                    if let Some(frame) = self.scopes.last_mut() {
                        frame.insert(name.clone());
                    }
                }
                Ok(())
            }
            StmtKind::OpStmt(op) => self.op(op, s.line),
            StmtKind::Assign { name, op } => {
                self.check_hoisted_scope(name, s.line)?;
                if self.info.aux_locals.contains(name) {
                    return Err(Error::at(s.line, format!("aux `{name}` cannot receive a real atomic result")));
                }
                self.op(op, s.line)
            }
            StmtKind::Lock { guard, lock, index, until, body } => {
                let Some((_, level)) = self.symbols.mutexes.get(lock) else {
                    return Err(Error::at(s.line, format!("`{lock}` is not a shared Mutex")));
                };
                match (index, self.symbols.lock_arrays.contains(lock)) {
                    (Some(_), false) => return Err(Error::at(s.line, format!("`{lock}` is not an array"))),
                    (None, true) => return Err(Error::at(s.line, format!("`{lock}` is an array of locks: index it"))),
                    (Some(index), true) => self.real(index)?,
                    (None, false) => {}
                }
                let taking = guard.starts_with(crate::discipline::ACQUIRE);
                let pooled = taking || guard.starts_with(crate::discipline::RELEASE);
                if self.program.discipline.semaphores.contains_key(lock) != pooled {
                    return Err(Error::at(s.line, match pooled {
                        true => format!("`acquire {lock}`: `{lock}` is not a `Semaphore`"),
                        false => format!("`{lock}` is a `Semaphore`: hold its units with `acquire {lock} {{ .. }}`"),
                    }));
                }
                if index.is_none() && self.locks.iter().any(|h| h.lock == *lock) {
                    return Err(Error::at(s.line, match taking {
                        true => format!("`acquire {lock}` while this process holds units of `{lock}`: it would wait for itself"),
                        false => format!("`{lock}` is already locked here: it would deadlock"),
                    }));
                }
                if let Some(effect) = self.blocking_effect(lock, body) {
                    self.not_held_across(effect, s.line)?;
                }
                let written = index.as_ref().and_then(|i| self.written_index(i));
                if let Some(outer) = self.locks.iter().filter_map(|h| h.level.map(|l| (l, &h.lock))).min() {
                    match level {
                        None => {
                            return Err(Error::at(s.line, format!("`{lock}` has no level, and is taken while holding `{}`, which has one", outer.1)))
                        }
                        Some(inner) if *inner == outer.0 && outer.1 == lock && index.is_some() => self.ascends(lock, written.as_ref(), s.line)?,
                        Some(inner) if *inner >= outer.0 => {
                            return Err(Error::at(
                                s.line,
                                format!("`{lock}` (level {inner}) is taken while holding `{}` (level {}): a nested lock must have a strictly lower level", outer.1, outer.0),
                            ))
                        }
                        Some(_) => {}
                    }
                }
                if let Some(cond) = until {
                    // A semaphore's wait is a leveled acquisition, ordered as a nested lock is.
                    if !taking && lock == "__host" {
                        self.host_wait(guard, s.line)?;
                    } else if !taking {
                        self.not_under_level("`lock .. until` waits", s.line)?;
                    }
                    self.scoped(std::slice::from_ref(guard), |s| s.real(cond))?;
                }
                if self.proc.total && level.is_none() {
                    return Err(Error::at(s.line, format!("`#[total]` `{}` takes `{lock}`, which has no level", self.proc.name)));
                }
                // The index serves as evidence of order only while nothing in the body changes it.
                let index = written.filter(|w| !crate::discipline::rebinds(body, w));
                self.locks.push(Held { guard: guard.clone(), lock: lock.clone(), level: *level, index });
                let result = self.scoped(&[], |s| s.stmts(body));
                self.locks.pop();
                result
            }
            StmtKind::Send { target, message, .. } => {
                if let Some(first) = target.first() {
                    if let Some(sym) = self.symbols.procs.get(&first.text) {
                        if sym.message.is_none() {
                            return Err(Error::at(s.line, format!("`{}` has no mailbox, so nothing can be sent to it", first.text)));
                        }
                    }
                }
                self.real(target)?;
                self.real(message)
            }
            StmtKind::Receive { arms, timeout, .. } => self.receive(s, arms, timeout),
            StmtKind::Goto(_) => unreachable!("the parser resolves goto"),
            StmtKind::Aux(tokens) => {
                self.aux(tokens)?;
                self.bind_let(tokens);
                Ok(())
            }
            StmtKind::Rust(e) => {
                self.real(e)?;
                self.bind_let(e);
                Ok(())
            }
            StmtKind::Label(_) | StmtKind::Pause => Ok(()),
            StmtKind::Start { proc, member } => {
                let Some(sym) = self.symbols.procs.get(proc) else {
                    return Err(Error::at(s.line, format!("`start {proc}`: no proc or machine of that name")));
                };
                if !sym.dormant {
                    return Err(Error::at(s.line, format!("`start {proc}`: only a `dormant` process is started")));
                }
                if member.is_some() != sym.indexed {
                    return Err(Error::at(s.line, format!("`start {proc}` names {} member", if sym.indexed { "one" } else { "no" })));
                }
                member.as_ref().map_or(Ok(()), |m| self.real(m))
            }
            StmtKind::If { cond, then, otherwise } => {
                if s.needs_lowering() && cond.first().is_some_and(|t| t.is("let")) {
                    return Err(Error::at(s.line, "`if let` may not contain an interleaving point here (checker limit): use `match`"));
                }
                let cond_binders = if cond.first().is_some_and(|t| t.is("let")) {
                    if let Some(eq) = cond.iter().position(|t| t.is("=")) {
                        self.real(&cond[eq + 1..])?;
                        crate::rename::binders(&cond[1..eq])
                    } else {
                        self.real(cond)?;
                        Vec::new()
                    }
                } else {
                    self.real(cond)?;
                    Vec::new()
                };
                let known = crate::discipline::conjuncts(cond).into_iter().filter(|c| !crate::discipline::rebinds(then, c)).count();
                self.facts.extend(crate::discipline::conjuncts(cond).into_iter().filter(|c| !crate::discipline::rebinds(then, c)));
                let decided = crate::formal::dormant::decide(cond, self.held);
                let dead = self.dead;
                self.dead += usize::from(decided == Some(false));
                let result = self.scoped(&cond_binders, |s| s.stmts(then));
                self.dead = dead;
                self.facts.truncate(self.facts.len() - known);
                result?;
                if let Some(o) = otherwise {
                    self.dead += usize::from(decided == Some(true));
                    let result = self.scoped(&[], |s| s.stmts(o));
                    self.dead = dead;
                    result?;
                }
                Ok(())
            }
            StmtKind::While { cond, body } => {
                self.real(cond)?;
                self.scoped(&[], |s| s.looped(body))
            }
            StmtKind::Loop { body } => self.scoped(&[], |s| s.looped(body)),
            StmtKind::For { var, iter, body } => {
                self.real(iter)?;
                self.scoped(std::slice::from_ref(var), |s| s.looped(body))
            }
            StmtKind::Match { scrutinee, arms, .. } => {
                self.real(scrutinee)?;
                for (head, body) in arms {
                    let (pat, guard) = arm_parts(head);
                    let extra = crate::rename::binders(&pat);
                    self.scoped(&extra, |s| {
                        if let Some(guard) = &guard {
                            s.real(guard)?;
                        }
                        s.stmts(body)
                    })?;
                }
                Ok(())
            }
            StmtKind::Block(body) => match crate::discipline::acquired(body) {
                Some((pool, n, held)) => self.acquire(&body[0], pool, n, held, &body[2]),
                None => self.scoped(&[], |s| s.stmts(body)),
            },
            StmtKind::Break | StmtKind::Continue => {
                if self.loops == 0 {
                    Err(Error::at(s.line, "`break`/`continue` outside a loop"))
                } else {
                    Ok(())
                }
            }
            StmtKind::Return => Ok(()),
        }
    }

    /// `acquire POOL(K) { HELD }`: the lock that takes the units, then `HELD` with the units held at
    /// the semaphore's level, then the lock that gives them back.
    fn acquire(&mut self, take: &Stmt, pool: &str, n: &str, held: &[Stmt], give: &Stmt) -> Result<()> {
        let capacity = self.program.discipline.semaphores.get(pool).and_then(|c| crate::discipline::count(self.program, c));
        let units = self.indexes.get(&crate::discipline::units_local(n)).and_then(|u| crate::discipline::count(self.program, u));
        if let (Some(capacity), Some(units), 0) = (capacity, units, self.dead) {
            if units > capacity {
                return Err(Error::at(take.line, format!("`acquire {pool}({units})` waits for more units than `{pool}` has ({capacity}): it would wait forever")));
            }
        }
        self.stmt(take)?;
        if let Some(out) = held.iter().find(|s| s.escapes(0)) {
            return Err(Error::at(out.line, format!("this leaves the block that holds units of `{pool}` (checker limit): the units are given back only at the block's end")));
        }
        let level = self.symbols.mutexes.get(pool).and_then(|(_, l)| *l);
        self.locks.push(Held { guard: String::new(), lock: pool.into(), level, index: None });
        let result = self.scoped(&[], |s| s.stmts(held));
        self.locks.pop();
        result?;
        self.stmt(give)
    }

    /// The effect whose call `lock` and its body are, if it is `blocking`: an effect's call is a
    /// step under the lock of its spec's state (src/parser/effects.rs).
    fn blocking_effect(&self, lock: &str, body: &[Stmt]) -> Option<&Effect> {
        let program = self.program;
        let mut found = None;
        walk(body, &mut |s| {
            for tokens in s.tokens() {
                for t in tokens {
                    let named = t.text.strip_prefix("__dg_eff_").and_then(|n| n.strip_suffix("_take"));
                    if let Some(e) = named.and_then(|n| program.effects.iter().find(|e| e.name == n && e.spec == lock)) {
                        found = found.or(Some(e));
                    }
                }
            }
        });
        found.filter(|e| e.blocking)
    }

    /// A wait of the host forms (src/parser/host.rs), which its guard names, under the locks held here:
    /// `__hs` a timed wait (`sleep for D`, `wait .. for D`), which ends when the clock reaches it, legal
    /// under a lock that says `held across sleep`; `__hb_E` the ticks of a `blocking for D` effect, legal
    /// under a lock that says `held across E`; `__hq` a semaphore's timed acquire, ordered by the
    /// semaphore's lock; `__hj_POOL` a join, legal when POOL's jobs keep below every lock held. Any
    /// other is a wait that may not end, refused under a leveled lock.
    fn host_wait(&self, guard: &str, line: u32) -> Result<()> {
        if self.leveled_lock().is_none() || guard.starts_with("__hq") {
            return Ok(());
        }
        if guard.starts_with("__hs") {
            return self.held_across_time("sleep", "a timed wait (`sleep for D`, `wait .. for D`)", line);
        }
        if let Some(name) = guard.strip_prefix("__hb_") {
            if let Some(effect) = self.program.effects.iter().find(|e| e.name == name) {
                return self.not_held_across(effect, line);
            }
        }
        if let Some(pool) = guard.strip_prefix("__hj_") {
            return self.join_under_level(pool, line);
        }
        self.not_under_level("this waits (`wait` without a timeout, `deactivate`)", line)
    }

    /// Every leveled lock held says `held across WHAT`: time passes in `doing` while they are held.
    fn held_across_time(&self, what: &str, doing: &str, line: u32) -> Result<()> {
        let Some(held) = self.locks.iter().rev().find(|h| h.level.is_some() && !self.program.discipline.held_across(&h.lock, what)) else { return Ok(()) };
        Err(Error::at(
            line,
            format!(
                "{doing} while holding `{}`, a leveled lock: time passes while it is held. To hold it across the wait on purpose, declare `{}` with `held across {what} \"WHY\"`",
                held.lock, held.lock
            ),
        ))
    }

    /// `join POOL` while leveled locks are held. It waits for POOL's jobs to end, so it extends the
    /// joiner's chain of acquisitions by theirs: legal when every lock a job takes is leveled and
    /// strictly below every lock held here, no job waits but for such a lock (a semaphore's units),
    /// the clock (a timed wait or a `blocking for D` effect, which each held lock must say `held
    /// across`), and no job calls a blocking effect that a held lock does not say `held across`. Then
    /// the key of the join sits just below the held keys and above every key a job takes, and the S6
    /// argument goes through (docs/syntax-v3.md).
    fn join_under_level(&self, pool: &str, line: u32) -> Result<()> {
        let Some(worker) = self.program.procs.iter().find(|p| p.name == format!("{pool}_worker")) else { return Ok(()) };
        let (floor, under) = self.locks.iter().filter_map(|h| h.level.map(|l| (l, h.lock.clone()))).min().expect("a leveled lock is held");
        let refuse = |why: String, at: u32| Error::at(line, format!("`join {pool}` while holding `{under}` (level {floor}): {why} (line {at}). A join under a leveled lock waits only for jobs that take locks below every lock held and do not wait otherwise"));
        let mut found: Option<Error> = None;
        crate::ast::walk(&worker.body, &mut |s| {
            if found.is_some() {
                return;
            }
            match &s.kind {
                StmtKind::Lock { guard, lock, until, body, .. } => {
                    if lock == "__host" {
                        if until.is_none() || guard.starts_with("__hw") || guard.starts_with("__hq") {
                            return;
                        }
                        let ok = if guard.starts_with("__hs") {
                            self.held_across_time("sleep", &format!("a job of `{pool}` sleeps or waits with a timeout, and `join {pool}` waits for it"), line).err()
                        } else if let Some(e) = guard.strip_prefix("__hb_").and_then(|n| self.program.effects.iter().find(|e| e.name == n)) {
                            self.not_held_across(e, line).err()
                        } else {
                            Some(refuse(format!("a job of `{pool}` waits without a timeout (`wait`, `join` or `deactivate`)"), s.line))
                        };
                        found = ok;
                        return;
                    }
                    if let Some(effect) = self.program.effects.iter().find(|e| e.spec == *lock && mentions(body, &format!("__dg_eff_{}_take", e.name))) {
                        if until.is_some() {
                            found = Some(refuse(format!("a job of `{pool}` calls `{}`, which `waits`", effect.name), s.line));
                        } else if effect.blocking {
                            found = self.not_held_across(effect, line).err().map(|_| refuse(format!("a job of `{pool}` calls the blocking effect `{}`, and `{under}` does not say `held across {}`", effect.name, effect.name), s.line));
                        }
                        return;
                    }
                    match self.symbols.mutexes.get(lock).and_then(|(_, l)| *l) {
                        None => found = Some(refuse(format!("a job of `{pool}` takes `{lock}`, which has no level"), s.line)),
                        Some(l) if l >= floor => found = Some(refuse(format!("a job of `{pool}` takes `{lock}` (level {l}), not below `{under}`"), s.line)),
                        Some(_) if until.is_some() && !guard.starts_with(crate::discipline::ACQUIRE) => {
                            found = Some(refuse(format!("a job of `{pool}` waits on `{lock}` with `until`"), s.line))
                        }
                        Some(_) => {}
                    }
                }
                StmtKind::Receive { .. } => found = Some(refuse(format!("a job of `{pool}` receives"), s.line)),
                StmtKind::OpStmt(Op::Load { until: Some(_), .. }) | StmtKind::Assign { op: Op::Load { until: Some(_), .. }, .. } => {
                    found = Some(refuse(format!("a job of `{pool}` waits with `load .. until`"), s.line))
                }
                _ => {}
            }
        });
        found.map_or(Ok(()), Err)
    }

    /// No leveled lock or semaphore that does not say `held across EFFECT` is held here.
    fn not_held_across(&self, effect: &Effect, line: u32) -> Result<()> {
        let Some(held) = self.locks.iter().rev().find(|h| h.level.is_some() && !self.program.discipline.held_across(&h.lock, &effect.name)) else { return Ok(()) };
        let what = if self.program.discipline.semaphores.contains_key(&held.lock) { "units of the semaphore" } else { "the leveled lock" };
        Err(Error::at(
            line,
            format!(
                "the blocking effect `{}` is called while holding {what} `{}`: a leveled lock is held only across steps that cannot block. To hold it across `{}` on purpose, declare `{}` with `held across {} \"WHY\"`",
                effect.name, held.lock, effect.name, held.lock, effect.name
            ),
        ))
    }

    /// The index expression as written, from the local that the parser put it in.
    fn written_index(&self, index: &Tokens) -> Option<Tokens> {
        match index.as_slice() {
            [local] => self.indexes.get(&local.text).cloned(),
            _ => None,
        }
    }

    /// An element of `lock`, an array at the level of the lowest lock held, is taken while its own
    /// elements are held: legal only for an `ascending` array, at an index evidently above the last
    /// element taken.
    fn ascends(&self, lock: &str, inner: Option<&Tokens>, line: u32) -> Result<()> {
        if !self.program.discipline.ascending.contains(lock) {
            return Err(Error::at(
                line,
                format!("an element of `{lock}` is taken while holding another: the elements of a leveled array are held one at a time, unless it is declared `ascending` and they are taken in ascending index order"),
            ));
        }
        let outer = self.locks.iter().rev().find(|h| h.lock == lock).and_then(|h| h.index.as_ref());
        match (outer, inner) {
            (Some(outer), Some(inner)) if crate::discipline::evidently_below(outer, inner, &self.facts) => Ok(()),
            _ => Err(Error::at(
                line,
                format!(
                    "`{lock}` is `ascending`, and this element's index is not evidently above the one held: write it `OUTER + K` with a literal K > 0, or take it inside `if OUTER < INNER {{ .. }}` (nothing in between may change either index)"
                ),
            )),
        }
    }

    fn looped(&mut self, body: &[Stmt]) -> Result<()> {
        self.loops += 1;
        let result = self.stmts(body);
        self.loops -= 1;
        result
    }
}

#[test]
fn tuple_parameters_end_at_the_closure_boundary() {
    let tokens = crate::lexer::lex("items.map(|(slot, _)| f(*slot, 1)).chain(slot)").unwrap();
    let free: Vec<&str> = scoped_free_identifiers(&tokens).into_iter().map(|t| t.text.as_str()).collect();
    assert_eq!(free, ["items", "f", "slot"]);
}

#[test]
fn scoped_free_identifiers_track_nested_closures_and_rust_patterns() {
    let free_of = |src: &str| {
        let tokens = crate::lexer::lex(src).unwrap();
        scoped_free_identifiers(&tokens).into_iter().map(|t| t.text.as_str().to_owned()).collect::<Vec<_>>()
    };
    assert_eq!(
        free_of("(|a: MyTy| move |(b, S { c, d: (e, _) }), f @ [g, ..]| { a + b + c + e + f[0] + g }) + a + b + c + e + f + g"),
        ["a", "b", "c", "e", "f", "g"]
    );
    assert_eq!(
        free_of("|a: MyTy| move |(b, S { c, d: (e, _) }), f @ [g, ..]| { a + b + c + e + f[0] + g } + a + b"),
        ["b"]
    );
    assert_eq!(free_of("let x = x + 1; x"), ["x"]);
    assert_eq!(free_of("if let Some((p, q)) = opt { p + q } else { p }"), ["opt", "p"]);
    assert_eq!(free_of("match m { Ok(v @ (a, b)) if a > 0 => v.0 + b, Err(e) => a + e }"), ["m", "a"]);
    assert_eq!(free_of("match m { Ok(v) if guard_var > 0 => v, _ => 0 }"), ["m", "guard_var"]);
    assert_eq!(free_of("for (k, v) in map { k + v } + k"), ["map", "k"]);
    assert_eq!(free_of("a | b | c"), ["a", "b", "c"]);
}

#[test]
fn infers_arithmetic_with_leading_parens_and_literals_but_not_shift_rhs() {
    let symbols = Symbols {
        procs: BTreeMap::new(),
        atomics: BTreeMap::new(),
        mutexes: BTreeMap::new(),
        lock_arrays: BTreeSet::new(),
        auxes: BTreeMap::new(),
        params: BTreeMap::from([("PER".into(), "u64".into())]),
        consts: BTreeMap::new(),
        fn_returns: BTreeMap::new(),
        weak: BTreeSet::new(),
        havoc: BTreeSet::new(),
        message_types: Vec::new(),
    };
    let types = BTreeMap::from([("p".into(), "usize".into()), ("n".into(), "u64".into()), ("x".into(), "u32".into())]);
    let check = |expr: &str, s: &Symbols, t: &BTreeMap<String, String>| {
        infer(&crate::lexer::lex(expr).unwrap(), s, t)
    };
    assert_eq!(check("(p as u64) * 10 + n + 1", &symbols, &types).as_deref(), Some("u64"));
    assert_eq!(check("1 + n", &symbols, &types).as_deref(), Some("u64"));
    assert_eq!(check("2 * PER", &symbols, &types).as_deref(), Some("u64"));
    assert_eq!(check("(x + 1) << 2", &symbols, &types).as_deref(), Some("u32"));
    assert_eq!(check("1 << n", &symbols, &types), None);
}

#[test]
fn rejects_fn_main_and_closure_in_lock_until() {
    let with_main = crate::parser::parse(crate::lexer::lex("fn main() {}").unwrap()).unwrap();
    let err = analyze(&with_main).err().unwrap();
    assert!(err.message.contains("cannot define `fn main()`") && err.message.contains("proc"), "{}", err.message);

    let lock_closure = crate::parser::parse(crate::lexer::lex("shared buf: Mutex<Vec<u64>> = Vec::new(); proc p { lock b = buf until |b| b.len() > 0 {} }").unwrap());
    let err = lock_closure.err().unwrap();
    assert!(err.message.contains("boolean expression") && err.message.contains("not a closure"), "{}", err.message);
}

#[test]
fn reports_all_missing_type_annotations_in_one_pass() {
    let src = "\
shared x: u64 = 0;
proc p {
    let a = ext();
    store x = 1;
    let b = ext();
    store x = 2;
}
proc q {
    let c = ext();
    store x = 3;
}
";
    let prog = crate::parser::parse(crate::lexer::lex(src).unwrap()).unwrap();
    let err = analyze(&prog).err().expect("missing types should fail sema");
    assert!(err.message.contains("`let a`"), "missing `let a`: {}", err.message);
    assert!(err.message.contains("`let b`"), "missing `let b`: {}", err.message);
    assert!(err.message.contains("`let c`"), "missing `let c`: {}", err.message);
}

/// Whether a statement of `body` names `word`.
fn mentions(body: &[Stmt], word: &str) -> bool {
    let mut found = false;
    walk(body, &mut |s| found |= s.tokens().iter().any(|t| t.iter().any(|t| t.is(word))));
    found
}
