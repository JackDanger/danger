//! Which passes of the MIR explorer stand.
//!
//! A failure it reports is a real run, but a pass says only that it found none, and it may not have
//! run everything. So a pass stands only for a toolchain whose report names the [`VERSION`] that the
//! test `mir_agrees` compared with runs of its own, and only for a model made of what that test's
//! random programs contain. Everything else is refused by name.
//!
//! The matches here have no `..` and no `_`, so that a new construct does not compile until somebody
//! decides. Add one to the list only with the random programs that have it.

use crate::ast::{
    Action, AuxGlobal, Handler, Mailbox, Monitor, Op, Ordering, Proc, Program, Property, ReceiveArm, Refines, Rhs, RustItem, Shared, SharedKind, Spec, Stmt, StmtKind, Temporal, Timeout,
    Tokens, Var,
};
use crate::backend::ExploreOutput;
use crate::lexer::{lex, Kind, Token};
use crate::Invocation;
use std::path::Path;

/// The line in which the explorer says how it runs a model. Its number changes with every change to
/// the steps of a model, to what its claims see or to what its operations may do.
const VERSION: &str = "- this explorer runs models by version 5 of Danger's rules";

/// Why a pass is withheld, how that comes about, and what to do instead.
pub(crate) struct Withheld {
    pub why: String,
    pub how: &'static str,
    pub next: String,
}

/// Why a pass over `program`, whose file is `file` with `text` in it, does not stand, if it does not.
pub(crate) fn withheld(output: &ExploreOutput, program: &Program, file: &Path, text: &str, is_spec: bool, inv: &Invocation) -> Option<Withheld> {
    let why = if output.stdout.lines().any(|l| l.trim() == VERSION) {
        let construct = option(&inv.passthrough).or_else(|| is_spec.then(|| "a `spec`".to_owned())).or_else(|| uncovered(program))?;
        format!("{construct} is not among what the installed MIR explorer was compared on")
    } else {
        "the installed MIR explorer has not passed the comparison that a pass rests on".to_owned()
    };
    let next = if program.unwinds {
        "model what follows the panic without `#![panic(unwind)]`, and check that with --explorer local"
    } else if stands_alone(program, file, text) {
        "check again with --explorer local"
    } else {
        "move what the claims are about into a model that calls nothing outside its file, and check that with --explorer local"
    };
    Some(Withheld { why, how: "It may not run every schedule. A failure that it finds is real.", next: next.to_owned() })
}

/// Whether the local checker can run the model: it calls nothing outside its file, and nothing
/// in it needs the MIR explorer. A module with a `#[path]` below the model's folder is part of it.
pub(crate) fn stands_alone(program: &Program, file: &Path, text: &str) -> bool {
    let stays = |text: &str| lex(text).is_ok_and(|tokens| !leaves_file(&tokens));
    // A `use` of another `.dg` file is written in before the file is read, so it is part of it.
    let stays_here = lex(text).ok().and_then(|tokens| crate::imports::resolve(tokens, file).ok()).is_some_and(|tokens| !leaves_file(&tokens));
    let part = |item: &RustItem| match &item.module_source {
        Some(text) => stays(text),
        None => item.keyword != "mod" || !item.body.last().is_some_and(|t| t.is(";")),
    };
    crate::cargo::models::reason(program).is_none() && stays_here && crate::helpers::with_sources(program, file).is_ok_and(|p| p.rust_items.iter().all(part))
}

/// The macros that a file has without its crate: Rust's, and Danger's `fresh!`.
const MACROS: &[&str] = &[
    "assert", "assert_eq", "assert_ne", "cfg", "concat", "debug_assert", "debug_assert_eq", "debug_assert_ne", "eprint", "eprintln", "format", "fresh", "line",
    "log", "macro_rules", "matches", "panic", "print", "println", "stringify", "thread_local", "todo", "unimplemented", "unreachable", "vec", "write",
    "writeln",
];

/// Whether a path or a macro comes from the crate or from a dependency.
fn leaves_file(tokens: &[Token]) -> bool {
    const KNOWN: &[&str] = &["std", "core", "alloc", "self", "bool", "char", "str"];
    let text = |k: usize| tokens.get(k).map_or("", |t| t.text.as_str());
    let number = |t: &str| t.strip_prefix(['u', 'i', 'f']).is_some_and(|n| n == "size" || n.parse::<u8>().is_ok());
    let after = |word: &str, name: &str| tokens.windows(2).any(|w| w[0].is(word) && w[1].is(name));
    let made = |name: &str| tokens.windows(3).any(|w| w[0].is("macro_rules") && w[1].is("!") && w[2].is(name));
    (0..tokens.len()).filter(|k| tokens[*k].is_ident()).any(|k| {
        let name = text(k);
        let starts = k == 0 || text(k - 1) != "::";
        let path = text(k + 1) == "::" && starts && name.starts_with(char::is_lowercase) && !KNOWN.contains(&name) && !number(name) && !after("mod", name);
        let other = name == "extern" && text(k + 1) == "crate";
        let calls = text(k + 1) == "!" && matches!(text(k + 2), "(" | "[" | "{") && starts && !["if", "while", "match", "return", "in"].contains(&name);
        path || other || calls && !MACROS.contains(&name) && !made(name)
    })
}

/// Whether Rust code has Danger's `choose`, as a call or an import. A method, and a function that
/// the file defines, are others of that name.
pub(crate) fn chooses(tokens: &[Token]) -> bool {
    let before = |k: usize, back: usize| k.checked_sub(back).map_or("", |at| tokens[at].text.as_str());
    let named = |k: usize| tokens[k].is("choose") && !["fn", "."].contains(&before(k, 1));
    let dangers = |k: usize| before(k, 1) == "::" && before(k, 2) == "danger";
    let imports = tokens.windows(3).any(|w| w[0].is("danger") && w[1].is("::") && (w[2].is("{") || w[2].is("*")));
    (0..tokens.len()).any(|k| named(k) && (dangers(k) || imports))
}

/// An option of the explorer that the comparison does not run.
fn option(passthrough: &[String]) -> Option<String> {
    let mut given = passthrough.iter();
    while let Some(option) = given.next() {
        match option.as_str() {
            "--fine" => {}
            "--max-states" => _ = given.next(),
            other => return Some(format!("the option `{other}`")),
        }
    }
    None
}

/// Whether a pass over the program stands, given a toolchain that was compared.
pub(crate) fn covers(program: &Program) -> bool {
    uncovered(program).is_none()
}

/// What the model has that no random program does, in the words of its source.
fn uncovered(program: &Program) -> Option<String> {
    let Program {
        rust_items, not_inlined, shared, auxes, params, held: _, gated: _, variants, procs, invariants, transitions, lemmas: _, properties, relied, overtakes, fairness, specs, effects, refinements, monitors,
        models, expectations: _, acceptances: _, unwinds, placed: _, told: _, fine: _, fair: _, in_order: _, contracts, bindings, restarts, idle, spec_refinements, abstractions: _, recoveries, invariant_scopes, records, codes, names, shapes, covers, coverages, deprecations: _, discipline: _, emitted: _, requirements: _,
    } = &program.for_model();
    let named = |found: bool, what: &str| found.then(|| what.to_owned());
    let mut constants = Names::default();
    constants.extend(rust_items.iter().filter(|i| i.keyword == "const").filter_map(|i| i.name.as_ref()).chain(params.iter().map(|p| &p.name)));
    effects
        .first()
        .map(|e| format!("`effect {}`", e.name))
        .or_else(|| not_inlined.first().map(|e| format!("the call at line {}", e.line)))
        .or_else(|| params.iter().find(|p| !(TYPES.iter().any(|ty| matches!(p.ty.as_slice(), [one] if one.is(ty))) && counted(&p.value))).map(|p| format!("the type or the value of `param {}`", p.name)))
        .or_else(|| records.first().map(|r| format!("`record {}`", r.name)))
        .or_else(|| codes.first().map(|c| format!("`codes {}`", c.name)))
        .or_else(|| names.first().map(|n| format!("`names {}`", n.name)))
        .or_else(|| shapes.first().map(|(name, _)| format!("`shape {name}`")))
        .or_else(|| covers.first().map(|c| format!("`cover {}`", c.name)))
        .or_else(|| relied.first().map(|p| format!("the `leads_to` of a component, `{}`", p.name)))
        .or_else(|| named(!coverages.is_empty(), "a `coverage` table"))
        .or_else(|| variants.first().map(|v| format!("`variant {}`", v.name)))
        .or_else(|| transitions.first().map(|t| format!("`transition {}`", t.name)))
        .or_else(|| overtakes.first().map(|o| format!("the bypass bound `{}`", o.name)))
        .or_else(|| fairness.iter().find(|f| f.member.is_some()).map(|f| format!("the `fair` at line {} for one member", f.line)))
        .or_else(|| specs.iter().find_map(|s| spec(s, &constants)))
        .or_else(|| together(&program.for_model()))
        .or_else(|| named(*unwinds && !monitors.is_empty(), "a `monitor` beside `#![panic(unwind)]`"))
        .or_else(|| models.iter().find(|m| m.name.is_some() || !m.constraints.is_empty() || !m.values.iter().all(|(_, value)| counted(value))).map(|m| format!("the `model` block at line {}", m.line)))
        .or_else(|| contracts.first().map(|c| format!("the contract `{}`", c.name)))
        .or_else(|| bindings.first().map(|b| format!("the `binds` at line {}", b.line)))
        .or_else(|| recoveries.first().map(|r| format!("the `recovery` at line {}", r.line)))
        .or_else(|| restarts.as_ref().map(|r| format!("the `restarts` at line {}", r.line)))
        .or_else(|| idle.first().map(|p| format!("`idle` on `{p}`")))
        .or_else(|| spec_refinements.first().map(|r| format!("`refines {} from {}`", r.spec, r.from.as_deref().unwrap_or_default())))
        .or_else(|| invariant_scopes.first().map(|(name, _)| format!("the scope of `{name}`")))
        .or_else(|| rust_items.iter().find_map(item))
        .or_else(|| shared.iter().find_map(word))
        .or_else(|| auxes.iter().filter(|a| !monitors.iter().any(|m| m.name == a.name)).find(|AuxGlobal { name: _, ty, init, line: _ }| !scalar(ty, init)).map(|a| format!("the type or the start of `{}`", a.name)))
        .or_else(|| {
            let mut names = Names::default();
            names.extend(shared.iter().map(|s| &s.name).chain(auxes.iter().map(|a| &a.name)).chain(procs.iter().map(|p| &p.name)));
            names.extend(rust_items.iter().filter(|i| i.keyword != "fn").flat_map(|i| &i.body).filter(|t| t.is_ident() && !TYPES.iter().any(|ty| t.is(ty))).map(|t| &t.text));
            names.extend(monitors.iter().map(|m| &m.name).chain(params.iter().map(|p| &p.name)));
            if let Some(found) = monitors.iter().find_map(|m| monitor(m, &mut names)) {
                return Some(found);
            }
            let functions: Vec<String> = rust_items.iter().filter(|i| i.keyword == "fn").filter_map(|i| Some(format!("{}(", i.name.as_ref()?))).collect();
            names.extend(&functions);
            if *unwinds {
                names.extend([&UNWINDS.to_owned()]);
            }
            let mut all = names.clone();
            for p in procs {
                let mut own = names.clone();
                if let Some(found) = process(p, &mut own) {
                    return Some(found);
                }
                all.extend(own.iter());
            }
            let claim = |name: &str, claimed: &Tokens| {
                let mut names = all.clone();
                names.extend([&CLAIMS.to_owned()]);
                names.extend(claimed.windows(3).filter(|w| w[0].is("|") && w[2].is("|")).map(|w| &w[1].text));
                names.extend(&bound(claimed));
                stray(claimed, &names).map(|found| format!("{found} in `{name}`"))
            };
            let live = |p: &Property| {
                let Property { name, forall, formula, decreases } = p;
                let one = |t: &Tokens| claim(name, t);
                named(forall.is_some(), &format!("the `for` of `{name}`")).or_else(|| match formula {
                    Temporal::Within { .. } => Some(format!("the bound on steps of `{name}`")),
                    _ => formula.parts().into_iter().chain(decreases).find_map(one),
                })
            };
            let maps = |r: &Refines| {
                let Refines { spec, fields, linearizable, from: _, line: _ } = r;
                if !linearizable.is_empty() {
                    return Some(format!("the linearization points of `{spec}`"));
                }
                let whole = |to: &Tokens| match to.as_slice() {
                    [one] => one.is_ident(),
                    [array, open, at, _] => array.is_ident() && open.is("[") && number(at),
                    [monitor, dot, field] => monitor.is_ident() && dot.is(".") && field.is_ident(),
                    _ => false,
                };
                named(!fields.iter().all(|(_, to)| whole(to)), &format!("what `refines {spec}` maps")).or_else(|| fields.iter().find_map(|(_, to)| claim(spec, to)))
            };
            invariants.iter().find_map(|i| claim(&i.name, &i.expr)).or_else(|| properties.iter().find_map(live)).or_else(|| refinements.iter().find_map(maps))
        })
}

/// A spec of one number, whose actions neither promise to happen nor claim anything.
fn spec(spec: &Spec, constants: &Names) -> Option<String> {
    let Spec { name, vars, actions, invariants, properties, covers, lemmas: _, normal, line: _ } = spec;
    if let Some(f) = normal {
        return Some(format!("`canonicalize {f}` of `{name}`"));
    }
    let said = |what: &str| Some(format!("{what} `spec {name}`"));
    let mut names = constants.clone();
    names.extend(vars.iter().map(|v| &v.name));
    if !matches!(vars.as_slice(), [Var { name: _, ty, init }] if scalar(ty, init)) {
        return said("the state of");
    }
    if !invariants.is_empty() || !properties.is_empty() || !covers.is_empty() {
        return said("a claim in");
    }
    actions.iter().find_map(|Action { name, fair, params, guard, body, .. }| {
        if fair.is_some() {
            return Some(format!("the `fair` of `{name}`"));
        }
        let mut names = names.clone();
        let found = params.iter().find_map(|(_, among)| stray(among, &names));
        names.extend(params.iter().map(|(param, _)| param));
        found.or_else(|| stray(guard.as_ref()?, &names)).or_else(|| stray(body, &names)).map(|found| format!("{found} in `{name}`"))
    })
}

/// What no random program has together: an ordering beside a lock, a mailbox or a claim about whole runs,
/// and one beside `seqcst`, unless each word has just one of them and every weak read acquires and every
/// weak write releases. Only then does the order in which the `seqcst` operations run have all that C++
/// allows.
fn together(program: &Program) -> Option<String> {
    let (mut blocks, mut weak, mut half) = (program.procs.iter().any(|p| p.mailbox.is_some()), None, None);
    let (mut strong, mut others) = (std::collections::BTreeSet::new(), std::collections::BTreeMap::new());
    for p in &program.procs {
        crate::ast::walk(&p.body, &mut |s| {
            blocks |= matches!(s.kind, StmtKind::Lock { .. } | StmtKind::Receive { .. });
            let Some((op, place)) = s.op().and_then(|op| Some((op, op.place()?))) else { return };
            let (order, whole) = match op {
                Op::Load { order, .. } => (order, order.acquires()),
                Op::Store { order, .. } => (order, order.releases()),
                Op::Swap { order, .. } | Op::Fetch { order, .. } => (order, order.acquires() && order.releases()),
                Op::Cas { success, failure, .. } => (success, success.acquires() && success.releases() && failure.acquires()),
                Op::Fence { .. } | Op::Choose(_) => return,
            };
            if *order == Ordering::SeqCst {
                strong.insert(place.name.clone());
                return;
            }
            let said = format!("a `@{}` at line {}", order.word(), s.line);
            if !whole {
                half.get_or_insert_with(|| said.clone());
            }
            others.entry(place.name.clone()).or_insert_with(|| said.clone());
            weak.get_or_insert(said);
        });
    }
    let runs = program.properties.first().map(|p| format!("the liveness property `{}`", p.name)).or_else(|| program.refinements.first().map(|r| format!("`refines {}`", r.spec)));
    let unfair = program.procs.iter().find(|p| p.unfair).map(|p| format!("`unfair` of `{}`", p.name)).or_else(|| program.fairness.first().map(|f| format!("the `fair` at line {}", f.line)));
    let hot = program.monitors.iter().find(|m| m.states.iter().any(|s| s.hot)).map(|m| format!("a `hot` state of `{}`", m.name));
    let whole = runs.or(unfair).or(hot);
    let beside = |what: Option<String>, other: &str| what.map(|what| format!("{what} beside {other}"));
    if blocks && !program.unwinds {
        return beside(weak, "a lock or a mailbox");
    }
    if program.unwinds {
        return beside(weak.or(whole), "`#![panic(unwind)]`");
    }
    weak.as_ref()?;
    let mixed = others.into_iter().find(|(word, _)| strong.contains(word)).map(|(_, said)| said);
    beside(whole, "a weak ordering").or_else(|| beside(half.filter(|_| !strong.is_empty()).or(mixed), "a sequentially consistent operation"))
}

/// The names that an expression may use, as it can neither call nor borrow them.
#[derive(Clone, Default)]
struct Names(std::collections::BTreeSet<String>);

/// Among the names of a claim, which may ask about processes and messages.
const CLAIMS: &str = "a claim";

/// Among the names of a program that unwinds.
const UNWINDS: &str = "an unwinding program";
/// The same in a `catch_unwind`, which would catch a failed assertion of `aux` code.
const CAUGHT: &str = "a caught panic";

const TYPES: &[&str] = &["u8", "u16", "u32", "u64", "usize", "bool"];

impl Names {
    fn extend<'a>(&mut self, names: impl IntoIterator<Item = &'a String>) {
        self.0.extend(names.into_iter().cloned());
    }

    /// Whether inlining a function gave this name, to a parameter as `function_parameter` or to a value.
    fn binds(&self, name: &str) -> bool {
        name.starts_with("__dg_op_") || self.0.iter().filter_map(|f| f.strip_suffix('(')).any(|f| name.strip_prefix(f).is_some_and(|rest| rest.starts_with('_')))
    }

    /// Whether there is a function to call.
    fn calls(&self) -> bool {
        self.0.iter().any(|name| name.ends_with('('))
    }

    fn iter(&self) -> impl Iterator<Item = &String> {
        self.0.iter()
    }
}

fn text(tokens: &Tokens) -> String {
    tokens.iter().map(|t| t.text.as_str()).collect::<Vec<_>>().join(" ")
}

fn number(token: &Token) -> bool {
    token.kind == Kind::Literal && token.text.parse::<u64>().is_ok()
}

fn value(token: &Token) -> bool {
    number(token) || token.is("true") || token.is("false")
}

fn plain_type(ty: &Tokens) -> bool {
    matches!(ty.as_slice(), [one] if TYPES.iter().any(|ty| one.is(ty)))
}

/// A number alone.
fn counted(value: &Tokens) -> bool {
    matches!(value.as_slice(), [one] if number(one))
}

fn scalar(ty: &Tokens, init: &Tokens) -> bool {
    plain_type(ty) && matches!(init.as_slice(), [one] if value(one))
}

/// A function of one expression or assignment over its parameters and the constants, which calls nothing.
/// One with operations stands inlined in the processes that call it.
fn function(body: &Tokens) -> Option<()> {
    let open = body.iter().position(|t| t.is("("))?;
    let close = crate::sugar::matching_close(body, open)?;
    let start = close + body[close..].iter().position(|t| t.is("{"))?;
    let result = &body[close + 1..start];
    let typed = |t: &[Token]| matches!(t, [ty] if TYPES.iter().any(|one| ty.is(one)));
    let mut names = Names::default();
    names.extend(body.iter().filter(|t| t.is_ident() && t.text.chars().all(|c| c.is_ascii_uppercase() || c == '_')).map(|t| &t.text));
    for param in crate::sugar::split_top(&body[open + 1..close], ",") {
        let [name, colon, ty @ ..] = param.as_slice() else { return None };
        let ty = match ty {
            [and, word, rest @ ..] if and.is("&") && word.is("mut") => rest,
            _ => ty,
        };
        if !colon.is(":") || !typed(ty) {
            return None;
        }
        names.extend([&name.text]);
    }
    let returns = result.is_empty() || matches!(result, [arrow, ty] if arrow.is("->") && typed(std::slice::from_ref(ty)));
    (open == 2 && returns && stray(&body[start..].to_vec(), &names).is_none()).then_some(())
}

/// A handler without each `goto STATE;`, which the parser writes as `{ __goto = Some(..); }`.
fn without_jumps(body: &Tokens) -> Tokens {
    let mut rest = Vec::new();
    let mut end = 0;
    for (at, t) in body.iter().enumerate() {
        if t.is("__goto") && body.get(at + 2).is_some_and(|t| t.is("Some")) {
            end = crate::sugar::matching_close(body, at + 3).map_or(body.len(), |close| close + 1);
        }
        if at >= end {
            rest.push(t.clone());
        }
    }
    rest
}

/// Its states' handlers, each over the fields of one message.
fn monitor(monitor: &Monitor, names: &mut Names) -> Option<String> {
    let Monitor { name, observes: _, vars, start: _, states, line: _ } = monitor;
    if let Some(var) = vars.iter().find(|v| !scalar(&v.ty, &v.init)) {
        return Some(format!("the type or the start of `{name}.{}`", var.name));
    }
    names.extend(vars.iter().map(|v| &v.name));
    states.iter().find_map(|state| {
        let said = |found: String| format!("{found} in the state `{}` of `{name}`", state.name);
        state.handlers.iter().find_map(|Handler { pattern, guard, body }| {
            let mut names = names.clone();
            names.extend(pattern.iter().filter(|t| t.is_ident() && t.text.starts_with(char::is_lowercase)).map(|t| &t.text));
            names.extend(["if", "else"].map(str::to_owned).iter());
            stray(pattern, &names).or_else(|| stray(guard.as_ref()?, &names)).or_else(|| stray(&without_jumps(body), &names)).map(said)
        })
    })
}

/// The enums of messages, the functions and constants, and the import that a lock needs.
fn item(item: &RustItem) -> Option<String> {
    const PLAIN: &[&str] = &["#", "[", "derive", "(", "Clone", "Copy", ")", "]", ",", "{", "}", ":", "enum"];
    let RustItem { module_source, attrs, body, only: _, keyword, name, inlined, contract } = item;
    let plain = |t: &Token| PLAIN.iter().any(|p| t.is(p)) || t.is_ident() && t.text.starts_with(|c: char| c.is_alphabetic());
    let covered = match keyword.as_str() {
        "fn" => *inlined || attrs.is_empty() && function(body).is_some(),
        "const" => attrs.is_empty() && matches!(body.as_slice(), [_, _, colon, ty, equals, to, _] if colon.is(":") && equals.is("=") && number(to) && TYPES.iter().any(|one| ty.is(one))),
        "enum" => attrs.iter().chain(body).all(plain),
        "use" => attrs.is_empty() && text(body).contains("std :: sync :: Mutex ;") && body.len() <= 7,
        _ => false,
    };
    (!covered || module_source.is_some() || !contract.is_empty()).then(|| name.as_ref().map_or_else(|| format!("a `{keyword}` item"), |name| format!("`{keyword} {name}`")))
}

fn word(shared: &Shared) -> Option<String> {
    let Shared { name, ty: _, kind, init, level, align, havoc, durable, line: _ } = shared;
    let covered = match kind {
        SharedKind::Atomic { prim } => TYPES.contains(&prim.as_str()) && matches!(init.as_slice(), [one] if value(one)),
        SharedKind::Mutex { inner, len } => scalar(inner, init) && len.is_none(),
        SharedKind::AtomicArray { prim, len } => TYPES.contains(&prim.as_str()) && matches!(len.as_slice(), [one] if number(one)) && matches!(init.as_slice(), [_, one, semi, _, _] if value(one) && semi.is(";")),
    };
    let plain = level.is_none() && align.is_none() && !havoc && !durable;
    (!covered || !plain).then(|| format!("the type, the start or an attribute of `shared {name}`"))
}

fn process(p: &Proc, names: &mut Names) -> Option<String> {
    let Proc { name, index, daemon: _, unfair: _, dormant, total, may_panic, environment: _, gpu_domain: _, mailbox, only: _, body, hot_states, line: _ } = p;
    for (is, what) in [(*dormant, "dormant"), (*total, "total"), (*may_panic, "may_panic"), (!hot_states.is_empty(), "hot")] {
        if is {
            return Some(format!("`{what}` of `{name}`"));
        }
    }
    if let Some((var, low, high)) = index {
        names.extend([var]);
        if let Some(found) = stray(low, names).or_else(|| stray(high, names)) {
            return Some(found);
        }
    }
    if let Some(Mailbox { message, reply, unordered: _, lossy: _, duplicating: _ }) = mailbox {
        if let Some(found) = stray(message, names).or_else(|| stray(reply.as_ref()?, names)) {
            return Some(found);
        }
    }
    let mut at_start = true;
    for s in body {
        match &s.kind {
            StmtKind::Let { name, ty: Some(ty), mutable: true, aux: false, rhs: Rhs::Expr(init) } if at_start && scalar(ty, init) && !names.0.contains(name) => names.extend([name]),
            _ => {
                at_start = false;
                if let Some(found) = statement(s, names) {
                    return Some(found);
                }
            }
        }
    }
    None
}

fn block(body: &[Stmt], names: &mut Names) -> Option<String> {
    body.iter().find_map(|s| statement(s, names))
}

/// The range of a `choose(..)`, or the whole expression if it is none.
fn chosen(init: &Tokens) -> Tokens {
    match init.as_slice() {
        [choose, open, inner @ .., _] if (choose.is("choose") || choose.is("__dg_choose")) && open.is("(") && crate::sugar::matching_close(init, 1) == Some(init.len() - 1) => inner.to_vec(),
        _ => init.clone(),
    }
}

/// The body of a `std::panic::catch_unwind(|| { .. })`.
pub(crate) fn caught(init: &[Token]) -> Option<Vec<Stmt>> {
    let ["std", "::", "panic", "::", "catch_unwind", "(", "||", "{", .., "}", ")"] = init.iter().map(|t| t.text.as_str()).collect::<Vec<_>>()[..] else { return None };
    if crate::sugar::matching_close(init, 7)? != init.len() - 2 {
        return None;
    }
    let mut tokens = lex("proc caught").ok()?;
    let named = |t: &Token| if t.is("__dg_choose") { Token { text: "choose".to_owned(), ..t.clone() } } else { t.clone() };
    tokens.extend(init[7..init.len() - 1].iter().map(named));
    let mut parsed = crate::parser::parse(tokens).ok()?;
    parsed.not_inlined.is_empty().then(|| parsed.procs.pop().map(|p| p.body)).flatten()
}

fn statement(s: &Stmt, names: &mut Names) -> Option<String> {
    let Stmt { line, source: _, kind } = s;
    let at = |what: &str| Some(format!("{what} at line {line}"));
    let plain = |tokens: &Tokens| stray(tokens, names).and_then(|found| at(&found));
    match kind {
        StmtKind::Let { name, ty, mutable: false, aux: false, rhs: Rhs::Expr(init) } if ty.as_ref().is_none_or(plain_type) && names.binds(name) => {
            let found = stray(init, names);
            names.extend([name]);
            found.and_then(|found| at(&found))
        }
        StmtKind::Let { name, ty: _, mutable: false, aux: false, rhs: Rhs::Op(op) } if name.starts_with("__dg_op_") => {
            let found = statement(&Stmt { line: *line, source: s.source.clone(), kind: StmtKind::OpStmt(op.clone()) }, names);
            names.extend([name]);
            found
        }
        StmtKind::Let { name, ty: _, mutable: _, aux: _, rhs: _ } => at(&format!("this `let {name}`")),
        StmtKind::Assign { name: _, op: Op::Choose(range) } => plain(range),
        StmtKind::Send { .. } if names.0.contains(CAUGHT) => at("a `send` in a `catch_unwind`"),
        StmtKind::Assign { name: _, op } | StmtKind::OpStmt(op) => match op {
            _ if op.place().is_some() && names.0.contains(CAUGHT) => at("an operation in a `catch_unwind`"),
            Op::Load { order, until, .. } if names.0.contains(UNWINDS) && (*order != Ordering::SeqCst || until.is_some()) => at("this `load` in a program that unwinds"),
            Op::Store { order, .. } if names.0.contains(UNWINDS) && *order != Ordering::SeqCst => at("this `store` in a program that unwinds"),
            Op::Swap { .. } | Op::Fetch { .. } | Op::Cas { .. } if names.0.contains(UNWINDS) => at("a read-modify-write in a program that unwinds"),
            _ if op.place().and_then(|p| p.index.as_ref()).is_some_and(|index| stray(index, names).is_some()) => at("an index"),
            Op::Load { place: _, order: _, until: None, .. } => None,
            Op::Load { place: _, order: _, until: Some((name, cond)), .. } => {
                let mut names = names.clone();
                names.extend([name]);
                stray(cond, &names).and_then(|found| at(&found))
            }
            Op::Store { place: _, order: _, value, .. } | Op::Swap { place: _, order: _, value, .. } | Op::Fetch { place: _, order: _, kind: _, value, .. } => plain(value),
            Op::Cas { place: _, success, failure, weak: false, old, new, .. } if (*success == Ordering::SeqCst) == (*failure == Ordering::SeqCst) => plain(old).or_else(|| plain(new)),
            Op::Cas { place, success, weak, .. } => {
                let order = if *success == Ordering::SeqCst { String::new() } else { format!("@{}", success.word()) };
                at(&format!("`cas{}{order} {}`", if *weak { "_weak" } else { "" }, place.name))
            }
            Op::Fence { .. } => at("a `fence`"),
            Op::Choose(_) => at("a `choose` whose value nothing takes"),
        },
        StmtKind::Lock { guard, lock: _, index, until, body } => {
            if index.is_some() {
                return at("a lock of an array");
            }
            names.extend([guard]);
            until.as_ref().and_then(|u| stray(u, names)).and_then(|found| at(&found)).or_else(|| block(body, names))
        }
        StmtKind::Send { target, message, when: _ } => plain(target).or_else(|| plain(message)),
        StmtKind::Receive { .. } if names.0.contains(CAUGHT) => at("a `receive` in a `catch_unwind`"),
        StmtKind::Receive { id: _, arms, defers, timeout } => {
            for ReceiveArm { pattern, from, guard, body, total: _, line } in arms {
                names.extend(from);
                names.extend(pattern.iter().filter(|t| t.is_ident() && t.text.starts_with(char::is_lowercase)).map(|t| &t.text));
                if let Some(found) = stray(pattern, names).or_else(|| stray(guard.as_ref()?, names)) {
                    return Some(format!("{found} at line {line}"));
                }
                if let Some(found) = block(body, names) {
                    return Some(found);
                }
            }
            if let Some(found) = defers.iter().find_map(|d| stray(d, names)) {
                return at(&found);
            }
            let Timeout { duration, body } = timeout.as_ref()?;
            if duration.is_some() { at("the duration of an `else`") } else { block(body, names) }
        }
        StmtKind::Aux(tokens) if names.0.contains(CAUGHT) && tokens.iter().any(|t| t.is("assert")) => at("an assertion of `aux` code in a `catch_unwind`"),
        StmtKind::Rust(tokens) if names.0.contains(UNWINDS) && matches!(tokens.as_slice(), [word, not, _, message, _] | [word, not, _, message, _, _] if word.is("panic") && not.is("!") && message.kind == Kind::Literal) => None,
        StmtKind::Aux(tokens) | StmtKind::Rust(tokens) => plain(tokens),
        StmtKind::Pause => at("a `pause`"),
        StmtKind::Label(_) | StmtKind::Break | StmtKind::Continue => None,
        StmtKind::If { cond, then, otherwise } => plain(cond).or_else(|| block(then, names)).or_else(|| block(otherwise.as_ref()?, names)),
        StmtKind::Loop { body } => block(body, names),
        StmtKind::Goto(_) => at("a `goto`"),
        StmtKind::Start { proc, member: _ } => at(&format!("`start {proc}`")),
        StmtKind::While { cond: _, body: _ } => at("a `while`"),
        StmtKind::For { var: _, iter: _, body: _ } => at("a `for`"),
        StmtKind::Match { id: _, scrutinee: _, arms: _ } => at("a `match` or a `choose` block"),
        StmtKind::Block(body) => {
            let mut names = names.clone();
            body.iter().find_map(|s| match &s.kind {
                StmtKind::Let { name, ty, mutable: false, aux: false, rhs: Rhs::Op(Op::Choose(range)) } if ty.as_ref().is_none_or(plain_type) => {
                    let found = stray(range, &names);
                    names.extend([name]);
                    found.map(|found| format!("{found} at line {}", s.line))
                }
                StmtKind::Let { name, ty: None, mutable: false, aux: false, rhs: Rhs::Expr(init) } if names.0.contains(UNWINDS) && caught(init).is_some() => {
                    let mut inside = names.clone();
                    inside.extend([&CAUGHT.to_owned()]);
                    let found = block(&caught(init)?, &mut inside);
                    names.extend([name, &format!("{name}.is_err")]);
                    found
                }
                StmtKind::Let { name, ty, mutable: false, aux: false, rhs: Rhs::Expr(init) } if ty.as_ref().is_none_or(plain_type) => {
                    let borrows = matches!(init.as_slice(), [and, word, of] if and.is("&") && word.is("mut") && names.0.contains(&of.text));
                    let found = if borrows { None } else { stray(&chosen(init), &names) };
                    names.extend([name]);
                    found.map(|found| format!("{found} at line {}", s.line))
                }
                _ => statement(s, &mut names),
            })
        }
        StmtKind::Return => at("a `return`"),
    }
}

/// The names that `forall MESSAGE from p[i] to q[j] in sent { .. }` binds.
fn bound(claimed: &Tokens) -> Vec<String> {
    let starts = claimed.iter().enumerate().filter(|(_, t)| t.is(crate::messages::MACRO)).map(|(k, _)| k + 2);
    let asked = starts.filter_map(|open| crate::messages::Asked::read(&claimed[open + 1..crate::sugar::matching_close(claimed, open)?], 0));
    let ends = asked.filter(|a| a.how == crate::messages::How::Forall).flat_map(|a| {
        let ends = [a.from, a.to].into_iter().flatten().filter_map(|end| end.index);
        std::iter::once(a.message).chain(ends).flatten()
    });
    ends.filter(|t| t.is_ident() && t.text.starts_with(char::is_lowercase)).map(|t| t.text).collect()
}

/// The first word of an expression that the random programs do not use. `forall x in s { .. }` is
/// `(s).into_iter().all(|x| { .. })` by now.
fn stray(tokens: &Tokens, names: &Names) -> Option<String> {
    const SIGNS: &[&str] = &[
        "==", "!=", "<=", ">=", "<", "|", "||", "&&", "!", "+", "*", "%", "=", "(", ")", "[", "]", "{", "}", ",", ";", ".", "::", ":", "..", "_",
    ];
    let is = |k: Option<usize>, word: &str| k.and_then(|k| tokens.get(k)).is_some_and(|t| t.is(word));
    let claims = names.0.contains(CLAIMS);
    let head = |k: usize, back: usize| claims && is(k.checked_sub(back), crate::messages::MACRO);
    let asked = |t: &Token| claims && (["done", "into_iter", "all"].iter().any(|w| t.is(w)) || t.text.starts_with("at_"));
    tokens.iter().enumerate().find_map(|(k, t)| {
        let before = k.checked_sub(1);
        let covered = match t.kind {
            Kind::Ident if is(Some(k + 1), "(") && names.0.contains(&format!("{}(", t.text)) => !is(before, ".") && !is(before, "::"),
            Kind::Ident if t.is("is_err") => is(before, ".") && k >= 2 && names.0.contains(&format!("{}.is_err", tokens[k - 2].text)),
            Kind::Ident if t.is("mut") => is(before, "&"),
            Kind::Ident if t.is("observe") => is(before, ".") && is(Some(k + 1), "("),
            Kind::Ident if head(k, 0) => ["is", "behind", "forall"].iter().any(|how| is(Some(k + 3), how)),
            Kind::Ident if head(k, 3) || head(k, 4) => true,
            Kind::Ident if is(Some(k + 1), "(") || is(Some(k + 1), "!") => asked(t) && is(before, ".") || t.is("assert") && is(Some(k + 1), "!") || t.is("__dg_choose") && k == 2 && is(before, "="),
            Kind::Ident => names.0.contains(&t.text) || ["true", "false", "_"].contains(&t.text.as_str()),
            Kind::Literal => number(t),
            _ if t.is("&") && is(k.checked_sub(2), "observe") => true,
            _ if t.is("&") => is(Some(k + 1), "mut") && before.is_some_and(|k| tokens[k].is("(") || tokens[k].is(",")) && names.calls(),
            _ => SIGNS.iter().any(|s| t.is(s)),
        };
        (!covered).then(|| match t.text.trim_start_matches("__dg_") {
            "messages" => "`exists` over messages".to_owned(),
            word => format!("`{word}`"),
        })
    })
}

#[cfg(test)]
pub(crate) fn first_uncovered(source: &str) -> Option<String> {
    uncovered(&crate::parser::parse(lex(source).unwrap()).unwrap())
}

#[cfg(test)]
mod tests {
    use super::*;

    const PLAIN: &str = "use std::sync::Mutex;\nshared m: Mutex<u8> = 0;\nshared x: u8 = 0;\naux g: u8 = 0;\n#[derive(Clone, Copy)]\nenum Msg { A { n: u8 }, B }\n";
    const MORE: &str = "param N: usize = 3;\nmodel { N = 2; }\nconst K: u64 = 72057594037927936;\nshared w: [u16; 2] = [0; 2];\naux h: bool = false;\nlemma l: x / 2 < 3;\n\
        fn next(v: u8) -> u8 { (v + 1) % 3 }\nfn put(to: &mut u8, v: u8) { *to = v; }\nfn seen(at: usize) -> u16 { load w[at] }\nfn keep(at: usize, v: u16) { store w[at] = v; }\n\
        enum Told { G { n: u8 } }\nmonitor S observes Told {\n    var g: u8 = 0;\n    start state One { on Told::G { n } => { g = n; if n == 1 { goto Two; } } }\n    hot state Two { on Told::G { n } => { assert!(n != 2); goto One; } }\n}\n";

    fn model(body: &str, more: &str) -> String {
        format!("{PLAIN}proc p[i in 0..2] mailbox<Msg>(lossy) {{\n    let mut a: u8 = 0;\n    {body}\n}}\n{more}\n")
    }

    fn asked(source: &str, said: &str, options: &[&str], is_spec: bool) -> Option<String> {
        let program = crate::parser::parse(lex(source).unwrap()).unwrap();
        let output = ExploreOutput { exit_code: 0, stdout: said.to_owned(), stderr: String::new(), report: None };
        let inv = Invocation { passthrough: options.iter().map(|o| (*o).to_owned()).collect(), ..Invocation::default() };
        withheld(&output, &program, Path::new("m.dg"), source, is_spec, &inv).map(|w| format!("{}; {}", w.why, w.next))
    }

    #[test]
    fn no_pass_stands_for_a_toolchain_that_names_no_version() {
        let source = model("store x = 1;", "invariant c: x < 2;");
        for said in ["", "- claims see what a process does between its operations", "- this explorer runs models by version 1 of Danger's rules", &format!("{VERSION}, or not")] {
            let told = asked(&source, said, &[], false).unwrap();
            assert!(told.contains("has not passed the comparison") && told.ends_with("; check again with --explorer local"), "{told}");
        }
        assert_eq!(asked(&source, &format!("explored\n  {VERSION}\n"), &["--fine", "--max-states", "9"], false), None);
        for (options, is_spec, what) in [(&["--sequential"][..], false, "the option `--sequential`"), (&["--preemptions", "2"], false, "`--preemptions`"), (&[], true, "a `spec`")] {
            assert!(asked(&source, VERSION, options, is_spec).unwrap().contains(what));
        }
    }

    #[test]
    fn what_the_random_programs_have_is_covered() {
        for body in [
            "a = 1; a = (a + 1) % 3; a = load x; store x = a; a = choose(0..3);",
            "{ let v: u8 = (a + 1) % 3; let r = &mut a; *r = v; }",
            "aux { g = a; } aux { assert!(g != 2); } assert!(a <= 1);",
            "a = fetch x += 1; cas x: 0 => 1; a = load x until |v| v == 1; lock v = m { a = *v; *v = a; a = swap x = 2; }",
            "a = next(a * 2); put(&mut a, 1); a = seen(0); keep(1, a); { let v: u8 = choose(0..2); a = v * 2; } store w[1] = 300; aux { announce(Told::G { n: a }); }",
            "lock v = m until *v == 0 { *v = 1; if a == 1 { a = 2; } else { store x = 1; } }",
            "loop { lock v = m { if a != 1 { continue; } break; } }",
            "send to p[i]: Msg::A { n: a }; receive { Msg::A { n: k } from who if a < k => { a = k; } _ => {} defer Msg::B { .. }; else => { break_; } }".replace("break_;", "a = 1;").as_str(),
        ] {
            for claim in [
                "invariant c: g != 1 || p[0].a <= 2;",
                "invariant c: forall q in p { !q.done() || q.a == 1 };",
                "invariant c: !received(Msg::B from p[1]) || sent(Msg::A { n: 1, .. } to p);",
                "invariant c: waiting(Msg::A { .. }) <= 1;",
                "invariant c: !behind(Msg::A, Msg::B from p[1] to p[0]);",
                "invariant c: !p[1].at(l) || g == 0;",
                "proc q[i in 0..N] { let mut b: u8 = 0; b = 1; store x = b; }",
                "property c: x == 0 leads_to p[0].at(l) || *m == 1;\nfair strong p;",
                "spec Abstract { var v: u8 = 0; action go() { v = 1; } }\nrefines Abstract { v: x }",
                "invariant c: forall Msg::A { n: m, .. } from p[k] in received { p[k].a == m || m != 1 };",
            ] {
                assert_eq!(first_uncovered(&model(body, &format!("{MORE}{claim}"))), None, "{body}");
            }
        }
    }

    #[test]
    fn plain_operations_are_covered_apart_from_locks_and_mailboxes() {
        let plain = |modifier: &str, body: &str, more: &str| first_uncovered(&format!("shared x: u8 = 0;\naux g: u8 = 0;\nproc p {modifier} {{\n    let mut a: u8 = 0;\n    {body}\n}}\n{more}\n"));
        let every = "a = load x until |v| v == 0; a = swap x = 1; a = fetch x += 1; cas x: 0 => a; store x = 2;";
        let ordered = "a = load@acquire x until |v| v == 0; a = swap@acqrel x = 1; a = fetch@acqrel x += 1; cas@acqrel x: 0 => a; store@release x = 2;";
        for (body, more) in [
            (every, "property c: x == 0 leads_to p[0].done();\nfair strong p;"),
            (every, "property c: eventually always (x == 0 || g == 1);"),
            ("store@release x = 1; a = swap@acqrel x = 2; cas@acqrel x: 0 => a; a = load y; a = fetch y += 1; store y = 2;", "shared y: u8 = 0;"),
            (every, "spec S { var v: u8 = 0; action s(w in 0..3) when v <= 1 { v = w; } }\nrefines S { v: x }"),
            (ordered, "invariant c: x != 3;"),
            ("a = load@relaxed x until |v| v == 0; a = swap@release x = 1; a = fetch@relaxed x += 1; cas@acquire/relaxed x: 0 => a; store@relaxed x = 2;", ""),
        ] {
            assert_eq!(plain("", body, more), None, "{body}{more}");
        }
        assert_eq!(plain("unfair", every, "property c: always eventually x == 1;"), None);
        for (modifier, body, more, what) in [
            ("", ordered, "property c: eventually x == 1;", "the liveness property `c` beside a weak ordering"),
            ("unfair", ordered, "", "`unfair` of `p` beside a weak ordering"),
            ("", "store@release x = 1; a = load x;", "", "a `@release` at line 5 beside a sequentially consistent operation"),
            ("", "store@relaxed x = 1; a = load x;", "", "a `@relaxed` at line 5 beside a sequentially consistent operation"),
            ("", "cas@relaxed/seqcst x: 0 => 1;", "", "`cas@relaxed x`"),
            ("", "store@relaxed x = 1; a = load y;", "shared y: u8 = 0;", "a `@relaxed` at line 5 beside a sequentially consistent operation"),
            ("", "a = swap@release x = 1; a = load y;", "shared y: u8 = 0;", "a `@release` at line 5 beside a sequentially consistent operation"),
            ("", "cas@acqrel/relaxed x: 0 => 1; a = load y;", "shared y: u8 = 0;", "a `@acqrel` at line 5 beside a sequentially consistent operation"),
            ("", "cas_weak x: 0 => 1;", "", "`cas_weak x`"),
            ("", "a = 1;", "property c for i in 0..1: eventually p[i].done();", "the `for` of `c`"),
            ("", "a = 1;", "spec S { var v: u8 = 0; action go() { v = 1; } }\nrefines S { v: x + 1 }", "what `refines S` maps"),
        ] {
            let found = plain(modifier, body, more).unwrap_or_else(|| panic!("{body}{more}"));
            assert!(found.contains(what), "{body}{more}: {found}");
        }
    }

    #[test]
    fn a_process_may_choose_where_a_panic_is_caught() {
        let source = |body: &str| format!("#![panic(unwind)]\nproc p {{\n    let mut a: u8 = 0;\n    {{ let caught = std::panic::catch_unwind(|| {{ {body} if a == 1 {{ panic!(\"stop\"); }} }}); if caught.is_err() {{ a = 0; }} }}\n}}\n");
        assert_eq!(first_uncovered(&source("a = choose(0..2);")), None);
        assert!(first_uncovered(&source("a = other(0..2);")).is_some());
    }

    #[test]
    fn a_spec_may_name_a_constant() {
        let source = "param K: u8 = 1;\nconst L: u8 = 2;\nshared x: u8 = 0;\nproc p { store x = K; }\nspec Abstract {\n    var v: u8 = 0;\n    action s0() when v <= K { v = L; }\n}\nrefines Abstract { v: x }\n";
        assert_eq!(first_uncovered(source), None);
        assert!(first_uncovered(&source.replace("v = L", "v = M")).is_some());
        let array = source.replace("shared x: u8 = 0", "shared x: [u8; 2] = [0; 2]").replace("store x", "store x[0]");
        assert_eq!(first_uncovered(&array.replace("v: x", "v: x[1]")), None);
        assert!(first_uncovered(&array.replace("v: x", "v: x[0] + x[1]")).is_some());
    }

    #[test]
    fn a_local_may_have_the_name_of_a_parameter() {
        let source = "shared w: [u8; 2] = [0; 2];\nfn keep(at: usize, v: u8) { store w[at] = v; }\nproc p {\n    let mut at: usize = 1;\n    let mut v: u8 = 2;\n    keep(at, v);\n}\ninvariant c: w[0] == 0;\n";
        assert_eq!(first_uncovered(source), None);
    }

    #[test]
    fn everything_else_is_refused_by_name() {
        for (body, more, what) in [
            ("aux { assert!(p[0].at(l)); } label l;", "", "`at`"),
            ("store@release x = 1;", "", "a `@release` at line 9 beside a lock or a mailbox"),
            ("a = load@relaxed x;", "", "`@relaxed`"),
            ("let b: u8 = a;", "", "this `let b`"),
            ("a = a.max(1);", "", "`max`"),
            ("store x = choose(0..2);", "", "`choose`"),
            ("a = 1 + choose(0..2);", "", "`choose`"),
            ("a = u8::MAX;", "", "`u8`"),
            ("a = 300u16 as u8;", "", "`300u16`"),
            ("while a < 2 { a = a + 1; }", "", "a `while`"),
            ("for k in 0..2 { store x = k; }", "", "a `for`"),
            ("match a { 0 => {} _ => {} }", "", "a `match`"),
            ("return;", "", "a `return`"),
            ("{ let v: i16 = 1; }", "", "this `let v`"),
            ("{ let r = &a; }", "", "`&`"),
            ("goto l; label l;", "", "`goto`"),
            ("std::mem::swap(&mut a, &mut a);", "", "`mem`"),
            ("", "fn f() { loop {} }", "`fn f`"),
            ("", "static M: u8 = 0;", "`static M`"),
            ("", "shared y: [i8; 2] = [0; 2];", "`shared y`"),
            ("", "shared y: i64 = 0;", "`shared y`"),
            ("", "shared y: Mutex<(u8, u8)> = (0, 0);", "`shared y`"),
            ("a = a / 2;", "", "`/`"),
            ("a = f(a);", "fn f(v: u8) -> u8 { v >> 1 }", "`fn f`"),
            ("a = f(a);", "fn f(v: u8) -> u8 { g(v) }\nfn g(v: u8) -> u8 { v }", "`fn f`"),
            ("a = f(a);", "fn f<T>(v: T) -> T { v }", "`fn f`"),
            ("", "enum E { A }\nmonitor S observes E { var n: u8 = 0; start state One { on E::A => { n = n / 2; } } }", "`/` in the state `One`"),
            ("", "param N: u8 = 3 + 1;", "the type or the value of `param N`"),
            ("", "param N: i64 = 3;", "the type or the value of `param N`"),
            ("", "param N: u8 = 3;\nmodel few { N = 2; }", "the `model` block at line "),
            ("", "param N: u8 = 3;\nmodel { N = 2; constraint x < N; }", "the `model` block at line "),
            ("", "variant bug;", "`variant bug`"),
            ("", "transition t: x <= next(x);", "`transition t`"),
            ("", "spec S { var v: u8 = 0; fair action go() { v = 1; } }", "the `fair` of `go`"),
            ("", "spec S { var v: u8 = 0; action go() { v = 0; } invariant i: v == 0; }", "a claim in `spec S`"),
            ("", "invariant c: exists Msg::B in sent { x == 1 };", "`exists` over messages in `c`"),
            ("", "invariant c: forall Msg::A { n } in sent { n < 300u16 };", "`300u16` in `c`"),
        ] {
            let source = model(body, more);
            let Ok(program) = crate::parser::parse(lex(&source).unwrap()) else { panic!("{body}{more}: {:?}", crate::parser::parse(lex(&source).unwrap()).err()) };
            let found = uncovered(&program).unwrap_or_else(|| panic!("{body}{more}"));
            assert!(found.contains(what), "{body}{more}: {found}");
        }
        assert!(first_uncovered(&format!("{PLAIN}proc p dormant {{ store x = 1; }}\n")).unwrap().contains("dormant"));
    }

    #[test]
    fn a_model_that_leaves_its_file_does_not_stand_alone() {
        let folder = std::env::temp_dir().join(format!("danger-alone-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(folder.join("own.rs"), "pub fn f() {}").unwrap();
        std::fs::write(folder.join("far.rs"), "pub fn f() { crate::g(); }").unwrap();
        let alone = |line: &str| {
            let source = format!("shared x: u8 = 0;\n{line}\nproc p {{ store x = 1; }}\n");
            stands_alone(&crate::parser::parse(lex(&source).unwrap()).unwrap(), &folder.join("m.dg"), &source)
        };
        for line in ["", "use std::sync::Mutex;", "#[path = \"own.rs\"]\nmod own;\npub use self::own::f;", "mod inner { pub fn f() {} }\nfn g() { inner::f(); assert!(u8::MAX > 0 && !(1 == 2)); }"] {
            assert!(alone(line), "{line}");
        }
        for line in ["use crate::gate::put;", "use super::*;", "fn g() { other::put(1); }", "fn g() -> u8 { one!() }", "mod own;", "#[path = \"far.rs\"]\nmod far;", "#[path = \"none.rs\"]\nmod none;"] {
            assert!(!alone(line), "{line}");
        }
        std::fs::remove_dir_all(&folder).unwrap();
    }

    #[test]
    fn only_dangers_choose_counts_in_rust() {
        for (rust, chose) in [
            ("fn f() -> u8 { std::danger::choose(0..3) }", true),
            ("use std::danger::choose as any; fn f() -> u8 { any(0..3) }", true),
            ("use std::danger::{choose, spawn};", true),
            ("fn f(s: &S) { s.choose(3); other::choose(3); }", false),
            ("fn choose(n: u8) {} fn f() { choose(3) }", false),
        ] {
            assert_eq!(chooses(&lex(rust).unwrap()), chose, "{rust}");
        }
    }
}
