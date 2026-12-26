//! Which passes of the MIR explorer stand.
//!
//! A failure it reports is a real run, but a pass says only that it found none, and it may not have
//! run everything. So a pass stands only for a toolchain whose report names the [`VERSION`] that the
//! test `mir_agrees` compared with runs of its own, and only for a model made of what that test's
//! random programs contain. Everything else is refused by name.
//!
//! The matches here have no `..` and no `_`, so that a new construct does not compile until somebody
//! decides. Add one to the list only with the random programs that have it.

use crate::ast::{AuxGlobal, Mailbox, Op, Ordering, Place, Proc, Program, ReceiveArm, Rhs, RustItem, Shared, SharedKind, Stmt, StmtKind, Timeout, Tokens};
use crate::backend::ExploreOutput;
use crate::lexer::{lex, Kind, Token};
use crate::Invocation;
use std::path::Path;

/// The line in which the explorer says how it runs a model. Its number changes with every change to
/// the steps of a model, to what its claims see or to what its operations may do.
const VERSION: &str = "- this explorer runs models by version 1 of Danger's rules";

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
    let part = |item: &RustItem| match &item.module_source {
        Some(text) => stays(text),
        None => item.keyword != "mod" || !item.body.last().is_some_and(|t| t.is(";")),
    };
    crate::cargo::models::reason(program).is_none() && stays(text) && crate::helpers::with_sources(program, file).is_ok_and(|p| p.rust_items.iter().all(part))
}

/// The macros that a file has without its crate.
const MACROS: &[&str] = &[
    "assert", "assert_eq", "assert_ne", "cfg", "concat", "debug_assert", "debug_assert_eq", "debug_assert_ne", "eprint", "eprintln", "format", "line",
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

/// What the model has that no random program does, in the words of its source.
fn uncovered(program: &Program) -> Option<String> {
    let Program {
        rust_items, not_inlined, shared, auxes, params, variants, procs, invariants, transitions, lemmas, properties, fairness, specs, refinements, monitors,
        models, expectations: _, acceptances: _, unwinds, placed: _, contracts, bindings, recoveries, invariant_scopes,
    } = &program.for_model();
    let named = |found: bool, what: &str| found.then(|| what.to_owned());
    named(*unwinds, "`#![panic(unwind)]`")
        .or_else(|| not_inlined.first().map(|e| format!("the call at line {}", e.line)))
        .or_else(|| params.first().map(|p| format!("`param {}`", p.name)))
        .or_else(|| variants.first().map(|v| format!("`variant {}`", v.name)))
        .or_else(|| transitions.first().map(|t| format!("`transition {}`", t.name)))
        .or_else(|| lemmas.first().map(|l| format!("`lemma {}`", l.name)))
        .or_else(|| properties.first().map(|p| format!("the liveness property `{}`", p.name)))
        .or_else(|| fairness.first().map(|f| format!("the `fair` at line {}", f.line)))
        .or_else(|| specs.first().map(|s| format!("`spec {}`", s.name)))
        .or_else(|| refinements.first().map(|r| format!("`refines {}`", r.spec)))
        .or_else(|| monitors.first().map(|m| format!("`monitor {}`", m.name)))
        .or_else(|| named(!models.is_empty(), "a `model` block"))
        .or_else(|| contracts.first().map(|c| format!("the contract `{}`", c.name)))
        .or_else(|| bindings.first().map(|b| format!("the `binds` at line {}", b.line)))
        .or_else(|| recoveries.first().map(|r| format!("the `recovery` at line {}", r.line)))
        .or_else(|| invariant_scopes.first().map(|(name, _)| format!("the scope of `{name}`")))
        .or_else(|| rust_items.iter().find_map(item))
        .or_else(|| shared.iter().find_map(word))
        .or_else(|| auxes.iter().find_map(|AuxGlobal { name, ty, init, line: _ }| scalar(ty, init).then_some(()).map_or_else(|| Some(format!("the type or the start of `{name}`")), |()| None)))
        .or_else(|| {
            let mut names = Names::default();
            names.extend(shared.iter().map(|s| &s.name).chain(auxes.iter().map(|a| &a.name)).chain(procs.iter().map(|p| &p.name)));
            names.extend(rust_items.iter().flat_map(|i| &i.body).filter(|t| t.is_ident() && !t.is("u8") && !t.is("bool")).map(|t| &t.text));
            let mut all = names.clone();
            for p in procs {
                let mut own = names.clone();
                if let Some(found) = process(p, &mut own) {
                    return Some(found);
                }
                all.extend(own.iter());
            }
            invariants.iter().find_map(|i| {
                let mut names = all.clone();
                names.extend(i.expr.windows(3).filter(|w| w[0].is("|") && w[2].is("|")).map(|w| &w[1].text));
                stray(&i.expr, &names).map(|found| format!("{found} in `{}`", i.name))
            })
        })
}

/// The names that an expression may use, as it can neither call nor borrow them.
#[derive(Clone, Default)]
struct Names(std::collections::BTreeSet<String>);

impl Names {
    fn extend<'a>(&mut self, names: impl IntoIterator<Item = &'a String>) {
        self.0.extend(names.into_iter().cloned());
    }

    fn iter(&self) -> impl Iterator<Item = &String> {
        self.0.iter()
    }
}

fn text(tokens: &Tokens) -> String {
    tokens.iter().map(|t| t.text.as_str()).collect::<Vec<_>>().join(" ")
}

fn number(token: &Token) -> bool {
    token.kind == Kind::Literal && token.text.parse::<u8>().is_ok()
}

fn scalar(ty: &Tokens, init: &Tokens) -> bool {
    text(ty) == "u8" && matches!(init.as_slice(), [one] if number(one))
}

/// The enums of messages, and the import that a lock needs.
fn item(item: &RustItem) -> Option<String> {
    const PLAIN: &[&str] = &["#", "[", "derive", "(", "Clone", "Copy", ")", "]", ",", "{", "}", ":", "enum", "u8", "bool"];
    let RustItem { module_source, attrs, body, only: _, keyword, name, inlined: _ } = item;
    let plain = |t: &Token| PLAIN.iter().any(|p| t.is(p)) || t.is_ident() && t.text.starts_with(|c: char| c.is_alphabetic());
    let covered = match keyword.as_str() {
        "enum" => attrs.iter().chain(body).all(plain),
        "use" => attrs.is_empty() && text(body).contains("std :: sync :: Mutex ;") && body.len() <= 7,
        _ => false,
    };
    (!covered || module_source.is_some()).then(|| name.as_ref().map_or_else(|| format!("a `{keyword}` item"), |name| format!("`{keyword} {name}`")))
}

fn word(shared: &Shared) -> Option<String> {
    let Shared { name, ty: _, kind, init, level, align, havoc, durable, line: _ } = shared;
    let covered = match kind {
        SharedKind::Atomic { prim } => prim == "u8",
        SharedKind::Mutex { inner, len } => text(inner) == "u8" && len.is_none(),
        SharedKind::AtomicArray { prim: _, len: _ } => false,
    };
    let plain = matches!(init.as_slice(), [one] if number(one)) && level.is_none() && align.is_none() && !havoc && !durable;
    (!covered || !plain).then(|| format!("the type, the start or an attribute of `shared {name}`"))
}

fn process(p: &Proc, names: &mut Names) -> Option<String> {
    let Proc { name, index, daemon: _, unfair, dormant, total, may_panic, mailbox, only: _, body, hot_states, line: _ } = p;
    for (is, what) in [(*unfair, "unfair"), (*dormant, "dormant"), (*total, "total"), (*may_panic, "may_panic"), (!hot_states.is_empty(), "hot")] {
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

fn statement(s: &Stmt, names: &mut Names) -> Option<String> {
    let Stmt { line, source: _, kind } = s;
    let at = |what: &str| Some(format!("{what} at line {line}"));
    let plain = |tokens: &Tokens| stray(tokens, names).and_then(|found| at(&found));
    match kind {
        StmtKind::Let { name, ty: _, mutable: _, aux: _, rhs: _ } => at(&format!("this `let {name}`")),
        StmtKind::Assign { name: _, op: Op::Choose(range) } => plain(range),
        StmtKind::Assign { name: _, op } | StmtKind::OpStmt(op) => match op {
            Op::Load { place: Place { name: _, index: None }, order: Ordering::SeqCst, until: None } => None,
            Op::Store { place: Place { name: _, index: None }, order: Ordering::SeqCst, value } => plain(value),
            Op::Load { place, order, until } => at(&access("load", place, *order, if until.is_some() { " until" } else { "" })),
            Op::Store { place, order, value: _ } => at(&access("store", place, *order, "")),
            Op::Swap { place, order, value: _ } => at(&access("swap", place, *order, "")),
            Op::Fetch { place, order, kind: _, value: _ } => at(&access("fetch", place, *order, "")),
            Op::Cas { place, success, failure: _, weak: _, old: _, new: _ } => at(&access("cas", place, *success, "")),
            Op::Fence => at("a `fence`"),
            Op::Choose(_) => at("a `choose` whose value nothing takes"),
        },
        StmtKind::Lock { guard, lock: _, index, until, body } => {
            if index.is_some() {
                return at("a lock of an array");
            }
            names.extend([guard]);
            until.as_ref().and_then(|u| stray(u, names)).and_then(|found| at(&found)).or_else(|| block(body, names))
        }
        StmtKind::Send { target, message, apart: _ } => plain(target).or_else(|| plain(message)),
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
        StmtKind::Aux(tokens) | StmtKind::Rust(tokens) => plain(tokens),
        StmtKind::Label(_) | StmtKind::Pause | StmtKind::Break | StmtKind::Continue => None,
        StmtKind::If { cond, then, otherwise } => plain(cond).or_else(|| block(then, names)).or_else(|| block(otherwise.as_ref()?, names)),
        StmtKind::Loop { body } => block(body, names),
        StmtKind::Goto(_) => at("a `goto`"),
        StmtKind::Start { proc, member: _ } => at(&format!("`start {proc}`")),
        StmtKind::While { cond: _, body: _ } => at("a `while`"),
        StmtKind::For { var: _, iter: _, body: _ } => at("a `for`"),
        StmtKind::Match { id: _, scrutinee: _, arms: _ } => at("a `match` or a `choose` block"),
        StmtKind::Block(_) => at("a block"),
        StmtKind::Return => at("a `return`"),
    }
}

fn access(word: &str, place: &Place, order: Ordering, more: &str) -> String {
    let order = if order == Ordering::SeqCst { String::new() } else { format!("@{}", order.word()) };
    let index = if place.index.is_some() { "[..]" } else { "" };
    format!("`{word}{order} {}{index}{more}`", place.name)
}

/// The first word of an expression that the random programs do not use. `forall x in s { .. }` is
/// `(s).into_iter().all(|x| { .. })` by now.
fn stray(tokens: &Tokens, names: &Names) -> Option<String> {
    const SIGNS: &[&str] = &[
        "==", "!=", "<=", ">=", "<", "|", "||", "&&", "!", "+", "%", "=", "(", ")", "[", "]", "{", "}", ",", ";", ".", "::", ":", "..", "_",
    ];
    let is = |k: Option<usize>, word: &str| k.and_then(|k| tokens.get(k)).is_some_and(|t| t.is(word));
    tokens.iter().enumerate().find_map(|(k, t)| {
        let before = k.checked_sub(1);
        let covered = match t.kind {
            Kind::Ident if is(Some(k + 1), "(") || is(Some(k + 1), "!") => (t.is("done") || t.is("into_iter") || t.is("all")) && is(before, ".") || t.is("assert") && is(Some(k + 1), "!") || t.is("__dg_choose") && k == 2 && is(before, "="),
            Kind::Ident => names.0.contains(&t.text) || ["true", "false", "_"].contains(&t.text.as_str()),
            Kind::Literal => number(t),
            _ if t.is("*") => before.is_none_or(|k| !tokens[k].is_ident() && tokens[k].kind != Kind::Literal && !tokens[k].is(")") && !tokens[k].is("]")),
            _ => SIGNS.iter().any(|s| t.is(s)),
        };
        (!covered).then(|| match t.text.trim_start_matches("__dg_") {
            "messages" => "what was sent, received or waits".to_owned(),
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
        for said in ["", "- claims see what a process does between its operations", "- this explorer runs models by version 2 of Danger's rules", &format!("{VERSION}, or not")] {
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
            "aux { g = a; } aux { assert!(g != 2); } assert!(a <= 1);",
            "lock v = m until *v == 0 { *v = 1; if a == 1 { a = 2; } else { store x = 1; } }",
            "loop { lock v = m { if a != 1 { continue; } break; } }",
            "send to p[i]: Msg::A { n: a }; receive { Msg::A { n: k } from who if a < k => { a = k; } _ => {} defer Msg::B { .. }; else => { break_; } }".replace("break_;", "a = 1;").as_str(),
        ] {
            for claim in ["invariant c: g != 1 || p[0].a <= 2;", "invariant c: forall q in p { !q.done() || q.a == 1 };"] {
                assert_eq!(first_uncovered(&model(body, claim)), None, "{body}");
            }
        }
    }

    #[test]
    fn everything_else_is_refused_by_name() {
        for (body, more, what) in [
            ("fetch x += 1;", "", "`fetch x` at line 9"),
            ("cas x: 0 => 1;", "", "`cas x`"),
            ("store@release x = 1;", "", "`store@release x`"),
            ("a = load@relaxed x;", "", "`load@relaxed x`"),
            ("load x until |n| n == 1;", "", "`load x until`"),
            ("let b: u8 = a;", "", "this `let b`"),
            ("a = a * 2;", "", "`*`"),
            ("a = a.max(1);", "", "`max`"),
            ("store x = choose(0..2);", "", "`choose`"),
            ("a = 1 + choose(0..2);", "", "`choose`"),
            ("a = u8::MAX;", "", "`u8`"),
            ("a = 300u16 as u8;", "", "`300u16`"),
            ("while a < 2 { a = a + 1; }", "", "a `while`"),
            ("for k in 0..2 { store x = k; }", "", "a `for`"),
            ("match a { 0 => {} _ => {} }", "", "a `match`"),
            ("return;", "", "a `return`"),
            ("goto l; label l;", "", "`goto`"),
            ("std::mem::swap(&mut a, &mut a);", "", "`mem`"),
            ("", "fn f() {}", "`fn f`"),
            ("", "static M: u8 = 0;", "`static M`"),
            ("", "shared y: u64 = 0;", "`shared y`"),
            ("", "shared y: [u8; 2] = [0; 2];", "`shared y`"),
            ("", "aux h: bool = false;", "`h`"),
            ("", "lemma l: x < 3;", "`lemma l`"),
            ("", "param N: u8 = 3;", "`param N`"),
            ("", "variant bug;", "`variant bug`"),
            ("", "transition t: x <= next(x);", "`transition t`"),
            ("", "property live: x == 0 leads_to x == 1;", "`live`"),
            ("", "fair strong p;", "the `fair`"),
            ("", "invariant c: !sent(Msg::B);", "what was sent, received or waits in `c`"),
            ("", "spec S { var v: u8 = 0; action go() { v = 1; } }", "`spec S`"),
        ] {
            let source = model(body, more);
            let Ok(program) = crate::parser::parse(lex(&source).unwrap()) else { panic!("{body}{more}: {:?}", crate::parser::parse(lex(&source).unwrap()).err()) };
            let found = uncovered(&program).unwrap_or_else(|| panic!("{body}{more}"));
            assert!(found.contains(what), "{body}{more}: {found}");
        }
        for kind in ["unfair", "dormant"] {
            let source = format!("{PLAIN}proc p {kind} {{ store x = 1; }}\n");
            assert!(first_uncovered(&source).unwrap().contains(kind));
        }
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
