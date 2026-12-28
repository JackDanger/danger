use std::collections::{BTreeMap, BTreeSet};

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
}

pub const RESERVED: &[&str] = &["me", "pc", "State", "Globals", "Status", "View"];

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
    check_expectations(program)?;
    check_predicates(program)?;
    crate::messages::check(program)?;
    check_fairness(program, &symbols)?;
    check_mailboxes(program, &symbols)?;
    for proc in &program.procs {
        walk(&proc.body, &mut |s| {
            if let Some(op) = s.op() {
                if let (Some(place), true) = (op.place(), op.is_weak()) {
                    symbols.weak.insert(place.name.clone());
                }
            }
        });
    }
    let mut infos = Vec::new();
    for proc in &program.procs {
        let mut info = ProcInfo {
            hoisted: Vec::new(),
            aux_locals: BTreeSet::new(),
            real_locals: BTreeSet::new(),
        };
        let mut types = BTreeMap::new();
        if let Some((var, _, _)) = &proc.index {
            info.hoisted.push(Hoisted {
                name: var.clone(),
                ty: "usize".into(),
                aux: false,
                line: proc.line,
            });
            info.real_locals.insert(var.clone());
            types.insert(var.clone(), "usize".to_string());
        }
        collect_hoisted(&proc.body, &mut info, &symbols, &mut types, true)?;
        let mut checker = Checker {
            program,
            symbols: &symbols,
            info: &info,
            proc,
            locks: Vec::new(),
            loops: 0,
        };
        checker.stmts(&proc.body)?;
        infos.push(info);
    }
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
                symbols
                    .atomics
                    .insert(s.name.clone(), (prim.clone(), false));
            }
            SharedKind::AtomicArray { prim, .. } => {
                symbols.atomics.insert(s.name.clone(), (prim.clone(), true));
            }
            SharedKind::Mutex { inner, len } => {
                if len.is_some() {
                    symbols.lock_arrays.insert(s.name.clone());
                }
                symbols
                    .mutexes
                    .insert(s.name.clone(), (render(inner), s.level));
            }
        }
    }
    for a in &program.auxes {
        declare(&a.name, a.line)?;
        symbols.auxes.insert(a.name.clone(), render(&a.ty));
    }
    for p in &program.params {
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
                        symbols
                            .consts
                            .insert(name.clone(), render(&body[start + 2..eq]));
                    }
                }
            }
            "fn" => {
                let arrow = body.iter().position(|t| t.is("->"));
                let open = body.iter().position(|t| t.is("{") || t.is("where"));
                if let (Some(arrow), Some(open)) = (arrow, open) {
                    if arrow < open {
                        symbols
                            .fn_returns
                            .insert(name.clone(), render(&body[arrow + 1..open]));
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
            if let Some(t) = item.body.iter().find(|t| {
                symbols.params.contains_key(&t.text) || variants.contains(t.text.as_str())
            }) {
                return Err(Error::at(
                    t.line,
                    format!("`{}` reads `{}`, which differs between builds: write a function instead of a `{}`", item.name.as_deref().unwrap_or("this item"), t.text, item.keyword),
                ));
            }
        }
        let signature: &[Token] = if item.keyword == "fn" {
            let open = item
                .body
                .iter()
                .position(|t| t.is("{"))
                .unwrap_or(item.body.len());
            &item.body[..open]
        } else if matches!(item.keyword.as_str(), "struct" | "enum" | "type" | "trait") {
            &item.body
        } else {
            &[]
        };
        for (i, t) in signature.iter().enumerate() {
            let in_array_length = i >= 1
                && signature[i - 1].is(";")
                && signature.get(i + 1).is_some_and(|n| n.is("]"));
            if in_array_length && symbols.params.contains_key(&t.text) {
                return Err(Error::at(
                    t.line,
                    format!("param `{}` is an array length in a type: only a `shared`, `aux` or local array may be declared with a param", t.text),
                ));
            }
        }
    }
    for p in &program.params {
        if p.value
            .iter()
            .any(|t| symbols.params.contains_key(&t.text) && t.text != p.name)
        {
            return Err(Error::at(
                p.line,
                format!(
                    "param `{}`'s value reads another param: give it a literal",
                    p.name
                ),
            ));
        }
    }
    Ok(())
}

fn check_expectations(program: &Program) -> Result<()> {
    for e in &program.expectations {
        for v in &e.variants {
            if !program.variants.iter().any(|d| d.name == *v) {
                return Err(Error::at(
                    e.line,
                    format!("`expect` names `{v}`, which is not a `variant`"),
                ));
            }
        }
    }
    Ok(())
}

/// Every predicate over the program's states.
pub fn predicates(program: &Program) -> Vec<&Tokens> {
    let mut all: Vec<&Tokens> = program
        .invariants
        .iter()
        .chain(&program.transitions)
        .chain(&program.lemmas)
        .map(|p| &p.expr)
        .collect();
    for p in &program.properties {
        match &p.formula {
            Temporal::LeadsTo { p, q } => all.extend([p, q]),
            Temporal::AlwaysEventually { p }
            | Temporal::Eventually { p }
            | Temporal::EventuallyAlways { p } => all.push(p),
        }
    }
    all.extend(
        program
            .refinements
            .iter()
            .flat_map(|r| r.fields.iter().map(|(_, e)| e)),
    );
    all
}

/// A process answers a predicate only through its locals and `at(LABEL)`, `started()`, `done()`
/// and `panicked()`.
fn check_process_methods(program: &Program) -> Result<()> {
    for tokens in predicates(program) {
        for (i, t) in tokens.iter().enumerate() {
            let named =
                t.is_ident() && !(i > 0 && matches!(tokens[i - 1].text.as_str(), "." | "::"));
            let Some(proc) = program.procs.iter().find(|p| named && t.is(&p.name)) else {
                continue;
            };
            let member = tokens.get(i + 1).is_some_and(|n| n.is("["));
            let end = if member {
                group_end(tokens, i + 1)
            } else {
                i + 1
            };
            let [dot, method, open, ..] = &tokens[end..] else {
                continue;
            };
            let known = matches!(method.text.as_str(), "started" | "done" | "panicked")
                || method.text.starts_with("at_");
            if dot.is(".") && open.is("(") && !known && (member || method.is("enabled")) {
                return Err(Error::at(
                    method.line,
                    format!("a process has no `{}()`: a predicate reads the locals of `{}`, `at(LABEL)`, `started()`, `done()` and `panicked()`", method.text, proc.name),
                ));
            }
        }
    }
    Ok(())
}

fn check_predicates(program: &Program) -> Result<()> {
    check_process_methods(program)?;
    let proc_names: BTreeSet<&str> = program.procs.iter().map(|p| p.name.as_str()).collect();
    for t in &program.transitions {
        if let Some(bad) = free_identifiers(&t.expr)
            .into_iter()
            .find(|i| proc_names.contains(i.text.as_str()))
        {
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
            return Err(Error::at(
                r.line,
                format!("`refines {}`: no spec of that name", r.spec),
            ));
        };
        let mapped: Vec<&str> = r.fields.iter().map(|(f, _)| f.as_str()).collect();
        let vars: Vec<&str> = spec.vars.iter().map(|v| v.name.as_str()).collect();
        if let Some(missing) = vars.iter().find(|v| !mapped.contains(v)) {
            return Err(Error::at(
                r.line,
                format!("`refines {}` must map `{missing}`", r.spec),
            ));
        }
        if let Some(extra) = mapped.iter().find(|f| !vars.contains(f)) {
            return Err(Error::at(
                r.line,
                format!("spec `{}` has no variable `{extra}`", r.spec),
            ));
        }
    }
    Ok(())
}

fn check_fairness(program: &Program, symbols: &Symbols) -> Result<()> {
    for f in &program.fairness {
        let Some(proc) = program.procs.iter().find(|p| p.name == f.proc) else {
            return Err(Error::at(
                f.line,
                format!("`fair`: no proc or machine named `{}`", f.proc),
            ));
        };
        if proc.unfair {
            return Err(Error::at(
                f.line,
                format!("`{}` is `unfair`, so it cannot also be fair", f.proc),
            ));
        }
        if f.member.is_some() && !symbols.procs[&f.proc].indexed {
            return Err(Error::at(
                f.line,
                format!("`{}` is a single process: name it without an index", f.proc),
            ));
        }
    }
    Ok(())
}

/// A message type is linear unless it is `Copy` or has an `impl Drop`, as in Rattle. A type the
/// file does not declare is taken to be droppable.
pub fn is_droppable(program: &Program, ty: &str) -> bool {
    let declared = program
        .rust_items
        .iter()
        .find(|i| matches!(i.keyword.as_str(), "struct" | "enum") && i.name.as_deref() == Some(ty));
    let Some(item) = declared else { return true };
    let copy =
        item.attrs.windows(2).any(|w| w[0].is("derive")) && item.attrs.iter().any(|t| t.is("Copy"));
    let drop = program.rust_items.iter().any(|i| {
        i.keyword == "impl"
            && i.body
                .windows(3)
                .any(|w| w[0].is("Drop") && w[1].is("for") && w[2].text == ty)
    });
    copy || drop
}

fn check_mailboxes(program: &Program, symbols: &Symbols) -> Result<()> {
    for proc in &program.procs {
        let Some(mailbox) = &proc.mailbox else {
            continue;
        };
        let message = render(&mailbox.message);
        if mailbox.lossy && !is_droppable(program, &message) {
            return Err(Error::at(
                proc.line,
                format!("`{}`'s mailbox is lossy, so the network drops `{message}` values, but `{message}` is linear: derive `Copy` or implement `Drop`", proc.name),
            ));
        }
        let Some(reply) = &mailbox.reply else {
            continue;
        };
        let reply = render(reply);
        for sender in &program.procs {
            let mut sends_here = false;
            walk(&sender.body, &mut |s| {
                if let StmtKind::Send { target, .. } = &s.kind {
                    sends_here |= target.first().is_some_and(|t| t.text == proc.name);
                }
            });
            if sends_here && symbols.procs[&sender.name].message.as_deref() != Some(reply.as_str())
            {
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
    let prim = op
        .place()
        .and_then(|p| symbols.atomics.get(&p.name))
        .map(|(prim, _)| prim.clone());
    match op {
        Op::Load { .. } | Op::Swap { .. } | Op::Fetch { .. } => prim,
        Op::Cas { .. } => prim.map(|p| format!("Result<{p}, {p}>")),
        Op::Store { .. } | Op::Fence => Some("()".into()),
        Op::Choose(range) => infer(range, symbols, types),
    }
}

const PRIMS: &[&str] = &[
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "bool",
];

/// The type of an expression, when its first operand or its shape says it: a typed local, a param,
/// a `const`, a function's declared return type, a suffixed literal, a trailing `as T`, a
/// comparison, or one end of a range. `rustc` checks every guess, so a wrong one fails to compile
/// rather than changing the program.
pub fn infer(
    tokens: &[Token],
    symbols: &Symbols,
    types: &BTreeMap<String, String>,
) -> Option<String> {
    let range = split_top(tokens, "..");
    if range.len() == 2 {
        return infer(&range[0], symbols, types)
            .filter(|t| t != "i32")
            .or_else(|| infer(&range[1], symbols, types));
    }
    let first = tokens.first()?;
    if first.is("(") && matching_close(tokens, 0) == Some(tokens.len() - 1) {
        let parts: Vec<Tokens> = split_top(&tokens[1..tokens.len() - 1], ",")
            .into_iter()
            .filter(|p| !p.is_empty())
            .collect();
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
            return PRIMS
                .iter()
                .find(|p| first.text.ends_with(*p) && first.text.len() > p.len())
                .map(|p| p.to_string());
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
        matches!(
            t.text.as_str(),
            "==" | "!=" | "<=" | ">=" | "&&" | "||" | "<" | ">"
        ) && t.kind == Kind::Punct
            && !(i > 0 && top_level[i - 1].is("::"))
            && !top_level.get(i + 1).is_some_and(|n| n.is("::"))
    });
    if comparison || (first.is("!") && tokens.len() > 1) {
        return Some("bool".into());
    }
    if top_level.len() >= 2 && top_level[top_level.len() - 2].is("as") {
        let last = &top_level[top_level.len() - 1].text;
        if PRIMS.contains(&last.as_str()) {
            return Some(last.clone());
        }
    }
    let arithmetic = |t: Option<&Token>| {
        t.is_none_or(|t| {
            matches!(
                t.text.as_str(),
                "+" | "-" | "*" | "/" | "%" | "<<" | ">>" | "&" | "|" | "^"
            )
        })
    };
    let asks = top_level.len() >= 3
        && top_level[top_level.len() - 2].is(".")
        && matches!(
            top_level[top_level.len() - 1].text.as_str(),
            "is_ok" | "is_err" | "is_some" | "is_none" | "is_empty"
        )
        && top_level
            .iter()
            .all(|t| t.is_ident() || t.is(".") || t.is("::"));
    if asks {
        return Some("bool".into());
    }
    if let Some(ty) = types.get(&first.text) {
        let unwrapped = match render(&tokens[1..]).as_str() {
            ". ok ( ) . unwrap ( )" => type_arguments(ty, "Result").map(|a| a[0].clone()),
            ". unwrap ( )" => type_arguments(ty, "Option")
                .or_else(|| type_arguments(ty, "Result"))
                .map(|a| a[0].clone()),
            _ => None,
        };
        if unwrapped.is_some() {
            return unwrapped;
        }
    }
    if first.is_ident() {
        let known = types
            .get(&first.text)
            .or(symbols.params.get(&first.text))
            .or(symbols.consts.get(&first.text))
            .or(symbols.auxes.get(&first.text));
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
    None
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
    let inner = ty
        .replace(' ', "")
        .strip_prefix(name)?
        .strip_prefix('<')?
        .strip_suffix('>')?
        .to_string();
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
    let plain =
        |t: &Token| t.is_ident() && !t.is("_") && t.text.starts_with(|c: char| c.is_lowercase());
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

/// The model keeps locals by name, so a name that a destructuring `let` binds reaches no step
/// after the one that binds it.
fn check_destructured(stmts: &[Stmt]) -> Result<()> {
    for (i, s) in stmts.iter().enumerate() {
        let StmtKind::Rust(tokens) = &s.kind else {
            continue;
        };
        let Some(pattern) = let_pattern(tokens) else {
            continue;
        };
        let names = binders(pattern);
        let mut interleaved = false;
        for later in &stmts[i + 1..] {
            let mut read: Tokens = Vec::new();
            let same_step = matches!(
                later.kind,
                StmtKind::If { .. } | StmtKind::Match { .. } | StmtKind::For { .. }
            );
            if interleaved || (later.needs_lowering() && !same_step) {
                read.extend(later.tokens().into_iter().flatten().cloned());
            }
            interleaved |= later.needs_lowering();
            if interleaved {
                for child in later.children() {
                    walk(child, &mut |inner| {
                        read.extend(inner.tokens().into_iter().flatten().cloned())
                    });
                }
            }
            if let Some(t) = free_identifiers(&read)
                .into_iter()
                .find(|t| names.contains(&t.text))
            {
                return Err(Error::at(
                    s.line,
                    format!("`{0}` is bound by a pattern and read at line {1}, after an interleaving point: bind it with its own `let {0}: T = ..;`", t.text, t.line),
                ));
            }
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
) -> Result<()> {
    if lowered_level {
        check_destructured(stmts)?;
    }
    for s in stmts {
        if let (true, Some((leaves, t))) = (lowered_level, s.leaves()) {
            let instead = match leaves {
                Leaves::Process if t.is("?") => {
                    "a process returns nothing, so `match` on the value".to_string()
                }
                _ => format!(
                    "write `{0}` as its own statement, `{0};`, in an arm of an `if` or a `match`",
                    t.text
                ),
            };
            return Err(Error::at(
                t.line,
                format!(
                    "`{}` inside an expression would leave the statement around it: {instead}",
                    t.text
                ),
            ));
        }
        match &s.kind {
            StmtKind::Match {
                id,
                scrutinee,
                arms,
            } if lowered_level && s.needs_lowering() => {
                let Some(ty) = infer(scrutinee, symbols, types) else {
                    return Err(Error::at(
                        s.line,
                        "this matches a value across an interleaving point, so the value is part of the model state, and the prototype cannot infer its type: \
                         bind it first, `let v: T = ..;`, and match on `v`",
                    ));
                };
                for (head, _) in arms {
                    let (pattern, _) = arm_parts(head);
                    if let Some(t) = pattern.iter().find(|t| t.is("mut") || t.is("ref")) {
                        return Err(Error::at(
                            t.line,
                            format!("`{}` in a pattern whose arm contains an interleaving point (prototype limit): bind the name, then copy it with `let`", t.text),
                        ));
                    }
                    type_pattern(&pattern, &ty, types);
                    info.real_locals.extend(binders(&pattern));
                }
                hoist(info, &format!("__dg_match_{id}"), ty, false, s.line)?;
                hoist(
                    info,
                    &format!("__dg_arm_{id}"),
                    "usize".into(),
                    false,
                    s.line,
                )?;
            }
            StmtKind::Let {
                name, ty, aux, rhs, ..
            } => {
                if RESERVED.contains(&name.as_str()) {
                    return Err(Error::at(s.line, format!("`{name}` is a reserved name")));
                }
                if symbols.atomics.contains_key(name)
                    || symbols.mutexes.contains_key(name)
                    || symbols.auxes.contains_key(name)
                {
                    return Err(Error::at(
                        s.line,
                        format!("local `{name}` shadows a shared or aux variable"),
                    ));
                }
                if *aux {
                    info.aux_locals.insert(name.clone());
                } else {
                    info.real_locals.insert(name.clone());
                }
                let ty = match (ty, rhs) {
                    (Some(ty), _) => Some(render(ty)),
                    (None, Rhs::Op(op)) => op_type(op, symbols, types),
                    (None, Rhs::Expr(e)) => infer(e, symbols, types),
                };
                if let Some(ty) = &ty {
                    types.insert(name.clone(), ty.clone());
                }
                if lowered_level || *aux {
                    let Some(ty) = ty else {
                        let what = if name.starts_with("__dg_") {
                            format!("`{}`", s.source)
                        } else {
                            format!("`let {name}`")
                        };
                        return Err(Error::at(
                            s.line,
                            format!("{what} needs a type: it lives across an interleaving point, so it is part of the model state, and the prototype cannot infer it"),
                        ));
                    };
                    hoist(info, name, ty, *aux, s.line)?;
                }
            }
            StmtKind::For { var, iter, .. } if lowered_level && s.needs_lowering() => {
                if !var.chars().all(|c| c.is_alphanumeric() || c == '_') {
                    return Err(Error::at(s.line, "a `for` loop containing an interleaving point binds one name (prototype limit)"));
                }
                if split_top(iter, "..").len() != 2 {
                    return Err(Error::at(s.line, "a `for` loop containing an interleaving point must range over `lo..hi` (prototype limit)"));
                }
                let Some(ty) = infer(iter, symbols, types) else {
                    return Err(Error::at(
                        s.line,
                        format!("`for {var}` contains an interleaving point, so `{var}` is model state, and the prototype cannot infer its type: suffix a literal (`0u64..`) or cast an end (`..n as u64`)"),
                    ));
                };
                info.real_locals.insert(var.clone());
                types.insert(var.clone(), ty.clone());
                hoist(info, var, ty.clone(), false, s.line)?;
                hoist(info, &format!("__end_{var}"), ty, false, s.line)?;
            }
            StmtKind::For { var, iter, .. } => {
                if let Some(ty) = infer(iter, symbols, types) {
                    types.insert(var.clone(), ty);
                }
            }
            _ => {}
        }
        let lower_children = lowered_level
            && if matches!(s.kind, StmtKind::Receive { .. }) {
                s.receive_needs_arm_lowering()
            } else {
                s.needs_lowering()
            };
        if let StmtKind::Receive { id, .. } = &s.kind {
            if lowered_level && s.receive_needs_arm_lowering() {
                hoist(
                    info,
                    &format!("__dg_received_{id}"),
                    "Option<(usize, __Message)>".into(),
                    false,
                    s.line,
                )?;
                hoist(
                    info,
                    &format!("__dg_arm_{id}"),
                    "usize".into(),
                    false,
                    s.line,
                )?;
            }
        }
        for child in s.children() {
            collect_hoisted(child, info, symbols, types, lower_children)?;
        }
    }
    Ok(())
}

fn hoist(info: &mut ProcInfo, name: &str, ty: String, aux: bool, line: u32) -> Result<()> {
    if let Some(existing) = info.hoisted.iter().find(|h| h.name == name) {
        if existing.ty != ty || existing.aux != aux {
            return Err(Error::at(
                line,
                format!("`{name}` is declared again with a different type"),
            ));
        }
        return Ok(());
    }
    info.hoisted.push(Hoisted {
        name: name.to_string(),
        ty,
        aux,
        line,
    });
    Ok(())
}

/// A lock the checker is inside: the guard's name, the lock and its level.
struct Held {
    guard: String,
    lock: String,
    level: Option<u32>,
}

struct Checker<'a> {
    program: &'a Program,
    symbols: &'a Symbols,
    info: &'a ProcInfo,
    proc: &'a Proc,
    locks: Vec<Held>,
    loops: usize,
}

const ASSIGNMENT_OPS: &[&str] = &[
    "=", "+=", "-=", "*=", "/=", "%=", "^=", "&=", "|=", "<<=", ">>=",
];

pub fn free_identifiers(tokens: &[Token]) -> Vec<&Token> {
    let mut out = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        if !t.is_ident() {
            continue;
        }
        let before = i.checked_sub(1).map(|j| tokens[j].text.as_str());
        let after = tokens.get(i + 1).map(|t| t.text.as_str());
        if matches!(before, Some(".") | Some("::"))
            || matches!(after, Some("::") | Some("!") | Some(":"))
        {
            continue;
        }
        out.push(t);
    }
    out
}

/// The variants of the enum `ty`, when the file declares it.
fn enum_variants(program: &Program, ty: &str) -> Option<Vec<String>> {
    let item = program
        .rust_items
        .iter()
        .find(|i| i.keyword == "enum" && i.name.as_deref() == Some(ty))?;
    let open = item.body.iter().position(|t| t.is("{"))?;
    let inner = &item.body[open + 1..item.body.len() - 1];
    Some(
        split_top(inner, ",")
            .iter()
            .filter_map(|v| v.iter().find(|t| t.is_ident()).map(|t| t.text.clone()))
            .collect(),
    )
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
            let variant = alt
                .iter()
                .position(|t| t.is("::"))
                .and_then(|i| alt.get(i + 1))?;
            let rest = &alt[alt.iter().position(|t| t.is("::"))? + 2..];
            let irrefutable = rest.iter().all(|t| {
                t.is_ident()
                    || matches!(
                        t.text.as_str(),
                        "_" | ".." | "," | ":" | "{" | "}" | "(" | ")"
                    )
            });
            irrefutable.then(|| Some(variant.text.clone()))
        })
        .collect()
}

impl Checker<'_> {
    fn held(&self, name: &str) -> Option<&Held> {
        self.locks.iter().find(|h| h.guard == name)
    }

    fn real(&self, tokens: &[Token]) -> Result<()> {
        for (i, t) in tokens.iter().enumerate() {
            if t.is("announce") && tokens.get(i + 1).is_some_and(|n| n.is("(")) {
                return Err(Error::at(
                    t.line,
                    "`announce(..)` is callable only in `aux` code",
                ));
            }
        }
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
            return Err(Error::at(
                t.line,
                format!(
                    "aux code may not `{}` out of its block: erasing it would change the program",
                    t.text
                ),
            ));
        }
        for (i, t) in tokens.iter().enumerate() {
            let assigned = tokens
                .get(i + 1)
                .is_some_and(|n| ASSIGNMENT_OPS.contains(&n.text.as_str()));
            let free = i == 0 || !matches!(tokens[i - 1].text.as_str(), "." | "::" | "let" | "mut");
            if assigned
                && free
                && t.is_ident()
                && self.info.real_locals.contains(&t.text)
                && !self.info.aux_locals.contains(&t.text)
            {
                return Err(Error::at(
                    t.line,
                    format!("aux code assigns real variable `{}`", t.text),
                ));
            }
            if assigned
                && free
                && (self.symbols.atomics.contains_key(&t.text)
                    || self.symbols.mutexes.contains_key(&t.text))
            {
                return Err(Error::at(
                    t.line,
                    format!("aux code assigns shared variable `{}`", t.text),
                ));
            }
            if assigned && free && self.held(&t.text).is_some() {
                return Err(Error::at(
                    t.line,
                    format!("aux code assigns through the guard `{}`", t.text),
                ));
            }
        }
        Ok(())
    }

    fn place(&self, place: &Place, line: u32) -> Result<()> {
        let Some((_, is_array)) = self.symbols.atomics.get(&place.name) else {
            return Err(Error::at(
                line,
                format!("`{}` is not a shared atomic", place.name),
            ));
        };
        match (&place.index, is_array) {
            (Some(index), true) => self.real(index),
            (None, false) => Ok(()),
            (Some(_), false) => Err(Error::at(line, format!("`{}` is not an array", place.name))),
            (None, true) => Err(Error::at(
                line,
                format!("`{}` is an array: index it", place.name),
            )),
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

    fn op(&self, op: &Op, line: u32) -> Result<()> {
        if let Some(place) = op.place() {
            self.place(place, line)?;
        }
        match op {
            Op::Load { until, .. } => {
                if let Some((_, cond)) = until {
                    self.not_under_level("`load .. until` waits", line)?;
                    self.real(cond)?;
                }
                Ok(())
            }
            Op::Store { value, .. } | Op::Swap { value, .. } | Op::Fetch { value, .. } => {
                self.real(value)
            }
            Op::Cas { old, new, .. } => {
                self.real(old)?;
                self.real(new)
            }
            Op::Fence => Ok(()),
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
            None => Err(Error::at(
                line,
                format!(
                    "{what} needs a mailbox: declare `{} mailbox<M>`",
                    self.proc.name
                ),
            )),
        }
    }

    fn receive(&mut self, s: &Stmt, arms: &[ReceiveArm], timeout: &Option<Timeout>) -> Result<()> {
        let message = self.message_type(s.line, "`receive`")?;
        self.not_under_level("`receive` waits", s.line)?;
        let linear = !is_droppable(self.program, &message);
        for arm in arms {
            if arm.from.is_some() && self.proc.mailbox.as_ref().is_some_and(|m| m.unordered) {
                return Err(Error::at(
                    arm.line,
                    format!(
                        "`from` needs the sender, which `{}`'s unordered mailbox does not keep",
                        self.proc.name
                    ),
                ));
            }
            if linear && arm.pattern.iter().any(|t| t.is("..") || t.is("_")) {
                return Err(Error::at(
                    arm.line,
                    format!("`{message}` is linear, so an arm must consume every field: this pattern discards some with `_` or `..` (derive `Copy` or implement `Drop` to allow it)"),
                ));
            }
            if let Some(guard) = &arm.guard {
                self.real(guard)?;
            }
            if arm.total || self.proc.total {
                self.total(&arm.body, arm.line)?;
            }
            self.stmts(&arm.body)?;
        }
        if self.proc.total {
            self.exhaustive(arms, timeout, &message, s.line)?;
        }
        if let Some(timeout) = timeout {
            if let Some(duration) = &timeout.duration {
                self.real(duration)?;
            }
            self.stmts(&timeout.body)?;
        }
        Ok(())
    }

    /// `#[total]`: every receive handles every variant of its message type with an arm that has no
    /// guard, or has an unguarded catch-all.
    fn exhaustive(
        &self,
        arms: &[ReceiveArm],
        timeout: &Option<Timeout>,
        message: &str,
        line: u32,
    ) -> Result<()> {
        let covered: Vec<Option<String>> = arms
            .iter()
            .filter(|a| a.guard.is_none())
            .flat_map(|a| arm_covers(&a.pattern))
            .collect();
        if covered.contains(&None) || timeout.is_some() {
            return Ok(());
        }
        let Some(variants) = enum_variants(self.program, message) else {
            return Err(Error::at(line, format!("`#[total]` `{}`: this receive needs a catch-all arm, since `{message}` is not an enum in this file", self.proc.name)));
        };
        if let Some(missing) = variants
            .iter()
            .find(|v| !covered.contains(&Some((*v).clone())))
        {
            return Err(Error::at(
                line,
                format!(
                    "`#[total]` `{}`: this receive has no unguarded arm for `{message}::{missing}`",
                    self.proc.name
                ),
            ));
        }
        Ok(())
    }

    /// `#[total]`: every lock taken in `body` has a level.
    fn total(&self, body: &[Stmt], line: u32) -> Result<()> {
        let mut unleveled = None;
        walk(body, &mut |s| {
            if let StmtKind::Lock { lock, .. } = &s.kind {
                if self
                    .symbols
                    .mutexes
                    .get(lock)
                    .is_some_and(|(_, level)| level.is_none())
                {
                    unleveled.get_or_insert((lock.clone(), s.line));
                }
            }
        });
        match unleveled {
            Some((lock, at)) => Err(Error::at(
                at,
                format!("`#[total]` code (from line {line}) takes `{lock}`, which has no level"),
            )),
            None => Ok(()),
        }
    }

    fn stmt(&mut self, s: &Stmt) -> Result<()> {
        match &s.kind {
            StmtKind::Let {
                aux: true,
                rhs: Rhs::Expr(e),
                ..
            } => self.aux(e),
            StmtKind::Let {
                rhs: Rhs::Expr(e), ..
            } => self.real(e),
            StmtKind::Let {
                rhs: Rhs::Op(op), ..
            }
            | StmtKind::OpStmt(op) => self.op(op, s.line),
            StmtKind::Assign { name, op } => {
                if self.info.aux_locals.contains(name) {
                    return Err(Error::at(
                        s.line,
                        format!("aux `{name}` cannot receive a real atomic result"),
                    ));
                }
                self.op(op, s.line)
            }
            StmtKind::Lock {
                guard,
                lock,
                index,
                until,
                body,
            } => {
                let Some((_, level)) = self.symbols.mutexes.get(lock) else {
                    return Err(Error::at(s.line, format!("`{lock}` is not a shared Mutex")));
                };
                match (index, self.symbols.lock_arrays.contains(lock)) {
                    (Some(_), false) => {
                        return Err(Error::at(s.line, format!("`{lock}` is not an array")))
                    }
                    (None, true) => {
                        return Err(Error::at(
                            s.line,
                            format!("`{lock}` is an array of locks: index it"),
                        ))
                    }
                    (Some(index), true) => self.real(index)?,
                    (None, false) => {}
                }
                if index.is_none() && self.locks.iter().any(|h| h.lock == *lock) {
                    return Err(Error::at(
                        s.line,
                        format!("`{lock}` is already locked here: it would deadlock"),
                    ));
                }
                if let Some(outer) = self
                    .locks
                    .iter()
                    .filter_map(|h| h.level.map(|l| (l, &h.lock)))
                    .min()
                {
                    match level {
                        None => {
                            return Err(Error::at(s.line, format!("`{lock}` has no level, and is taken while holding `{}`, which has one", outer.1)))
                        }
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
                    self.not_under_level("`lock .. until` waits", s.line)?;
                    self.real(cond)?;
                }
                if self.proc.total && level.is_none() {
                    return Err(Error::at(
                        s.line,
                        format!(
                            "`#[total]` `{}` takes `{lock}`, which has no level",
                            self.proc.name
                        ),
                    ));
                }
                self.locks.push(Held {
                    guard: guard.clone(),
                    lock: lock.clone(),
                    level: *level,
                });
                let result = self.stmts(body);
                self.locks.pop();
                result
            }
            StmtKind::Send {
                target, message, ..
            } => {
                if let Some(first) = target.first() {
                    if let Some(sym) = self.symbols.procs.get(&first.text) {
                        if sym.message.is_none() {
                            return Err(Error::at(
                                s.line,
                                format!(
                                    "`{}` has no mailbox, so nothing can be sent to it",
                                    first.text
                                ),
                            ));
                        }
                    }
                }
                self.real(target)?;
                self.real(message)
            }
            StmtKind::Receive { arms, timeout, .. } => self.receive(s, arms, timeout),
            StmtKind::Goto(_) => unreachable!("the parser resolves goto"),
            StmtKind::Aux(tokens) => self.aux(tokens),
            StmtKind::Rust(e) => self.real(e),
            StmtKind::Label(_) | StmtKind::Pause => Ok(()),
            StmtKind::Start { proc, member } => {
                let Some(sym) = self.symbols.procs.get(proc) else {
                    return Err(Error::at(
                        s.line,
                        format!("`start {proc}`: no proc or machine of that name"),
                    ));
                };
                if !sym.dormant {
                    return Err(Error::at(
                        s.line,
                        format!("`start {proc}`: only a `dormant` process is started"),
                    ));
                }
                if member.is_some() != sym.indexed {
                    return Err(Error::at(
                        s.line,
                        format!(
                            "`start {proc}` names {} member",
                            if sym.indexed { "one" } else { "no" }
                        ),
                    ));
                }
                member.as_ref().map_or(Ok(()), |m| self.real(m))
            }
            StmtKind::If {
                cond,
                then,
                otherwise,
            } => {
                if s.needs_lowering() && cond.first().is_some_and(|t| t.is("let")) {
                    return Err(Error::at(s.line, "`if let` may not contain an interleaving point here (prototype limit): use `match`"));
                }
                self.real(cond)?;
                self.stmts(then)?;
                if let Some(o) = otherwise {
                    self.stmts(o)?;
                }
                Ok(())
            }
            StmtKind::While { cond, body } => {
                self.real(cond)?;
                self.looped(body)
            }
            StmtKind::Loop { body } => self.looped(body),
            StmtKind::For { iter, body, .. } => {
                self.real(iter)?;
                self.looped(body)
            }
            StmtKind::Match {
                scrutinee, arms, ..
            } => {
                self.real(scrutinee)?;
                for (head, body) in arms {
                    if let (_, Some(guard)) = arm_parts(head) {
                        self.real(&guard)?;
                    }
                    self.stmts(body)?;
                }
                Ok(())
            }
            StmtKind::Block(body) => self.stmts(body),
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

    fn looped(&mut self, body: &[Stmt]) -> Result<()> {
        self.loops += 1;
        let result = self.stmts(body);
        self.loops -= 1;
        result
    }
}
