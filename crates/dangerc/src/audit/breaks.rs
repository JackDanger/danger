//! Deliberate breaks of a program, each one a bug that real concurrent code has had. Every break
//! of a file is compiled into one checker, which turns on one at a time.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::*;
use crate::lexer::{pretty, render, Token};
use crate::sema::{free_identifiers, Hoisted, ProcInfo, Symbols};
use crate::sugar::toks;

/// The function a broken program asks whether a break is on. Its number is the argument.
pub const ASK: &str = "__danger_broken";
/// The same for a break of a claim, which no step asks about.
pub const TURNED: &str = "__danger_turned";
/// Starts the name of the number of a break of an assertion, which is known once every break of the
/// program has one.
const LATER: &str = "__DANGER_LATER_";
/// Written in a lock's `until`: the region runs without the lock.
pub const UNLOCKED: &str = "__danger_unlocked";
/// Written in a lock's `until`: the region works on a copy it read earlier.
pub const TORN: &str = "__danger_torn";
/// Written in a lock's `until`: the lock is never released.
pub const HELD: &str = "__danger_held";

#[derive(Debug, Clone)]
pub struct Break {
    /// `break_PROC_KIND_PLACE`, which stays the same when lines move.
    pub id: String,
    pub line: u32,
    pub what: String,
}

pub struct Broken {
    pub program: Program,
    pub breaks: Vec<Break>,
    /// The breaks that turn around a comparison in a claim, each with the claim's name. An
    /// assertion has none.
    pub claims: Vec<(usize, String)>,
    /// The breaks that only weaken an ordering, each with the [`site`] of its operation.
    pub orderings: Vec<(usize, u64)>,
}

/// A break of the statements `first..=last` of one block.
struct Cut {
    first: usize,
    last: usize,
    number: usize,
    instead: Vec<Stmt>,
}

struct Cutter<'a> {
    symbols: &'a Symbols,
    on: &'a [String],
    variants: BTreeSet<&'a str>,
    proc: String,
    locals: BTreeSet<String>,
    /// The guards in scope, each with its lock.
    guards: Vec<(String, String)>,
    /// Each local that an operation sets, with the operation as the source writes it.
    set_by: BTreeMap<String, String>,
    breaks: Vec<Break>,
    ids: BTreeMap<String, usize>,
    extra: Vec<Hoisted>,
    types: Vec<String>,
    orderings: Vec<(usize, u64)>,
}

/// The program with every break in it, all off. `infos` gains the locals the breaks need. The breaks
/// of claims come after those of the program, whose numbers do not depend on what is claimed.
pub fn all(program: &Program, symbols: &Symbols, infos: &mut [ProcInfo], on: &[String], claims: bool) -> Broken {
    let mut broken = program.clone();
    let mut next_origin = 0u32;
    for proc in &mut broken.procs {
        let _ = walk_mut(&mut proc.body, &mut |s| {
            tag_origin(&mut s.source, next_origin);
            next_origin += 1;
            Ok(())
        });
    }
    let mut cutter = Cutter {
        symbols,
        on,
        variants: program.variants.iter().map(|v| v.name.as_str()).collect(),
        proc: String::new(),
        locals: BTreeSet::new(),
        guards: Vec::new(),
        set_by: BTreeMap::new(),
        breaks: Vec::new(),
        ids: BTreeMap::new(),
        extra: Vec::new(),
        types: Vec::new(),
        orderings: Vec::new(),
    };
    let mut turned = Vec::new();
    let shared: BTreeSet<&str> = symbols.atomics.keys().chain(symbols.mutexes.keys()).chain(symbols.auxes.keys()).map(String::as_str).collect();
    for (proc, info) in broken.procs.iter_mut().zip(infos.iter()).filter(|_| claims) {
        let index = proc.index.as_ref().map(|(v, _, _)| v.as_str());
        let state = |name: &str| shared.contains(name) || info.hoisted.iter().any(|h| h.name == name && index != Some(name));
        turn_assertions(&mut proc.body, &proc.name, &state, &mut turned);
    }
    for (proc, info) in broken.procs.iter_mut().zip(infos) {
        // A component's summary or environment is the boundary a proof rests on, not code to break.
        if proc.name.starts_with(crate::component::GENERATED) {
            continue;
        }
        cutter.proc.clone_from(&proc.name);
        cutter.locals = info.hoisted.iter().map(|h| h.name.clone()).chain(info.real_locals.iter().cloned()).collect();
        cutter.set_by.clear();
        walk(&proc.body, &mut |s| {
            if let (Some(name), Some(op)) = (bound(s), s.op()) {
                if op.is_interleaving_point() {
                    cutter.set_by.insert(name.to_string(), source_of(s));
                }
            }
        });
        proc.body = cutter.block(&proc.body);
        info.hoisted.append(&mut cutter.extra);
    }
    let mut found = Vec::new();
    for turn in turned {
        cutter.proc = turn.proc;
        found.push((cutter.new_break("turned", &turn.place, turn.line, turn.what), String::new()));
    }
    let procs: BTreeSet<&str> = program.procs.iter().map(|p| p.name.as_str()).collect();
    let state = |name: &str| shared.contains(name) || procs.contains(name);
    let rules = broken.invariants.iter_mut().map(|i| (&i.name, &mut i.expr)).chain(broken.transitions.iter_mut().map(|t| (&t.name, &mut t.expr)));
    // `CV_lost_wakeup` is the compiler's claim (src/parser/wakeups.rs), not one to question.
    for (name, expr) in rules.filter(|(_, expr)| claims && !expr.iter().any(|t| t.text.starts_with("__lw_"))) {
        cutter.proc.clone_from(name);
        let line = expr.first().map_or(0, |t| t.line);
        let mut asked = Vec::new();
        for (at, place, how) in comparisons(expr, &state) {
            let number = cutter.new_break("turned", &place, line, format!("{how} in the claim `{name}`"));
            asked.push((at, format!("{TURNED}({number})")));
            found.push((number, name.clone()));
        }
        turn(expr, asked);
    }
    Broken { program: broken, breaks: cutter.breaks, claims: found, orderings: cutter.orderings }
}

/// The number of the break of an assertion that this name stands for.
pub fn assertion(claims: &[(usize, String)], name: &str) -> Option<usize> {
    let place: usize = name.strip_prefix(LATER)?.parse().ok()?;
    claims.iter().filter(|(_, claim)| claim.is_empty()).nth(place).map(|(number, _)| *number)
}

/// The constants that the breaks of assertions name.
pub fn later(claims: &[(usize, String)]) -> String {
    let numbers = claims.iter().filter(|(_, name)| name.is_empty()).enumerate();
    numbers.map(|(k, (number, _))| format!("const {LATER}{k}: u32 = {number};\n")).collect()
}

/// A comparison in an assertion that a break turns around.
struct Turn {
    proc: String,
    place: String,
    line: u32,
    what: String,
    /// For the judge of a contract on return: its name and the comparison's place in it. The judge
    /// stands at every return, and each copy is the same claim, so one break turns them all.
    contract: Option<(String, usize)>,
}

fn turn_assertions(body: &mut [Stmt], proc: &str, state: &dyn Fn(&str) -> bool, found: &mut Vec<Turn>) {
    for s in body {
        let line = s.line;
        if let StmtKind::Aux(tokens) | StmtKind::Rust(tokens) = &mut s.kind {
            // `__dg_ret_NAME |= !(COND);`: the judge of `ensures NAME on return`, turned as an assertion
            // is. Its break changes what the program records, so it is searched as one of an assertion.
            if let Some(name) = tokens.first().and_then(|t| t.text.strip_prefix(crate::parser::RETURN_BROKE)).map(str::to_owned) {
                let Some(open) = tokens.iter().position(|t| t.is("(")) else { continue };
                let end = crate::rename::group_end(tokens, open);
                let cond: Tokens = tokens[open + 1..end - 1].to_vec();
                let mut asked = cond.clone();
                let mut turns = Vec::new();
                for (at, place, how) in comparisons(&cond, state) {
                    let key = Some((name.clone(), at));
                    let number = found.iter().position(|t| t.contract == key).unwrap_or_else(|| {
                        found.push(Turn { proc: proc.to_string(), place, line, what: format!("{how} in the contract `{name}`"), contract: key });
                        found.len() - 1
                    });
                    turns.push((at, format!("{ASK}({LATER}{number})")));
                }
                turn(&mut asked, turns);
                tokens.splice(open + 1..end - 1, asked);
                continue;
            }
            let starts: Vec<usize> = (0..tokens.len()).filter(|&i| tokens[i].is("assert") && tokens.get(i + 1).is_some_and(|t| t.is("!"))).collect();
            for at in starts.into_iter().rev() {
                let end = crate::rename::group_end(tokens, at + 2);
                let parts = crate::sugar::split_top(&tokens[at + 3..end.max(at + 4) - 1], ",");
                let Some(cond) = parts.first() else { continue };
                let (mut asked, mut turns, length) = (cond.clone(), Vec::new(), cond.len());
                for (at, place, how) in comparisons(cond, state) {
                    turns.push((at, format!("{ASK}({LATER}{})", found.len())));
                    let shown = render(cond).replace(" . ", ".").replace("* ", "*");
                    found.push(Turn { proc: proc.to_string(), place, line, what: format!("{how} in `assert!({shown})`"), contract: None });
                }
                // Without a message of its own it would print the condition with the breaks in it.
                let shown = (!turns.is_empty() && parts.len() == 1).then(|| format!(", \"{{}}\", {:?}", format!("assertion failed: {}", pretty(cond))));
                turn(&mut asked, turns);
                asked.extend(shown.into_iter().flat_map(|text| toks(&text, line)));
                tokens.splice(at + 3..at + 3 + length, asked);
            }
        }
        s.children_mut().into_iter().for_each(|child| turn_assertions(child, proc, state, found));
    }
}

/// Makes each of these comparisons depend on a break: the answer is the opposite when that is on.
fn turn(tokens: &mut Tokens, mut found: Vec<(usize, String)>) {
    while let Some((at, ask)) = found.pop() {
        let (left, right) = sides(tokens, at);
        let line = tokens[at].line;
        tokens.splice(right.end..right.end, toks(&format!(") != {ask})"), line));
        tokens.splice(left.start..left.start, toks("((", line));
        found.iter_mut().filter(|(other, _)| *other >= left.start).for_each(|(other, _)| *other += 2);
    }
}

/// What stands on either side of the comparison at `at`.
fn sides(tokens: &[Token], at: usize) -> (std::ops::Range<usize>, std::ops::Range<usize>) {
    let bars = closures(tokens);
    let stops = |i: usize| bars.contains(&i) || matches!(tokens[i].text.as_str(), "&&" | "||" | "," | ";" | "=>" | "=" | "return" | "if" | "in" | "{" | "}");
    let edge = |step: &mut dyn Iterator<Item = usize>, open: [&str; 3], close: [&str; 3]| {
        let (mut depth, mut last) = (0, at);
        for i in step {
            let t = tokens[i].text.as_str();
            if close.contains(&t) {
                if depth == 0 {
                    break;
                }
                depth -= 1;
            } else if depth == 0 && stops(i) {
                break;
            }
            depth += i32::from(open.contains(&t));
            last = i;
        }
        last
    };
    let (open, close) = (["(", "[", "{"], [")", "]", "}"]);
    let left = edge(&mut (0..at).rev(), close, open);
    // `x <= if c { a } else { b }`: the right side is the whole `if` or `match`, which `stops` would cut.
    let right = branches_end(tokens, at + 1).unwrap_or_else(|| edge(&mut (at + 1..tokens.len()), open, close));
    (left..at, at + 1..right + 1)
}

/// The last token of the `if .. { .. } else ..` or `match .. { .. }` that starts at `start`.
fn branches_end(tokens: &[Token], start: usize) -> Option<usize> {
    let first = tokens.get(start)?;
    if !first.is("if") && !first.is("match") {
        return None;
    }
    // The block after the condition or scrutinee: the first `{` outside brackets.
    let body = |from: usize| {
        let mut depth = 0i32;
        for (i, token) in tokens.iter().enumerate().skip(from) {
            match token.text.as_str() {
                "(" | "[" => depth += 1,
                ")" | "]" => depth -= 1,
                "{" if depth == 0 => return Some(i),
                _ => {}
            }
        }
        None
    };
    let mut end = crate::rename::group_end(tokens, body(start + 1)?) - 1;
    while first.is("if") && tokens.get(end + 1).is_some_and(|t| t.is("else")) {
        let next = end + 2;
        let open = if tokens.get(next).is_some_and(|t| t.is("if")) { body(next + 1)? } else { next };
        if !tokens.get(open).is_some_and(|t| t.is("{")) {
            return None;
        }
        end = crate::rename::group_end(tokens, open) - 1;
    }
    Some(end)
}

/// The bars around the parameters of closures. Any other is an operator.
fn closures(tokens: &[Token]) -> BTreeSet<usize> {
    let mut bars = BTreeSet::new();
    let starts = |i: usize| i == 0 || matches!(tokens[i - 1].text.as_str(), "(" | "," | "=" | "{" | ";" | "=>" | "move" | "return" | "&&" | "||");
    for i in (0..tokens.len()).filter(|&i| tokens[i].is("|")) {
        if !bars.contains(&i) && starts(i) {
            bars.extend(std::iter::once(i).chain((i + 1..tokens.len()).find(|&j| tokens[j].is("|"))));
        }
    }
    bars
}

/// Whether the `<` or `>` at `at` belongs to a type.
fn generic(tokens: &[Token], at: usize) -> bool {
    let before = |k: usize| at.checked_sub(k).map_or("", |i| tokens[i].text.as_str());
    let camel = |t: &str| t.starts_with(|c: char| c.is_ascii_uppercase()) && t.contains(|c: char| c.is_ascii_lowercase());
    before(1) == "::" || camel(before(1))
}

/// The comparisons that name some state, each with its place, that state and what turning it around
/// does.
fn comparisons(tokens: &[Token], state: &dyn Fn(&str) -> bool) -> Vec<(usize, String, String)> {
    let types = tokens.iter().enumerate().any(|(i, t)| t.is("<") && generic(tokens, i));
    let opposite = |t: &Token| {
        Some(match t.text.as_str() {
            "==" => "!=",
            "!=" => "==",
            "<=" => ">",
            ">=" => "<",
            "<" if !types => ">=",
            ">" if !types => "<=",
            _ => return None,
        })
    };
    let one = |(at, t): (usize, &Token)| {
        let to = opposite(t)?;
        let (left, right) = sides(tokens, at);
        let named = |side: std::ops::Range<usize>| free_identifiers(&tokens[side]).into_iter().find(|t| state(&t.text)).map(|t| t.text.clone());
        let place = named(left).or_else(|| named(right))?;
        Some((at, place, format!("`{}` becomes `{to}`", t.text)))
    };
    tokens.iter().enumerate().filter_map(one).collect()
}

/// A number for an operation of a process, the same in the original and in what the audit makes of it.
pub fn site(proc: &str, line: u32, op: &Op) -> u64 {
    let kind = match op {
        Op::Load { .. } => "load",
        Op::Store { .. } => "store",
        Op::Swap { .. } => "swap",
        Op::Fetch { .. } => "fetch",
        Op::Cas { .. } => "cas",
        Op::Fence { .. } | Op::Choose(_) => "",
    };
    let text = format!("{proc} {line} {kind} {} {:?}", op.place().map_or(String::new(), shown), op.orderings());
    text.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3))
}

pub fn asks(cond: &[Token]) -> bool {
    cond.first().is_some_and(|t| t.is(ASK))
}

fn at_index(place: &Place) -> String {
    place.index.as_ref().map_or(String::new(), |i| format!("[{}]", render(i).trim()))
}

fn shown(place: &Place) -> String {
    format!("{}{}", place.name, at_index(place)).replace(" ", "")
}

/// Separates a statement's source text from the origin tag attached by [`all`].
pub(crate) fn split_origin(source: &str) -> (&str, Option<u32>) {
    match source.rsplit_once('\u{1e}') {
        Some((text, id)) => match id.parse::<u32>() {
            Ok(id) => (text, Some(id)),
            Err(_) => (source, None),
        },
        None => (source, None),
    }
}

fn strip_origin(source: &str) -> &str {
    split_origin(source).0
}

fn tag_origin(source: &mut String, id: u32) {
    let clean = strip_origin(source).len();
    source.truncate(clean);
    source.push('\u{1e}');
    source.push_str(&id.to_string());
}

/// Whether the statement is the compiler's own, such as the host's (src/parser/host.rs): its lock,
/// its condition or its name is one that only the compiler writes. Breaking it would test the
/// compiler, not the program's claims. The statements inside it are the program's, and are broken.
fn machinery(s: &Stmt) -> bool {
    let named = |tokens: &[Token]| tokens.iter().any(|t| t.is_ident() && t.text.starts_with("__") && !t.text.starts_with("__dg"));
    match &s.kind {
        // A timed acquire's wait under the semaphore's lock is the host's too.
        StmtKind::Lock { lock, guard, .. } => lock.starts_with("__") || guard.starts_with("__dg_acquire_t"),
        StmtKind::If { cond, .. } | StmtKind::While { cond, .. } => named(cond),
        StmtKind::Let { name, .. } | StmtKind::Assign { name, .. } => name.starts_with("__") && !name.starts_with("__dg"),
        _ => s.op().and_then(Op::place).is_some_and(|p| p.name.starts_with("__") && !p.name.starts_with("__dg")),
    }
}

fn source_of(s: &Stmt) -> String {
    let text = strip_origin(&s.source).trim().trim_end_matches(';').trim_end().replace(" : ", ": ").replace(" @ ", "@");
    match text.split_once("until | ") {
        Some((op, until)) => format!("{op}until |{}", until.replacen(" | ", "| ", 1)),
        None => text,
    }
}

/// The local a statement's operation is stored in.
fn bound(s: &Stmt) -> Option<&str> {
    match &s.kind {
        StmtKind::Let { name, rhs: Rhs::Op(_), .. } | StmtKind::Assign { name, .. } => Some(name),
        _ => None,
    }
}

fn mentions(s: &Stmt, name: &str) -> bool {
    s.tokens().into_iter().flatten().any(|t| t.is(name))
}

fn independent(a: &Stmt, b: &Stmt) -> bool {
    let free = |a: &Stmt, b: &Stmt| bound(a).is_none_or(|n| !mentions(b, n) && bound(b) != Some(n));
    free(a, b) && free(b, a)
}

fn statement(line: u32, source: &str, kind: StmtKind) -> Stmt {
    Stmt { line, source: source.to_string(), kind }
}

fn rust(line: u32, text: &str) -> Stmt {
    statement(line, "", StmtKind::Rust(toks(text, line)))
}

/// `s` with its operation replaced, keeping where the result goes.
fn with_op(s: &Stmt, source: &str, op: Op) -> Stmt {
    let mut next = s.clone();
    next.source = source.to_string();
    if let Some(old) = next.op_mut() {
        *old = op;
    }
    next
}

/// A loop that only reads shared state until something it reads lets it out.
fn waits(s: &Stmt) -> Option<&Vec<Stmt>> {
    let (StmtKind::Loop { body } | StmtKind::While { body, .. }) = &s.kind else { return None };
    let (mut loads, mut acts) = (false, false);
    walk(std::slice::from_ref(&statement(s.line, "", StmtKind::Block(body.clone()))), &mut |inner| match &inner.kind {
        StmtKind::Block(_) | StmtKind::If { .. } | StmtKind::Break | StmtKind::Continue => {}
        StmtKind::Let { rhs: Rhs::Expr(_), .. } => {}
        _ => match inner.op() {
            Some(Op::Load { .. }) => loads = true,
            _ => acts = true,
        },
    });
    (loads && !acts).then_some(body)
}

/// The locals set by a loop that only looks, or tries a compare-and-swap, until one works. What a
/// failed round reads is thrown away.
pub fn retries(s: &Stmt) -> Option<BTreeSet<String>> {
    let (StmtKind::Loop { body } | StmtKind::While { body, .. }) = &s.kind else { return None };
    let (mut tries, mut acts, mut leaves) = (false, false, matches!(s.kind, StmtKind::While { .. }));
    let mut sets = BTreeSet::new();
    walk(body, &mut |inner| {
        match &inner.kind {
            StmtKind::Break | StmtKind::Return => leaves = true,
            StmtKind::Block(_) | StmtKind::If { .. } | StmtKind::Match { .. } | StmtKind::While { .. } | StmtKind::Loop { .. } | StmtKind::Continue => {}
            StmtKind::Let { rhs: Rhs::Expr(_), aux: false, .. } => {}
            StmtKind::Rust(tokens) => sets.extend(tokens.first().filter(|t| t.is_ident()).map(|t| t.text.clone())),
            _ => match inner.op() {
                Some(Op::Load { .. } | Op::Cas { .. }) => tries = true,
                _ => acts = true,
            },
        }
        if let StmtKind::Let { name, .. } | StmtKind::Assign { name, .. } = &inner.kind {
            sets.insert(name.clone());
        }
    });
    (tries && leaves && !acts).then_some(sets)
}

/// The fields of a lock's value that a region reads, or one empty name for the whole value. What
/// it only writes is left out.
pub fn looked_at(guard: &str, body: &[Stmt]) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    walk(body, &mut |s| {
        for tokens in s.tokens().into_iter().filter(|_| !matches!(s.kind, StmtKind::Aux(_))) {
            for (i, _) in tokens.iter().enumerate().filter(|(_, t)| t.is(guard)) {
                let next = |k: usize| tokens.get(i + k);
                let field = next(1).is_some_and(|t| t.is(".")) && next(2).is_some_and(Token::is_ident) && next(3).is_none_or(|t| !t.is("("));
                let after = if field { 3 } else { 1 };
                let starts = i == 0 || i == 1 && tokens[0].is("*");
                let set = |t: &Token| matches!(t.text.as_str(), "=" | "+=" | "-=" | "|=" | "&=" | "^=");
                let end = if next(after).is_some_and(|t| t.is("[")) { crate::rename::group_end(tokens, i + after) } else { i + after };
                if !(starts && tokens.get(end).is_some_and(set)) {
                    found.insert(if field { tokens[i + 2].text.clone() } else { String::new() });
                }
            }
        }
    });
    if found.contains("") { BTreeSet::from([String::new()]) } else { found }
}

/// What a pattern matches, for the name of a break: the last part of its path.
fn case_name(pattern: &[Token]) -> String {
    let path = pattern.iter().take_while(|t| t.is_ident() || t.is("::")).filter(|t| t.is_ident()).last();
    if matches!(pattern, [any] if any.is("_")) {
        return "rest".to_string();
    }
    path.or(pattern.first()).map_or(String::new(), |t| t.text.clone())
}

/// Whether a region does anything with the lock's value but replace the whole of it.
fn reads(guard: &str, body: &[Stmt]) -> bool {
    let mut any = false;
    walk(body, &mut |s| {
        for tokens in s.tokens().into_iter().filter(|_| !matches!(s.kind, StmtKind::Aux(_))) {
            let replaced = matches!(&tokens[..], [star, g, set, ..] if star.is("*") && g.is(guard) && set.is("="));
            any |= tokens.iter().skip(if replaced { 3 } else { 0 }).any(|t| t.is(guard));
        }
    });
    any
}

/// The tokens with one part of the decision changed, for each part there is: a comparison moved by
/// one or turned around, or an `&&` or `||` that becomes the other. Each has its kind.
fn decided_otherwise(tokens: &[Token]) -> Vec<(&'static str, Tokens, String)> {
    let mut all = Vec::new();
    if tokens.iter().any(|t| t.is("let") || t.is("=>") || t.is("||") && tokens[0].is("||")) || !closures(tokens).is_empty() {
        return all;
    }
    for (i, t) in tokens.iter().enumerate() {
        if i == 0 || tokens[i - 1].text.starts_with("__dg_choice") {
            continue;
        }
        if t.is("||") && matches!(tokens[i - 1].text.as_str(), "(" | "," | "=") {
            return Vec::new();
        }
        let (kind, to) = match t.text.as_str() {
            "<" if generic(tokens, i) => return Vec::new(),
            "<" => ("bound", "<="),
            ">" => ("bound", ">="),
            "<=" => ("bound", "<"),
            ">=" => ("bound", ">"),
            "==" => ("equal", "!="),
            "!=" => ("equal", "=="),
            "&&" => ("either", "||"),
            "||" => ("either", "&&"),
            _ => continue,
        };
        let mut moved = tokens.to_vec();
        moved[i].text = to.to_string();
        all.push((kind, moved, format!("`{}` becomes `{to}`", t.text)));
    }
    all
}

impl Cutter<'_> {
    fn new_break(&mut self, kind: &str, place: &str, line: u32, what: String) -> usize {
        let place: String = place.split('[').next().unwrap_or_default().chars().filter(|c| c.is_alphanumeric() || *c == '_').collect();
        let mut id = format!("break_{}_{kind}", self.proc);
        if !place.is_empty() {
            id = format!("{id}_{place}");
        }
        let seen = self.ids.entry(id.clone()).or_default();
        *seen += 1;
        if *seen > 1 {
            id = format!("{id}_{seen}");
        }
        self.breaks.push(Break { id, line, what });
        self.breaks.len()
    }

    /// A number for the type. The breaks of a process share one local of each type, since only one
    /// break is ever on, and every local makes each state larger.
    fn typed(&mut self, ty: &str) -> usize {
        self.types.iter().position(|t| t == ty).unwrap_or_else(|| {
            self.types.push(ty.to_string());
            self.types.len() - 1
        })
    }

    fn keep(&mut self, name: String, ty: String, line: u32) {
        if self.extra.iter().all(|h| h.name != name) {
            self.extra.push(Hoisted { name, ty, aux: false, line });
        }
    }

    fn local(&mut self, ty: String, line: u32) -> String {
        let name = format!("__danger_local_{}", self.typed(&ty));
        self.keep(name.clone(), ty, line);
        name
    }

    fn ask(number: usize, line: u32) -> Tokens {
        toks(&format!("{ASK}({number})"), line)
    }

    /// The value of a condition that names one of the file's variants, whose value this build fixes.
    fn fixed(&self, cond: &[Token]) -> Option<bool> {
        let on = |t: &Token| self.variants.contains(t.text.as_str()).then(|| self.on.contains(&t.text));
        match cond {
            [v] => on(v),
            [not, v] if not.is("!") => on(v).map(|b| !b),
            [v, and, ..] if and.is("&&") => on(v).filter(|b| !b),
            [v, or, ..] if or.is("||") => on(v).filter(|b| *b),
            [not, v, and, ..] if not.is("!") && and.is("&&") => on(v).map(|b| !b).filter(|b| !b),
            [not, v, or, ..] if not.is("!") && or.is("||") => on(v).map(|b| !b).filter(|b| *b),
            _ => None,
        }
    }

    fn block(&mut self, stmts: &[Stmt]) -> Vec<Stmt> {
        let mut cuts: Vec<Cut> = Vec::new();
        for (i, s) in stmts.iter().enumerate() {
            for (number, instead) in self.single(s) {
                cuts.push(Cut { first: i, last: i, number, instead });
            }
            self.moves(stmts, i, &mut cuts);
        }
        let mut out = Vec::new();
        for (i, s) in stmts.iter().enumerate() {
            let mut kept = self.inside(s);
            for cut in cuts.iter().rev().filter(|c| (c.first..=c.last).contains(&i)) {
                let then = if cut.first == i { cut.instead.clone() } else { Vec::new() };
                kept = statement(
                    s.line,
                    strip_origin(&s.source),
                    StmtKind::If { cond: Self::ask(cut.number, s.line), then, otherwise: Some(vec![kept]) },
                );
            }
            out.push(kept);
        }
        out
    }

    /// Two neighboring operations in the other order, and a store moved ahead of all the stores
    /// before it.
    fn moves(&mut self, stmts: &[Stmt], i: usize, cuts: &mut Vec<Cut>) {
        let place = |s: &Stmt| s.op().and_then(Op::place).cloned();
        let s = &stmts[i];
        let Some(here) = place(s) else { return };
        if machinery(s) || stmts.get(i + 1).is_some_and(machinery) {
            return;
        }
        if let Some((next, there)) = stmts.get(i + 1).and_then(|n| Some((n, place(n)?))) {
            if here.name != there.name && independent(s, next) {
                let what = format!("`{}` and `{}` change places", source_of(s), source_of(next));
                let number = self.new_break("reorder", &format!("{}_{}", here.name, there.name), s.line, what);
                cuts.push(Cut { first: i, last: i + 1, number, instead: vec![next.clone(), s.clone()] });
            }
        }
        if !matches!(s.op(), Some(Op::Store { .. })) {
            return;
        }
        let earlier = |j: &usize| {
            matches!(stmts[*j].op(), Some(Op::Store { .. })) && place(&stmts[*j]).is_some_and(|p| p.name != here.name)
        };
        let run = (0..i).rev().take_while(earlier).count();
        if run >= 2 {
            let what = format!("`{}` moves ahead of the {run} stores before it", source_of(s));
            let number = self.new_break("early", &here.name, s.line, what);
            let instead = std::iter::once(s).chain(&stmts[i - run..i]).cloned().collect();
            cuts.push(Cut { first: i - run, last: i, number, instead });
        }
    }

    /// The breaks of one statement: each one's number and what runs instead.
    fn single(&mut self, s: &Stmt) -> Vec<(usize, Vec<Stmt>)> {
        let mut cuts = Vec::new();
        if machinery(s) {
            return cuts;
        }
        let source = source_of(s);
        if let Some(op) = s.op() {
            let Some(place) = op.place().cloned() else { return cuts };
            if op.orderings().iter().any(|o| *o != Ordering::Relaxed) && !self.symbols.havoc.contains(&place.name) {
                let number = self.new_break("relaxed", &place.name, s.line, format!("`{source}` becomes `relaxed`"));
                self.orderings.push((number, site(&self.proc, s.line, op)));
            }
            let (line, name) = (s.line, shown(&place));
            let prim = self.symbols.atomics.get(&place.name).map(|(p, _)| p.clone()).unwrap_or_default();
            let load = |order: Ordering| Op::Load { place: place.clone(), order, scope: None, until: None };
            let halves = |cutter: &mut Self, result: Option<&str>, order: Ordering, value: &dyn Fn(&str) -> Tokens| {
                let (held, own) = match result {
                    Some(n) => (n.to_string(), false),
                    None => (cutter.local(prim.clone(), line), true),
                };
                let mut both = vec![
                    statement(line, &format!("load {name} (first half of `{source}`)"), StmtKind::Assign { name: held.clone(), op: load(order) }),
                    statement(
                        line,
                        &format!("store {name} (second half of `{source}`)"),
                        StmtKind::OpStmt(Op::Store { place: place.clone(), order, scope: None, value: value(&held) }),
                    ),
                ];
                if own {
                    both.push(rust(line, &format!("{held} = Default::default();")));
                }
                both
            };
            match op {
                Op::Fetch { order, kind, value, .. } => {
                    let sign = match kind {
                        FetchOp::Add => "+",
                        FetchOp::Sub => "-",
                        FetchOp::And => "&",
                        FetchOp::Or => "|",
                        FetchOp::Xor => "^",
                    };
                    let number = self.new_break("split", &place.name, line, format!("`{source}` becomes a load and a separate store"));
                    let text = render(value);
                    cuts.push((number, halves(self, bound(s), *order, &|held| toks(&format!("{held} {sign} ({text})"), line))));
                    let number = self.new_break("drop", &place.name, line, format!("`{source}` no longer writes"));
                    cuts.push((number, if bound(s).is_some() { vec![with_op(s, &format!("load {name}"), load(*order))] } else { Vec::new() }));
                }
                Op::Swap { order, value, .. } => {
                    let number = self.new_break("split", &place.name, line, format!("`{source}` becomes a load and a separate store"));
                    cuts.push((number, halves(self, bound(s), *order, &|_| value.clone())));
                    let number = self.new_break("drop", &place.name, line, format!("`{source}` no longer writes"));
                    cuts.push((number, if bound(s).is_some() { vec![with_op(s, &format!("load {name}"), load(*order))] } else { Vec::new() }));
                }
                Op::Store { .. } => {
                    let number = self.new_break("drop", &place.name, line, format!("`{source}` is missing"));
                    cuts.push((number, Vec::new()));
                }
                Op::Load { order, until: Some(_), .. } => {
                    let number = self.new_break("nowait", &place.name, line, format!("`{source}` no longer waits"));
                    cuts.push((number, vec![with_op(s, &format!("load {name}"), load(*order))]));
                }
                Op::Cas { success, failure, old, new, .. } => {
                    let (old, new) = (render(old), new.clone());
                    let answer = |text: String| bound(s).map(|r| rust(line, &format!("{r} = {text};"))).into_iter();
                    let number = self.new_break("split", &place.name, line, format!("`{source}` checks and writes in two steps"));
                    let held = self.local(prim.clone(), line);
                    let store = statement(
                        line,
                        &format!("store {name} (second half of `{source}`)"),
                        StmtKind::OpStmt(Op::Store { place: place.clone(), order: *success, scope: None, value: new.clone() }),
                    );
                    let first = statement(line, &format!("load {name} (first half of `{source}`)"), StmtKind::Assign { name: held.clone(), op: load(*failure) });
                    let then = std::iter::once(store).chain(answer(format!("Ok({old})"))).collect();
                    let otherwise = Some(answer(format!("Err({held})")).collect());
                    let decide = statement(line, "", StmtKind::If { cond: toks(&format!("{held} == ({old})"), line), then, otherwise });
                    cuts.push((number, vec![first, decide, rust(line, &format!("{held} = Default::default();"))]));

                    let number = self.new_break("unchecked", &place.name, line, format!("`{source}` writes without comparing"));
                    let write = StmtKind::OpStmt(Op::Store { place: place.clone(), order: *success, scope: None, value: new });
                    let write = statement(line, &format!("store {name} (without comparing)"), write);
                    cuts.push((number, std::iter::once(write).chain(answer(format!("Ok({old})"))).collect()));
                }
                Op::Load { .. } | Op::Fence { .. } | Op::Choose(_) => {}
            }
            return cuts;
        }
        match &s.kind {
            StmtKind::Lock { guard, lock, index, until, body } => {
                let again = |mark: &str, number: usize| {
                    let mut marked = toks(&format!("{mark} {number}"), s.line);
                    marked.extend(until.iter().flatten().cloned());
                    let kind = StmtKind::Lock { guard: guard.clone(), lock: lock.clone(), index: index.clone(), until: Some(marked), body: body.clone() };
                    vec![statement(s.line, &format!("{source} (without the lock)"), kind)]
                };
                let inside = body.iter().any(Stmt::contains_interleaving_point);
                let torn = |cutter: &mut Self| {
                    let ty = cutter.symbols.mutexes[lock].0.clone();
                    let one = cutter.typed(&ty);
                    for part in ["copy", "before"] {
                        cutter.keep(format!("__danger_{part}_{one}"), ty.clone(), s.line);
                    }
                    again(TORN, one)
                };
                let number = self.new_break("unlocked", lock, s.line, format!("the region of `{source}` runs without the lock"));
                let without = if inside { again(UNLOCKED, number) } else { torn(self) };
                cuts.push((number, without));
                if inside && reads(guard, body) {
                    let number = self.new_break("stale", lock, s.line, format!("the region of `{source}` runs without the lock, on what it read at its start"));
                    let without = torn(self);
                    cuts.push((number, without));
                }
                let number = self.new_break("held", lock, s.line, format!("`{source}` never unlocks"));
                cuts.push((number, again(HELD, number)));
                if until.is_some() {
                    let number = self.new_break("nowait", lock, s.line, format!("`{source}` no longer waits for its condition"));
                    let kind = StmtKind::Lock { guard: guard.clone(), lock: lock.clone(), index: index.clone(), until: None, body: body.clone() };
                    cuts.push((number, vec![statement(s.line, &source, kind)]));
                }
            }
            StmtKind::Send { target, .. } => {
                let to = target.first().map(|t| t.text.clone()).unwrap_or_default();
                let number = self.new_break("unsent", &to, s.line, format!("`{source}` is missing"));
                cuts.push((number, Vec::new()));
            }
            StmtKind::Start { proc, .. } => {
                let number = self.new_break("unstarted", proc, s.line, format!("`{source}` is missing"));
                cuts.push((number, Vec::new()));
            }
            _ => {
                if let Some(body) = waits(s) {
                    let place = std::cell::RefCell::new(String::new());
                    walk(body, &mut |inner| {
                        if let Some(p) = inner.op().and_then(Op::place) {
                            place.borrow_mut().clone_from(&p.name);
                        }
                    });
                    let number = self.new_break("nowait", &place.into_inner(), s.line, "the loop looks once and goes on".to_string());
                    let mut once = s.clone();
                    if let StmtKind::Loop { body } | StmtKind::While { body, .. } = &mut once.kind {
                        body.push(statement(s.line, "", StmtKind::Break));
                    }
                    cuts.push((number, vec![once]));
                }
            }
        }
        cuts
    }

    /// The statement itself, with the breaks of its conditions and of the blocks in it.
    fn inside(&mut self, s: &Stmt) -> Stmt {
        let mut next = s.clone();
        let line = s.line;
        if let Some(Op::Load { place, until: Some((name, cond)), .. }) = next.op_mut() {
            let place = place.name.clone();
            let added = self.locals.insert(name.clone());
            self.bounds_at(cond, line, &place);
            if added {
                self.locals.remove(name);
            }
            return next;
        }
        match &mut next.kind {
            StmtKind::If { cond, then, otherwise } => {
                let fixed = self.fixed(cond);
                if fixed != Some(false) {
                    *then = self.block(then);
                }
                if let (Some(otherwise), true) = (otherwise, fixed != Some(true)) {
                    *otherwise = self.block(otherwise);
                }
                if fixed.is_none() && !machinery(s) {
                    let checks = free_identifiers(cond).iter().any(|t| self.set_by.contains_key(&t.text) || self.lock_of(&t.text).is_some());
                    let leaves = matches!(&then[..], [only] if matches!(only.kind, StmtKind::Break));
                    let shown = self.shown(cond);
                    let place = self.place_of(cond);
                    self.bounds(cond, line);
                    if checks && !leaves && !cond.iter().any(|t| t.is("let")) {
                        let number = self.new_break("unguarded", &place, line, format!("`if {shown}` no longer checks"));
                        *cond = toks(&format!("({ASK}({number}) || {})", render(cond)), line);
                    }
                }
            }
            StmtKind::While { cond, body } => {
                *body = self.block(body);
                self.bounds(cond, line);
            }
            StmtKind::For { iter, body, .. } => {
                *body = self.block(body);
                let ends = crate::sugar::split_top(iter, "..");
                if let [low, high] = &ends[..] {
                    if !low.is_empty() && !high.is_empty() {
                        let (low, high) = (render(low), render(high));
                        let number = self.new_break("short", "loop", line, format!("the loop over `{}` ends one early", self.shown(iter)));
                        *iter = toks(&format!("{low} .. (if {ASK}({number}) && ({high}) > ({low}) {{ ({high}) - 1 }} else {{ {high} }})"), line);
                    }
                }
            }
            StmtKind::Let { rhs: Rhs::Expr(e), aux: false, .. } => self.bounds(e, line),
            StmtKind::Rust(tokens) => {
                if let Some(at) = tokens.iter().position(|t| t.is("=")).filter(|at| !tokens[..*at].iter().any(|t| t.is("{") || t.is("("))) {
                    let mut value = tokens.split_off(at + 1);
                    let end = value.pop_if(|t| t.is(";"));
                    self.bounds(&mut value, line);
                    tokens.extend(value.into_iter().chain(end));
                }
            }
            StmtKind::Lock { guard, lock, until, body, .. } => {
                self.guards.push((guard.clone(), lock.clone()));
                if let Some(until) = until {
                    self.bounds(until, line);
                }
                *body = self.block(body);
                self.guards.pop();
            }
            StmtKind::Match { arms, .. } => {
                let rest = arms.iter().position(|(head, _)| matches!(&head[..], [any] if any.is("_")));
                for (k, (head, body)) in arms.iter_mut().enumerate() {
                    *body = self.block(body);
                    let (pattern, mut guard) = crate::rename::arm_parts(head);
                    let shown = self.shown(&pattern);
                    if let Some(guard) = &mut guard {
                        self.bounds(guard, line);
                    }
                    let falls = rest.is_some_and(|rest| k < rest);
                    let mut asked = None;
                    if falls || !body.is_empty() {
                        let what = if falls { "is taken for `_`" } else { "does nothing" };
                        let number = self.new_break("arm", &case_name(&pattern), line, format!("the case `{shown}` {what}"));
                        if falls { asked = Some(number) } else { *body = Self::nothing(number, line, std::mem::take(body)) }
                    }
                    let guards: Vec<String> = asked.map(|n| format!("!{ASK}({n})")).into_iter().chain(guard.map(|g| format!("({})", render(&g)))).collect();
                    if !guards.is_empty() {
                        *head = pattern;
                        head.extend(toks(&format!("if {}", guards.join(" && ")), line));
                    }
                }
            }
            StmtKind::Receive { arms, timeout, .. } => {
                for arm in arms.iter_mut() {
                    arm.body = self.block(&arm.body);
                    if let Some(guard) = &mut arm.guard {
                        self.bounds(guard, arm.line);
                    }
                    if !arm.body.is_empty() {
                        let shown = self.shown(&arm.pattern);
                        let number = self.new_break("arm", &case_name(&arm.pattern), arm.line, format!("the message `{shown}` is received and does nothing"));
                        arm.body = Self::nothing(number, arm.line, std::mem::take(&mut arm.body));
                    }
                }
                if let Some(timeout) = timeout {
                    timeout.body = self.block(&timeout.body);
                }
            }
            _ => {
                for child in next.children_mut() {
                    *child = self.block(child);
                }
            }
        }
        next
    }

    /// An expression as the source writes it, with each operation in it back in its place.
    fn shown(&self, tokens: &[Token]) -> String {
        let text: Vec<&str> = tokens
            .iter()
            .map(|t| self.set_by.get(&t.text).filter(|_| t.text.starts_with("__")).map_or(t.text.as_str(), String::as_str))
            .collect();
        let reads = |i: usize| tokens[i].is("*") && i.checked_sub(1).is_none_or(|j| !tokens[j].is_ident() && !tokens[j].is(")") && !tokens[j].is("]") && !tokens[j].text.starts_with(|c: char| c.is_ascii_digit()));
        let mut text = text.iter().enumerate().map(|(i, t)| if reads(i) || i + 1 == text.len() { (*t).to_string() } else { format!("{t} ") }).collect::<String>();
        for (loose, tight) in [(" . ", "."), (" ( ", "("), (" )", ")"), ("! ", "!"), (" [ ", "["), (" ]", "]"), (" :: ", "::")] {
            text = text.replace(loose, tight);
        }
        text
    }

    fn lock_of(&self, name: &str) -> Option<&str> {
        self.guards.iter().rev().find(|(guard, _)| guard == name).map(|(_, lock)| lock.as_str())
    }

    /// The first local, lock or shared name an expression reads.
    fn place_of(&self, tokens: &[Token]) -> String {
        if let Some(lock) = free_identifiers(tokens).iter().find_map(|t| self.lock_of(&t.text)) {
            return lock.to_string();
        }
        let name = free_identifiers(tokens).into_iter().map(|t| t.text.clone()).find(|n| self.locals.contains(n)).unwrap_or_default();
        match self.set_by.get(&name) {
            Some(op) if name.starts_with("__") => op.split_whitespace().nth(1).unwrap_or_default().to_string(),
            _ if name.starts_with("__") => String::new(),
            _ => name,
        }
    }

    /// The body, or nothing at all with the break on.
    fn nothing(number: usize, line: u32, body: Vec<Stmt>) -> Vec<Stmt> {
        vec![statement(line, "", StmtKind::If { cond: Self::ask(number, line), then: Vec::new(), otherwise: Some(body) })]
    }

    fn bounds(&mut self, tokens: &mut Tokens, line: u32) {
        let place = self.place_of(tokens);
        self.bounds_at(tokens, line, &place);
    }

    fn bounds_at(&mut self, tokens: &mut Tokens, line: u32, place: &str) {
        if tokens.iter().any(|t| t.is_ident() && t.text.starts_with("__") && !t.text.starts_with("__dg")) {
            return;
        }
        if !free_identifiers(tokens).iter().any(|t| self.locals.contains(&t.text) || self.lock_of(&t.text).is_some()) {
            return;
        }
        let original = render(tokens);
        let shown = self.shown(tokens);
        let mut text = original.clone();
        for (kind, moved, how) in decided_otherwise(tokens) {
            let number = self.new_break(kind, place, line, format!("{how} in `{shown}`"));
            text = format!("if {ASK}({number}) {{ {} }} else {{ {text} }}", render(&moved));
        }
        if text != original {
            *tokens = toks(&format!("({text})"), line);
        }
    }
}
