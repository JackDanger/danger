//! Writes a broken program out as a `.dg` file with one break on, for a checker that reads files.
//!
//! A process with the break is written from its syntax tree and everything else as the file has it.

use std::fmt::Write;

use super::breaks::{self, Broken};
use crate::ast::*;
use crate::lexer::{lex, render, Token};
use crate::sema::Symbols;
use crate::sugar::{matching_close, toks};

/// The copy of a lock's value that a region without its lock works on.
const COPY: &str = "danger_copy";

/// Stands for the result of a `catch_unwind` whose body is the block before it.
const CAUGHT: &str = "__danger_caught";

/// The statements with the body of each `catch_unwind` as a block, so that it is analyzed and broken as
/// other code is.
pub fn opened(stmts: Vec<Stmt>) -> Vec<Stmt> {
    let mut out = Vec::new();
    for mut s in stmts {
        s.children_mut().into_iter().for_each(|body| *body = opened(std::mem::take(body)));
        if let StmtKind::Let { ty, aux: false, rhs: Rhs::Expr(value), .. } = &mut s.kind {
            if let Some(body) = crate::covered::caught(value) {
                out.push(Stmt { line: s.line, source: String::new(), kind: StmtKind::Block(opened(body)) });
                *ty = Some(toks("Result<(), String>", s.line));
                *value = toks(&format!("{CAUGHT}()"), s.line);
            }
        }
        out.push(s);
    }
    out
}

/// The name that a statement gives to the result of the block before it.
fn closing(s: &Stmt) -> Option<&String> {
    match &s.kind {
        StmtKind::Let { name, rhs: Rhs::Expr(value), .. } if value.first().is_some_and(|t| t.is(CAUGHT)) => Some(name),
        _ => None,
    }
}

/// What it takes to write one of the broken programs out.
pub struct Writer<'a> {
    pub text: &'a str,
    pub broken: &'a Broken,
    pub symbols: &'a Symbols,
}

impl Writer<'_> {
    /// The file with this break on, or with none for zero. `None` if the break is in something that
    /// cannot be written out.
    pub fn file(&self, number: usize) -> Option<String> {
        let tokens = lex(self.text).ok()?;
        let places = places(self.text, &tokens)?;
        let one = |proc| One { number, writer: self, proc };
        let original = |proc| One { number: 0, writer: self, proc };
        let mut changed: Vec<(std::ops::Range<usize>, String)> = Vec::new();
        for proc in &self.broken.program.procs {
            let body = one(&proc.name).block(&proc.body);
            if number > 0 && body == original(&proc.name).block(&proc.body) {
                continue;
            }
            let start = (0..tokens.len())
                .find(|&i| (tokens[i].is("proc") || tokens[i].is("machine")) && tokens.get(i + 1).is_some_and(|t| t.is(&proc.name)))?;
            let open = start + opening(&tokens[start..])?;
            let close = matching_close(&tokens, open)?;
            if tokens[start].is("machine") {
                changed.push((places[start]..places[start] + "machine".len(), "proc".into()));
                let hot = if proc.hot_states.is_empty() {
                    String::new()
                } else {
                    let states: Vec<String> = proc.hot_states.iter().map(|k| format!("__m.dg_state == {k}")).collect();
                    format!(
                        "\nproperty {}_leaves_hot_states: always eventually !{}.iter().any(|__m| {});",
                        proc.name,
                        proc.name,
                        states.join(" || ")
                    )
                };
                changed.push((places[open]..places[close] + 1, format!("{{ {body}}}{hot}")));
            } else {
                changed.push((places[open]..places[close], format!("{{ {body}")));
            }
        }
        let program = &self.broken.program;
        let rules = program.invariants.iter().map(|i| ("invariant", &i.name, &i.expr)).chain(program.transitions.iter().map(|t| ("transition", &t.name, &t.expr)));
        for (word, name, expr) in rules {
            let turned = one("").code(expr);
            if turned == original("").code(expr) {
                continue;
            }
            let start = (0..tokens.len()).find(|&i| tokens[i].is(word) && tokens[i..].iter().take_while(|t| !t.is(":")).any(|t| t.is(name)))?;
            let first = start + tokens[start..].iter().position(|t| t.is(":"))? + 1;
            let mut depth = 0i32;
            let length = tokens[first..].iter().position(|t| {
                depth += i32::from(t.is("{") || t.is("(") || t.is("[")) - i32::from(t.is("}") || t.is(")") || t.is("]"));
                depth == 0 && t.is(";")
            })?;
            changed.push((places[first]..places[first + length], turned));
        }
        if number > 0 && changed.is_empty() {
            return None;
        }
        let mut text = self.text.to_owned();
        changed.sort_by_key(|(span, _)| std::cmp::Reverse(span.start));
        changed.into_iter().for_each(|(span, new)| text.replace_range(span, &new));
        Some(text)
    }
}

/// The brace that opens a process's body, which stands behind its members and its mailbox.
fn opening(tokens: &[Token]) -> Option<usize> {
    let mut depth = 0i32;
    tokens.iter().position(|t| {
        depth += i32::from(t.is("(") || t.is("[")) - i32::from(t.is(")") || t.is("]"));
        depth == 0 && t.is("{")
    })
}

/// Where each token of the text starts.
fn places(text: &str, tokens: &[Token]) -> Option<Vec<usize>> {
    let mut at = 0;
    let mut places = Vec::new();
    for token in tokens {
        loop {
            let rest = &text[at..];
            let blank = rest.len() - rest.trim_start().len();
            at += if blank > 0 {
                blank
            } else if rest.starts_with("//") {
                rest.find('\n').unwrap_or(rest.len())
            } else if rest.starts_with("/*") {
                rest.find("*/")? + 2
            } else {
                break;
            };
        }
        if !text[at..].starts_with(&token.text) {
            return None;
        }
        places.push(at);
        at += token.text.len();
    }
    Some(places)
}

/// A name that a program may give, for one that only the compiler does.
fn plain(name: &str) -> &str {
    if name.starts_with("__d") { &name[2..] } else { name }
}

/// A program with one break on.
struct One<'a> {
    number: usize,
    writer: &'a Writer<'a>,
    /// The process that is written.
    proc: &'a str,
}

/// The tokens with each `if` that starts with `true {`, `false {` or `false &&` replaced by what it gives.
fn folded(tokens: &[Token]) -> Tokens {
    let mut out = Tokens::new();
    let mut at = 0;
    while let Some(token) = tokens.get(at) {
        if let Some((branch, end)) = settled_if(tokens, at) {
            out.extend(folded(branch));
            at = end;
        } else {
            out.push(token.clone());
            at += 1;
        }
    }
    out
}

/// What the `if` at this place gives, and where it ends, if its first word settles it.
fn settled_if(tokens: &[Token], at: usize) -> Option<(&[Token], usize)> {
    let is = |k: usize, text: &str| tokens.get(k).is_some_and(|t| t.is(text));
    let holds = is(at + 1, "true") && is(at + 2, "{");
    if !is(at, "if") || !holds && !(is(at + 1, "false") && (is(at + 2, "{") || is(at + 2, "&&"))) {
        return None;
    }
    let mut open = at + 2;
    while !is(open, "{") {
        open = if is(open, "(") || is(open, "[") { matching_close(tokens, open)? + 1 } else { open + 1 };
        tokens.get(open)?;
    }
    let close = matching_close(tokens, open)?;
    let other = matching_close(tokens, close + 2).filter(|_| is(close + 1, "else") && is(close + 2, "{"))?;
    Some((if holds { &tokens[open + 1..close] } else { &tokens[close + 3..other] }, other + 1))
}

/// The operation with every ordering `relaxed`.
fn weakened(op: &Op) -> Op {
    let mut op = op.clone();
    match &mut op {
        Op::Load { order, .. } | Op::Store { order, .. } | Op::Swap { order, .. } | Op::Fetch { order, .. } => *order = Ordering::Relaxed,
        Op::Cas { success, failure, .. } => (*success, *failure) = (Ordering::Relaxed, Ordering::Relaxed),
        Op::Fence { .. } | Op::Choose(_) => {}
    }
    op
}

impl One<'_> {
    fn is_on(&self, tokens: &[Token]) -> Option<bool> {
        let [ask, open, number, close, ..] = tokens else { return None };
        if !(ask.is(breaks::ASK) || ask.is(breaks::TURNED)) || !open.is("(") || !close.is(")") {
            return None;
        }
        let number = number.text.parse().ok().or_else(|| breaks::assertion(&self.writer.broken.claims, &number.text))?;
        Some(number == self.number)
    }

    /// The tokens with the answer in place of each question whether a break is on.
    fn settled(&self, tokens: &[Token]) -> Tokens {
        let mut out = Tokens::new();
        let mut at = 0;
        while let Some(token) = tokens.get(at) {
            let mut token = token.clone();
            match self.is_on(&tokens[at..]) {
                Some(on) => {
                    token.text = on.to_string();
                    at += 4;
                }
                None => at += 1,
            }
            if token.is("__dg_choose") {
                token.text = "choose".into();
            } else if token.is_ident() {
                token.text = plain(&token.text).to_owned();
            }
            out.push(token);
        }
        out
    }

    fn code(&self, tokens: &[Token]) -> String {
        render(&folded(&self.settled(tokens)))
    }

    fn block(&self, stmts: &[Stmt]) -> String {
        let mut out = String::new();
        let mut rest = stmts.iter();
        while let Some(s) = rest.next() {
            match (&s.kind, rest.as_slice().first().and_then(closing)) {
                (StmtKind::Block(body), Some(name)) => {
                    rest.next();
                    write!(out, "let {name} = std::panic::catch_unwind(|| {{ {} }}); ", self.block(body))
                }
                _ => self.stmt(s, &mut out),
            }
            .expect("writing to a string cannot fail");
        }
        out
    }

    fn place(&self, place: &Place) -> String {
        place.index.as_ref().map_or_else(|| place.name.clone(), |index| format!("{}[{}]", place.name, self.code(index)))
    }

    fn op(&self, line: u32, op: &Op) -> String {
        let is_weakened = self.writer.broken.orderings.contains(&(self.number, breaks::site(self.proc, line, op)));
        let op = &if is_weakened { weakened(op) } else { op.clone() };
        let order = |order: &Ordering| if *order == Ordering::SeqCst { String::new() } else { format!("@{}", order.word()) };
        match op {
            Op::Load { place, order: how, until, .. } => {
                let until = until.as_ref().map_or(String::new(), |(name, cond)| format!(" until |{}| {}", plain(name), self.code(cond)));
                format!("load{} {}{until}", order(how), self.place(place))
            }
            Op::Store { place, order: how, value, .. } => format!("store{} {} = {}", order(how), self.place(place), self.code(value)),
            Op::Swap { place, order: how, value, .. } => format!("swap{} {} = {}", order(how), self.place(place), self.code(value)),
            Op::Fetch { place, order: how, kind, value, .. } => {
                let sign = match kind {
                    FetchOp::Add => "+=",
                    FetchOp::Sub => "-=",
                    FetchOp::And => "&=",
                    FetchOp::Or => "|=",
                    FetchOp::Xor => "^=",
                };
                format!("fetch{} {} {sign} {}", order(how), self.place(place), self.code(value))
            }
            Op::Cas { place, success, failure, weak, old, new, .. } => {
                let word = if *weak { "cas_weak" } else { "cas" };
                format!("{word}@{}/{} {}: {} => {}", success.word(), failure.word(), self.place(place), self.code(old), self.code(new))
            }
            Op::Fence { order, scope } => {
                let mut out = if *order == Ordering::SeqCst && scope.is_none() {
                    "fence".to_owned()
                } else {
                    format!("fence@{}", order.word())
                };
                if let Some(sc) = scope {
                    out.push('.');
                    out.push_str(sc.word());
                }
                out
            }
            Op::Choose(range) => format!("choose({})", self.code(range)),
        }
    }

    /// Declares what `then` sets and `instead` bound: the results of operations that it splits, and the
    /// locals that breaks have of their own.
    fn declared(&self, then: &[Stmt], instead: &[Stmt], out: &mut String) -> std::fmt::Result {
        let prim = |place: &Place| self.writer.symbols.atomics.get(&place.name).map(|(prim, _)| prim.clone());
        let mut names = std::collections::BTreeMap::new();
        walk(instead, &mut |s| {
            if let StmtKind::Let { name, rhs: Rhs::Op(op), .. } = &s.kind {
                if let Some(prim) = op.place().and_then(prim) {
                    let one = if matches!(op, Op::Cas { .. }) { (format!("Result<{prim}, {prim}>"), "Err(Default::default())") } else { (prim, "Default::default()") };
                    names.insert(name.clone(), one);
                }
            }
        });
        walk(then, &mut |s| {
            if let StmtKind::Assign { name, op } = &s.kind {
                if let Some(prim) = op.place().and_then(prim).filter(|_| name.starts_with("__danger_local_")) {
                    names.insert(name.clone(), (prim, "Default::default()"));
                }
            }
        });
        for s in then {
            if let StmtKind::Let { name, .. } = &s.kind {
                names.remove(name);
            }
        }
        for (name, (ty, start)) in names {
            write!(out, "let mut {}: {ty} = {start}; ", plain(&name))?;
        }
        Ok(())
    }

    /// Keeps the process where it is, with the lock. A checker refuses to run a second `lock` in the
    /// region of the first, but does not look for one in a closure.
    fn stays(lock: &str, at: &str) -> String {
        format!("let _again = std::panic::catch_unwind(|| {{ lock again = {lock}{at} {{ }} }});")
    }

    /// A region that no longer has its lock: it works on what it read at its start, and writes that
    /// back at its end.
    fn unlocked(&self, guard: &str, lock: &str, at: &str, until: &str, body: &[Stmt], out: &mut String) -> std::fmt::Result {
        let ty = self.writer.symbols.mutexes.get(lock).map(|(ty, _)| ty.clone()).unwrap_or_default();
        let shared = self.writer.broken.program.shared.iter().find(|s| s.name == lock);
        let start = shared.filter(|s| matches!(s.kind, SharedKind::Mutex { len: None, .. })).map_or("Default::default()".into(), |s| render(&s.init));
        write!(out, "{{ let mut {COPY}: {ty} = {start}; lock {guard} = {lock}{at}{until} {{ {COPY} = (*{guard}).clone(); }} ")?;
        let tokens = lex(&self.block(body)).unwrap_or_default();
        let copied: Tokens = (0..tokens.len())
            .filter(|&i| !(tokens[i].is("*") && tokens.get(i + 1).is_some_and(|t| t.is(guard))))
            .map(|i| {
                let whole = i > 0 && tokens[i - 1].is("*") || tokens.get(i + 1).is_some_and(|t| t.is("."));
                match tokens[i].is(guard) {
                    true if whole => Token { text: COPY.into(), ..tokens[i].clone() },
                    true => Token { text: format!("(&mut {COPY})"), ..tokens[i].clone() },
                    false => tokens[i].clone(),
                }
            })
            .collect();
        write!(out, "{} lock {guard} = {lock}{at} {{ *{guard} = {COPY}.clone(); }} }} ", render(&copied))
    }

    fn stmt(&self, s: &Stmt, out: &mut String) -> std::fmt::Result {
        match &s.kind {
            StmtKind::If { cond, then, otherwise: Some(otherwise) } if breaks::asks(cond) && cond.len() == 4 => {
                if self.is_on(cond) == Some(true) {
                    self.declared(then, otherwise, out)?;
                    out.push_str(&self.block(then));
                } else {
                    out.push_str(&self.block(otherwise));
                }
                Ok(())
            }
            StmtKind::Let { name, ty, mutable, aux, rhs } => {
                let ty = ty.as_ref().map_or(String::new(), |ty| format!(": {}", render(ty)));
                let value = match rhs {
                    Rhs::Expr(value) => self.code(value),
                    Rhs::Op(op) => self.op(s.line, op),
                };
                write!(out, "{}let {}{}{ty} = {value}; ", if *aux { "aux " } else { "" }, if *mutable { "mut " } else { "" }, plain(name))
            }
            StmtKind::Assign { name, op } => write!(out, "{} = {}; ", plain(name), self.op(s.line, op)),
            StmtKind::OpStmt(op) => write!(out, "{}; ", self.op(s.line, op)),
            StmtKind::Lock { guard, lock, index, until, body } => {
                let at = index.as_ref().map_or(String::new(), |index| format!("[{}]", self.code(index)));
                let until = until.as_deref().unwrap_or_default();
                let marked = until.first().filter(|t| [breaks::UNLOCKED, breaks::TORN, breaks::HELD].iter().any(|mark| t.is(mark)));
                let rest = &until[if marked.is_some() { 2 } else { 0 }..];
                let until = if rest.is_empty() { String::new() } else { format!(" until {}", self.code(rest)) };
                match marked {
                    Some(mark) if mark.is(breaks::HELD) => write!(out, "lock {guard} = {lock}{at}{until} {{ {} {} }} ", self.block(body), Self::stays(lock, &at)),
                    Some(_) => self.unlocked(guard, lock, &at, &until, body, out),
                    None => write!(out, "lock {guard} = {lock}{at}{until} {{ {} }} ", self.block(body)),
                }
            }
            StmtKind::Send { target, message, when: _ } => write!(out, "send to {}: {}; ", self.code(target), self.code(message)),
            StmtKind::Receive { id: _, arms, defers, timeout } => {
                out.push_str("receive { ");
                for ReceiveArm { pattern, from, guard, body, total, line: _ } in arms {
                    let attr = if *total { "#[total] " } else { "" };
                    let from = from.as_ref().map_or(String::new(), |from| format!(" from {from}"));
                    let guard = guard.as_ref().map_or(String::new(), |guard| format!(" if {}", self.code(guard)));
                    write!(out, "{attr}{}{from}{guard} => {{ {} }} ", self.code(pattern), self.block(body))?;
                }
                for defer in defers {
                    write!(out, "defer {}; ", self.code(defer))?;
                }
                if let Some(Timeout { duration, body }) = timeout {
                    let after = duration.as_ref().map_or(String::new(), |d| format!(" after {}", self.code(d)));
                    write!(out, "else{after} => {{ {} }} ", self.block(body))?;
                }
                out.push_str("} ");
                Ok(())
            }
            StmtKind::Goto(state) => write!(out, "goto {state}; "),
            StmtKind::Aux(code) => write!(out, "aux {{ {} }} ", self.code(code)),
            StmtKind::Label(name) => write!(out, "label {name}; "),
            StmtKind::Pause => Ok(()),
            StmtKind::Start { proc, member } => write!(out, "start {proc}{}; ", member.as_ref().map_or(String::new(), |m| format!("[{}]", self.code(m)))),
            StmtKind::If { cond, then, otherwise } => {
                write!(out, "if {} {{ {} }} ", self.code(cond), self.block(then))?;
                otherwise.as_ref().map_or(Ok(()), |otherwise| write!(out, "else {{ {} }} ", self.block(otherwise)))
            }
            StmtKind::While { cond, body } => write!(out, "while {} {{ {} }} ", self.code(cond), self.block(body)),
            StmtKind::Loop { body } => write!(out, "loop {{ {} }} ", self.block(body)),
            StmtKind::For { var, iter, body } => write!(out, "for {var} in {} {{ {} }} ", self.code(iter), self.block(body)),
            StmtKind::Match { id: _, scrutinee, arms } => {
                write!(out, "match {} {{ ", self.code(scrutinee))?;
                for (head, body) in arms {
                    write!(out, "{} => {{ {} }} ", self.code(head), self.block(body))?;
                }
                out.push_str("} ");
                Ok(())
            }
            StmtKind::Block(body) => write!(out, "{{ {} }} ", self.block(body)),
            StmtKind::Break => write!(out, "break; "),
            StmtKind::Continue => write!(out, "continue; "),
            StmtKind::Return => write!(out, "return; "),
            StmtKind::Rust(code) => write!(out, "{} ", self.code(code)),
        }
    }
}
