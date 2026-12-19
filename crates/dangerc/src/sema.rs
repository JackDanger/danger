use std::collections::{BTreeMap, BTreeSet};

use crate::ast::*;
use crate::diag::{Error, Result};
use crate::lexer::{render, Token};

pub struct Symbols {
    /// Each process set, and whether it is indexed (`proc NAME[i in ..]`).
    pub procs: BTreeMap<String, bool>,
    pub atomics: BTreeMap<String, (String, bool)>,
    pub mutexes: BTreeMap<String, String>,
    pub ghosts: BTreeMap<String, String>,
    pub message_type_declared: bool,
}

pub struct Hoisted {
    pub name: String,
    pub ty: String,
    pub ghost: bool,
}

pub struct ProcInfo {
    pub hoisted: Vec<Hoisted>,
    pub ghost_locals: BTreeSet<String>,
    pub real_locals: BTreeSet<String>,
}

pub const RESERVED: &[&str] = &["me", "pc", "State", "Globals", "Status"];

pub fn analyze(program: &Program) -> Result<(Symbols, Vec<ProcInfo>)> {
    let mut symbols = Symbols {
        procs: program.procs.iter().map(|p| (p.name.clone(), p.index.is_some())).collect(),
        atomics: BTreeMap::new(),
        mutexes: BTreeMap::new(),
        ghosts: BTreeMap::new(),
        message_type_declared: program.rust_items.iter().any(|i| i.name.as_deref() == Some("Msg")),
    };
    let mut seen = BTreeSet::new();
    for s in &program.shared {
        if !seen.insert(s.name.clone()) {
            return Err(Error::at(s.line, format!("`{}` is declared twice", s.name)));
        }
        match &s.kind {
            SharedKind::Atomic { prim } => {
                symbols.atomics.insert(s.name.clone(), (prim.clone(), false));
            }
            SharedKind::AtomicArray { prim, .. } => {
                symbols.atomics.insert(s.name.clone(), (prim.clone(), true));
            }
            SharedKind::Mutex { inner } => {
                symbols.mutexes.insert(s.name.clone(), render(inner));
            }
        }
    }
    for g in &program.ghosts {
        if !seen.insert(g.name.clone()) {
            return Err(Error::at(g.line, format!("`{}` is declared twice", g.name)));
        }
        symbols.ghosts.insert(g.name.clone(), render(&g.ty));
    }
    let proc_names: BTreeSet<&str> = program.procs.iter().map(|p| p.name.as_str()).collect();
    for t in &program.transitions {
        if let Some(bad) = free_identifiers(&t.expr).into_iter().find(|i| proc_names.contains(i.text.as_str())) {
            return Err(Error::at(
                bad.line,
                format!(
                    "transition `{}` reads process `{}`: a transition may read only shared and ghost state, whose steps are the same in both atomicity modes",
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
    let mut infos = Vec::new();
    for proc in &program.procs {
        let mut info = ProcInfo { hoisted: Vec::new(), ghost_locals: BTreeSet::new(), real_locals: BTreeSet::new() };
        if let Some((var, _, _)) = &proc.index {
            info.hoisted.push(Hoisted { name: var.clone(), ty: "usize".into(), ghost: false });
            info.real_locals.insert(var.clone());
        }
        collect_hoisted(&proc.body, &mut info, &symbols, true)?;
        let mut checker = Checker { symbols: &symbols, info: &info, proc, locks: Vec::new(), loops: 0 };
        checker.stmts(&proc.body)?;
        infos.push(info);
    }
    Ok((symbols, infos))
}

fn collect_hoisted(stmts: &[Stmt], info: &mut ProcInfo, symbols: &Symbols, lowered_level: bool) -> Result<()> {
    for s in stmts {
        match &s.kind {
            StmtKind::Let { name, ty, ghost, .. } => {
                if RESERVED.contains(&name.as_str()) {
                    return Err(Error::at(s.line, format!("`{name}` is a reserved name")));
                }
                if symbols.atomics.contains_key(name) || symbols.mutexes.contains_key(name) || symbols.ghosts.contains_key(name)
                {
                    return Err(Error::at(s.line, format!("local `{name}` shadows a shared or ghost variable")));
                }
                if *ghost {
                    info.ghost_locals.insert(name.clone());
                } else {
                    info.real_locals.insert(name.clone());
                }
                if lowered_level || *ghost {
                    let Some(ty) = ty else {
                        return Err(Error::at(
                            s.line,
                            format!(
                                "`let {name}` needs a type: it may live across an interleaving point, so it becomes part of the model state"
                            ),
                        ));
                    };
                    hoist(info, name, render(ty), *ghost, s.line)?;
                }
            }
            StmtKind::For { var, ty, iter, .. } if lowered_level && s.needs_lowering() => {
                let Some(ty) = ty else {
                    return Err(Error::at(s.line, format!("`for {var}` contains an interleaving point, so it needs a type: `for {var}: T in lo..hi`")));
                };
                if !iter.iter().any(|t| t.is("..")) {
                    return Err(Error::at(s.line, "a `for` loop containing an interleaving point must range over `lo..hi`"));
                }
                info.real_locals.insert(var.clone());
                hoist(info, var, render(ty), false, s.line)?;
                hoist(info, &format!("__end_{var}"), render(ty), false, s.line)?;
            }
            _ => {}
        }
        let lower_children = lowered_level
            && if matches!(s.kind, StmtKind::Receive { .. }) { s.receive_needs_arm_lowering() } else { s.needs_lowering() };
        if let StmtKind::Receive { id, .. } = &s.kind {
            if lowered_level && s.receive_needs_arm_lowering() {
                hoist(info, &format!("__dg_received_{id}"), "Option<(usize, Msg)>".into(), false, s.line)?;
                hoist(info, &format!("__dg_arm_{id}"), "usize".into(), false, s.line)?;
            }
        }
        for child in s.children() {
            collect_hoisted(child, info, symbols, lower_children)?;
        }
    }
    Ok(())
}

fn hoist(info: &mut ProcInfo, name: &str, ty: String, ghost: bool, line: u32) -> Result<()> {
    if let Some(existing) = info.hoisted.iter().find(|h| h.name == name) {
        if existing.ty != ty || existing.ghost != ghost {
            return Err(Error::at(line, format!("`{name}` is declared again with a different type")));
        }
        return Ok(());
    }
    info.hoisted.push(Hoisted { name: name.to_string(), ty, ghost });
    Ok(())
}

struct Checker<'a> {
    symbols: &'a Symbols,
    info: &'a ProcInfo,
    proc: &'a Proc,
    locks: Vec<String>,
    loops: usize,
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

impl Checker<'_> {
    fn real(&self, tokens: &[Token]) -> Result<()> {
        for t in free_identifiers(tokens) {
            let name = t.text.as_str();
            if self.symbols.atomics.contains_key(name) {
                return Err(Error::at(
                    t.line,
                    format!("shared `{name}` is used outside an atomic operation: write `load {name}` (each access is an interleaving point)"),
                ));
            }
            if self.symbols.mutexes.contains_key(name) && !self.locks.iter().any(|l| l == name) {
                return Err(Error::at(t.line, format!("`{name}` is protected by its lock: use it inside `lock {name} {{ ... }}`")));
            }
            if self.symbols.ghosts.contains_key(name) || self.info.ghost_locals.contains(name) {
                return Err(Error::at(
                    t.line,
                    format!("ghost `{name}` is used by real code: ghost state may only flow into ghost code, or erasing it would change the program"),
                ));
            }
        }
        Ok(())
    }

    fn ghost(&self, tokens: &[Token]) -> Result<()> {
        for (i, t) in tokens.iter().enumerate() {
            let assigned = tokens.get(i + 1).is_some_and(|n| ASSIGNMENT_OPS.contains(&n.text.as_str()));
            let free = i == 0 || !matches!(tokens[i - 1].text.as_str(), "." | "::" | "let" | "mut");
            if assigned && free && t.is_ident() && self.info.real_locals.contains(&t.text) && !self.info.ghost_locals.contains(&t.text) {
                return Err(Error::at(t.line, format!("ghost code assigns real variable `{}`", t.text)));
            }
            if assigned && free && (self.symbols.atomics.contains_key(&t.text) || self.symbols.mutexes.contains_key(&t.text)) {
                return Err(Error::at(t.line, format!("ghost code assigns shared variable `{}`", t.text)));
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

    fn op(&self, op: &Op, line: u32) -> Result<()> {
        match op {
            Op::Load(p) => self.place(p, line),
            Op::LoadUntil(p, cond) => {
                self.place(p, line)?;
                self.real(cond)
            }
            Op::Cas(p, a, b) => {
                self.place(p, line)?;
                self.real(a)?;
                self.real(b)
            }
            Op::Rmw(_, p, v) => {
                self.place(p, line)?;
                self.real(v)
            }
            Op::Choose(range) => self.real(range),
        }
    }

    fn stmts(&mut self, stmts: &[Stmt]) -> Result<()> {
        for s in stmts {
            self.stmt(s)?;
        }
        Ok(())
    }

    fn stmt(&mut self, s: &Stmt) -> Result<()> {
        match &s.kind {
            StmtKind::Let { ghost: true, rhs: Rhs::Expr(e), .. } => self.ghost(e),
            StmtKind::Let { rhs: Rhs::Expr(e), .. } => self.real(e),
            StmtKind::Let { rhs: Rhs::Op(op), .. } | StmtKind::OpStmt(op) => self.op(op, s.line),
            StmtKind::Assign { name, op } => {
                if self.info.ghost_locals.contains(name) {
                    return Err(Error::at(s.line, format!("ghost `{name}` cannot receive a real atomic result")));
                }
                self.op(op, s.line)
            }
            StmtKind::Store { place, value } => {
                self.place(place, s.line)?;
                self.real(value)
            }
            StmtKind::Lock { name, until, body } => {
                if !self.symbols.mutexes.contains_key(name) {
                    return Err(Error::at(s.line, format!("`{name}` is not a shared Mutex")));
                }
                if self.locks.contains(name) {
                    return Err(Error::at(s.line, format!("`{name}` is already locked here: it would deadlock")));
                }
                if body.iter().any(|b| b.escapes(0)) {
                    return Err(Error::at(s.line, "`break`, `continue` and `return` may not leave a `lock` block"));
                }
                self.locks.push(name.clone());
                if let Some(cond) = until {
                    self.real(cond)?;
                }
                let saved_loops = std::mem::replace(&mut self.loops, 0);
                self.stmts(body)?;
                self.loops = saved_loops;
                self.locks.pop();
                Ok(())
            }
            StmtKind::Send { message, target } => {
                if !self.symbols.message_type_declared {
                    return Err(Error::at(s.line, "sending needs a message type: declare `enum Msg { ... }`"));
                }
                self.real(target)?;
                self.real(message)
            }
            StmtKind::Receive { arms, timeout, .. } => {
                if !self.symbols.message_type_declared {
                    return Err(Error::at(s.line, "receiving needs a message type: declare `enum Msg { ... }`"));
                }
                if !self.locks.is_empty() {
                    return Err(Error::at(s.line, "a `receive` inside a `lock` would hold the lock while it waits"));
                }
                for arm in arms {
                    if arm.from.is_some() && self.proc.mailbox.unordered {
                        return Err(Error::at(
                            s.line,
                            format!("`from` needs the sender, which `{}`'s unordered mailbox does not keep", self.proc.name),
                        ));
                    }
                    if let Some(guard) = &arm.guard {
                        self.real(guard)?;
                    }
                    self.stmts(&arm.body)?;
                }
                if let Some(timeout) = timeout {
                    if let Some(duration) = &timeout.duration {
                        self.real(duration)?;
                    }
                    self.stmts(&timeout.body)?;
                }
                Ok(())
            }
            StmtKind::Announce(_) | StmtKind::Goto(_) => unreachable!("the parser desugars announce and goto"),
            StmtKind::Ghost(tokens) => self.ghost(tokens),
            StmtKind::Assert(e) | StmtKind::Rust(e) => self.real(e),
            StmtKind::Label(_) => Ok(()),
            StmtKind::If { cond, then, otherwise } => {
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
            StmtKind::Match { scrutinee, arms } => {
                self.real(scrutinee)?;
                if s.needs_lowering() {
                    return Err(Error::at(
                        s.line,
                        "a `match` may not contain an interleaving point or leave its enclosing loop (prototype limit): \
                         compute a value in the match, then branch with `if`",
                    ));
                }
                for (_, body) in arms {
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
