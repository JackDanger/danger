//! `proc P dormant` and `start P` for the prover.
//!
//! A dormant process takes no step until some process runs `start P`. The usual use is a file of
//! several scenarios, whose `main` starts the processes of one of them, chosen by a param that each
//! `model` sets (docs/host.md, "Scenarios"). The prover follows no `start`, so this pass settles the
//! starts before it reads the program, when they are settled by the params alone:
//!
//! - every `start P` is a statement of a single process that is not dormant, under `if` conditions
//!   that read only params and literals, and in no loop, and one of them at most runs at the model's
//!   values: a second `start` of a process is a panic, which a proof without the starts would not see;
//! - a dormant process that some such `start` runs at the model's values becomes an ordinary one
//!   whose first step waits until its starter has run the `start` (`Program::gated`): the `start`
//!   stays as an empty block with the source `start NAME`, and the prover lets the process leave its
//!   first place only while the starter stands where a path from that block leads (src/formal/control/
//!   steps.rs, `gate`). So what the starter does before the `start` happens before the process's
//!   first step, as in the explorer, and a starter that stops before the `start` leaves it waiting;
//! - a dormant process that no `start` runs keeps its labels but never reaches them (`if false`), and
//!   is `unfair`, so no liveness claim may count on it, as none may in the explorer;
//! - the params that the conditions read are held at the model's values: the proof is for the
//!   scenario the model selects, and for every value of the other params.
//!
//! Anything else (a `start` in a loop, in a dormant process, under a condition on the state, of or by a
//! member of a set, or beside another one that runs) is refused.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Program, Stmt, StmtKind, Tokens};
use crate::diag::{Error, Result};
use crate::lexer::Token;

/// Rewrites the dormant processes of `program` as the module comment says. A program with none, or
/// with a `start` the params do not settle, is left as it is.
pub fn settle(program: &mut Program) -> Result<()> {
    // A start that this pass does not settle leaves the program as it is, for the prover to refuse.
    let mut copy = program.clone();
    match settled(&mut copy) {
        Ok(()) => {
            *program = copy;
            Ok(())
        }
        Err(_) => Ok(()),
    }
}

fn settled(program: &mut Program) -> Result<()> {
    let dormant: BTreeSet<String> = program.procs.iter().filter(|p| p.dormant).map(|p| p.name.clone()).collect();
    if dormant.is_empty() {
        return Ok(());
    }
    let mut params = BTreeMap::new();
    for p in &program.params {
        if let Some(v) = literal(&p.value) {
            params.insert(p.name.clone(), v);
        }
    }
    let mut started = BTreeSet::new();
    let mut read = BTreeSet::new();
    let mut gated = BTreeMap::new();
    for proc in &mut program.procs {
        let within_dormant = proc.dormant;
        let owner = proc.name.clone();
        let has_goto = has_goto(&proc.body);
        let mut walk = Walk { params: &params, started: &mut started, read: &mut read, dormant: &dormant, owner: &owner, within_dormant, has_goto, gated: &mut gated, indexed: proc.index.is_some() };
        walk.stmts(&mut proc.body, Some(true), false, false)?;
    }
    for proc in &mut program.procs {
        if !proc.dormant {
            continue;
        }
        if proc.index.is_some() {
            return Err(Error::at(proc.line, format!("the dormant process set `{}`: the prover follows a `start` of a single process only", proc.name)));
        }
        proc.dormant = false;
        if !started.contains(&proc.name) {
            proc.unfair = true;
            proc.daemon = false;
            let body = std::mem::take(&mut proc.body);
            let line = proc.line;
            proc.body = vec![Stmt { line, source: "if false".into(), kind: StmtKind::If { cond: vec![word("false", line)], then: body, otherwise: None } }];
        }
    }
    program.gated = gated;
    program.held.extend(read.iter().filter(|n| params.contains_key(*n)).cloned());
    Ok(())
}

/// The params that a proof of `program` holds at the model's values (`Program::held`, or what
/// [`settle`] would hold), with those values: an `if` that only they and literals decide has one branch
/// that runs, in the explorer as in the prover, and `p.after(LABEL)` follows only that one.
pub fn held_values(program: &Program) -> BTreeMap<String, i128> {
    let held = if program.held.is_empty() && program.procs.iter().any(|p| p.dormant) {
        let mut copy = program.clone();
        match settled(&mut copy) {
            Ok(()) => copy.held,
            Err(_) => Vec::new(),
        }
    } else {
        program.held.clone()
    };
    program.params.iter().filter(|p| held.contains(&p.name)).filter_map(|p| Some((p.name.clone(), literal(&p.value)?))).collect()
}

/// The value of `cond` if it reads only `values` and literals, and at least one of `values`.
pub fn decide(cond: &Tokens, values: &BTreeMap<String, i128>) -> Option<bool> {
    if values.is_empty() {
        return None;
    }
    let mut e = Eval { t: cond, at: 0, params: values, read: BTreeSet::new() };
    let v = e.or()?;
    (e.at == cond.len() && !e.read.is_empty()).then_some(v != 0)
}

/// The source of the empty block that keeps the place of `start PROC`.
pub fn site(proc: &str) -> String {
    format!("start {proc}")
}

/// Whether `s` is the empty block of that source, or holds it: an `if` that the params decide runs as
/// one step with what it holds.
pub fn runs(s: &Stmt, site: &str) -> bool {
    (s.source == site && matches!(&s.kind, StmtKind::Block(b) if b.is_empty())) || s.children().iter().any(|c| c.iter().any(|s| runs(s, site)))
}

fn word(text: &str, line: u32) -> Token {
    crate::sugar::toks(text, line).into_iter().next().expect("a word")
}

fn literal(tokens: &Tokens) -> Option<i128> {
    let [t] = tokens.as_slice() else { return None };
    let text: String = t.text.chars().filter(|c| *c != '_').collect();
    let end = text.find(|c: char| !c.is_ascii_digit()).unwrap_or(text.len());
    let (num, suffix) = text.split_at(end);
    let typed = matches!(suffix, "" | "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize");
    if num.is_empty() || !typed {
        return None;
    }
    num.parse().ok()
}

struct Walk<'w> {
    params: &'w BTreeMap<String, i128>,
    started: &'w mut BTreeSet<String>,
    read: &'w mut BTreeSet<String>,
    dormant: &'w BTreeSet<String>,
    owner: &'w str,
    within_dormant: bool,
    has_goto: bool,
    gated: &'w mut BTreeMap<String, String>,
    /// The owner is a set, each member of which runs the `start`.
    indexed: bool,
}

impl Walk<'_> {
    /// `reached` is whether the statements run at the params' values (`None`: it depends on the state).
    /// Returns whether control definitely falls through (`Some(true)`), never falls through (`Some(false)`),
    /// or may fall through depending on the state (`None`).
    fn stmts(&mut self, stmts: &mut Vec<Stmt>, reached: Option<bool>, looped: bool, has_later_start_outer: bool) -> Result<Option<bool>> {
        let mut cur = reached;
        for i in 0..stmts.len() {
            let later_start = has_later_start_outer || starts(&stmts[i + 1..]);
            cur = self.stmt(&mut stmts[i], cur, looped, later_start)?;
        }
        stmts.retain(|s| !matches!(s.kind, StmtKind::Block(ref b) if b.is_empty() && s.source == "start"));
        Ok(cur)
    }

    fn stmt(&mut self, s: &mut Stmt, reached: Option<bool>, looped: bool, later_start: bool) -> Result<Option<bool>> {
        let line = s.line;
        match &mut s.kind {
            StmtKind::Start { proc, member } => {
                let refuse = |why: &str| Err(Error::at(line, format!("`start {proc}` {why}: the prover follows a `start` only in a process that is not dormant, under `if`s on params, in no loop")));
                if member.is_some() {
                    return refuse("of a member of a set");
                }
                if !self.dormant.contains(proc.as_str()) {
                    return refuse("of a process that is not dormant");
                }
                if self.within_dormant {
                    return refuse(&format!("in the dormant process `{}`", self.owner));
                }
                if looped {
                    return refuse("in a loop");
                }
                if self.indexed && reached != Some(false) {
                    return refuse("by a member of a set");
                }
                match reached {
                    Some(true) => {
                        if !self.started.insert(proc.clone()) {
                            return refuse("a second time");
                        }
                        self.gated.insert(proc.clone(), self.owner.to_owned());
                    }
                    Some(false) => {}
                    None => return refuse("under a condition on the state"),
                }
                s.source = if reached == Some(true) { site(proc) } else { "start".into() };
                s.kind = StmtKind::Block(Vec::new());
                Ok(reached)
            }
            StmtKind::Return | StmtKind::Break | StmtKind::Continue | StmtKind::Goto(_) => Ok(Some(false)),
            StmtKind::Label(_) => {
                if reached == Some(false) && self.has_goto {
                    Ok(None)
                } else {
                    Ok(reached)
                }
            }
            StmtKind::Rust(toks) => {
                if reached == Some(true) && toks.iter().any(|t| matches!(t.text.as_str(), "return" | "break" | "continue")) {
                    Ok(None)
                } else {
                    Ok(reached)
                }
            }
            StmtKind::If { cond, then, otherwise } => {
                let needs_decide = starts(then)
                    || otherwise.as_ref().is_some_and(|o| starts(o))
                    || (later_start && (may_exit_early(then) || otherwise.as_ref().is_some_and(|o| may_exit_early(o))));
                let known = if needs_decide { self.decide(cond) } else { None };
                let (yes, no) = match (reached, known) {
                    (Some(false), _) => (Some(false), Some(false)),
                    (Some(true), Some(c)) => (Some(c), Some(!c)),
                    _ => (None, None),
                };
                let yes_out = self.stmts(then, yes, looped, later_start)?;
                let no_out = match otherwise {
                    Some(o) => self.stmts(o, no, looped, later_start)?,
                    None => no,
                };
                Ok(match (reached, known) {
                    (Some(false), _) => Some(false),
                    (Some(true), Some(true)) => yes_out,
                    (Some(true), Some(false)) => no_out,
                    _ if yes_out == Some(false) && no_out == Some(false) => Some(false),
                    (Some(true), None) if yes_out == Some(true) && no_out == Some(true) => Some(true),
                    _ => None,
                })
            }
            StmtKind::Block(body) | StmtKind::Lock { body, .. } => self.stmts(body, reached, looped, later_start),
            StmtKind::While { body, .. } | StmtKind::For { body, .. } => {
                let inner = if reached == Some(false) { Some(false) } else { None };
                self.stmts(body, inner, true, later_start)?;
                if reached == Some(true) && may_return_or_goto(body) {
                    Ok(None)
                } else {
                    Ok(reached)
                }
            }
            StmtKind::Loop { body } => {
                self.stmts(body, reached, true, later_start)?;
                Ok(if reached == Some(false) {
                    Some(false)
                } else if has_break_in_loop(body) {
                    None
                } else {
                    Some(false)
                })
            }
            StmtKind::Match { .. } | StmtKind::Receive { .. } => {
                let inner = if reached == Some(false) { Some(false) } else { None };
                let mut all_never = true;
                let mut any_exit = false;
                for child in s.children_mut() {
                    if may_exit_early(child) {
                        any_exit = true;
                    }
                    if self.stmts(child, inner, looped, later_start)? != Some(false) {
                        all_never = false;
                    }
                }
                Ok(if reached == Some(false) || all_never {
                    Some(false)
                } else if reached == Some(true) && any_exit {
                    None
                } else {
                    reached
                })
            }
            _ => {
                let inner = if reached == Some(false) { Some(false) } else { None };
                let mut any_exit = false;
                for child in s.children_mut() {
                    if may_exit_early(child) {
                        any_exit = true;
                    }
                    self.stmts(child, inner, looped, later_start)?;
                }
                Ok(if reached == Some(true) && any_exit { None } else { reached })
            }
        }
    }

    /// The value of a condition over params and literals, and the params it reads.
    fn decide(&mut self, cond: &Tokens) -> Option<bool> {
        let mut p = Eval { t: cond, at: 0, params: self.params, read: BTreeSet::new() };
        let v = p.or()?;
        if p.at != cond.len() {
            return None;
        }
        self.read.extend(p.read);
        Some(v != 0)
    }
}

fn starts(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| matches!(s.kind, StmtKind::Start { .. }) || s.children().iter().any(|c| starts(c)))
}

fn has_goto(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| matches!(s.kind, StmtKind::Goto(_)) || s.children().iter().any(|c| has_goto(c)))
}

fn may_exit_early(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Return | StmtKind::Break | StmtKind::Continue | StmtKind::Goto(_) => true,
        StmtKind::Loop { body } => !has_break_in_loop(body) || may_return_or_goto(body),
        StmtKind::Rust(toks) => toks.iter().any(|t| matches!(t.text.as_str(), "return" | "break" | "continue")),
        _ => s.children().iter().any(|c| may_exit_early(c)),
    })
}

fn may_return_or_goto(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Return | StmtKind::Goto(_) => true,
        StmtKind::Rust(toks) => toks.iter().any(|t| t.text == "return"),
        _ => s.children().iter().any(|c| may_return_or_goto(c)),
    })
}

fn has_break_in_loop(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Break => true,
        StmtKind::While { .. } | StmtKind::Loop { .. } | StmtKind::For { .. } => false,
        StmtKind::Rust(toks) => toks.iter().any(|t| t.text == "break"),
        _ => s.children().iter().any(|c| has_break_in_loop(c)),
    })
}

/// A condition of params, integer and boolean literals, `!`, comparisons, `&&`, `||` and brackets.
struct Eval<'e> {
    t: &'e [Token],
    at: usize,
    params: &'e BTreeMap<String, i128>,
    read: BTreeSet<String>,
}

impl Eval<'_> {
    fn peek(&self) -> &str {
        self.t.get(self.at).map_or("", |t| t.text.as_str())
    }

    fn eat(&mut self, text: &str) -> bool {
        let hit = self.peek() == text;
        self.at += usize::from(hit);
        hit
    }

    fn or(&mut self) -> Option<i128> {
        let mut v = self.and()?;
        while self.eat("||") {
            let r = self.and()?;
            v = i128::from(v != 0 || r != 0);
        }
        Some(v)
    }

    fn and(&mut self) -> Option<i128> {
        let mut v = self.cmp()?;
        while self.eat("&&") {
            let r = self.cmp()?;
            v = i128::from(v != 0 && r != 0);
        }
        Some(v)
    }

    fn cmp(&mut self) -> Option<i128> {
        let l = self.unary()?;
        for op in ["==", "!=", "<=", ">=", "<", ">"] {
            if self.eat(op) {
                let r = self.unary()?;
                let v = match op {
                    "==" => l == r,
                    "!=" => l != r,
                    "<=" => l <= r,
                    ">=" => l >= r,
                    "<" => l < r,
                    _ => l > r,
                };
                return Some(i128::from(v));
            }
        }
        Some(l)
    }

    fn unary(&mut self) -> Option<i128> {
        if self.eat("!") {
            return Some(i128::from(self.unary()? == 0));
        }
        if self.eat("(") {
            let v = self.or()?;
            return self.eat(")").then_some(v);
        }
        let t = self.t.get(self.at)?;
        self.at += 1;
        match t.text.as_str() {
            "true" => Some(1),
            "false" => Some(0),
            name if self.params.contains_key(name) => {
                self.read.insert(name.to_owned());
                Some(self.params[name])
            }
            _ => literal(&vec![t.clone()]),
        }
    }
}
