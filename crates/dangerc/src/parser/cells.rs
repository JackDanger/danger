//! A host component's protocol state, its transitions and its waits, and what background work
//! captures (docs/host-emit.md), written as Danger that `danger host --header` also writes as C++.
//!
//! ```text
//! #[host(class = "C", name = "m")]
//! cell NAME [guarded by MUTEX] {
//!     var V: bool | u8 .. u64 = INIT;
//!     transition T(a: u64, ..) [when GUARD] [notifies all | one] { V = EXPR; if C { .. } else { .. } }
//!     wait W(a: u64, ..) until PRED [unless S, ..] [for D];
//!     budget B: V <= BOUND;                       also `<`: an invariant the C++ checks as the cell changes
//! }
//! stop S;                                         a cancellation or shutdown that ends the waits naming it
//! anchor A;                                       a resource tasks and jobs use
//! task T [on POOL] captures A, B { .. }           also `job J(x: u64) on POOL captures A { .. }`
//! ```
//!
//! Statements: `NAME.T(e, ..);`, `let ok: bool = NAME.try_T(e, ..);`, `NAME.wait_W(x, ..);`,
//! `let woke: bool = NAME.wait_W(x, ..) for D;`, `S.stop();` and `release A;`. Expressions: `NAME.V`
//! in a proc (one atomic load) or a claim, `A.released()` and `S.stopped()`.
//!
//! The vars of a cell are packed in 64-bit words, as the C++ packs them, in `shared __cell_NAME:
//! u64` (or `[u64; K]` when they need more than one word). A transition of an atomic cell is a
//! `lock` of the cell's leaf mutex `__cell_NAME_lock: Mutex<bool> level 0` that loads the word,
//! checks the guard and stores the new word; a guarded cell's is the same code with no lock of its
//! own, and it must stand in a `lock .. = MUTEX { .. }` block. A guard that is false sets `aux
//! __rf_NAME_T`, and `invariant NAME_T_refused: !__rf_NAME_T;` is the claim that none is. A guarded
//! cell owns `condvar NAME;`, which its waits wait on and its `notifies` transitions notify, so
//! `src/parser/host.rs` writes those out after this pass. So does an atomic cell with a wait or a
//! `notifies`: its waits are `lock`s of its leaf mutex (then level 1, so that the notify, a host
//! statement, is under a lock above `__host`) that wait on its condition variable. A stop is `shared
//! __stop_S: bool`; `S.stop();` sets it under the lock of each cell with a wait `unless S`, and then
//! notifies that cell, so a waiter that checked the flag under the lock is asleep when the notify
//! comes, and `NAME_lost_wakeup` says whether a stop leaves one asleep. An anchor is `shared __anchor_A: bool`,
//! which `release A;` sets, and each task and job that captures it adds `invariant T_within_A`.
//! A budget is `invariant B: CELL.V <= BOUND;`, and each call of an effect that a transition `counts`
//! takes that transition first.

use crate::diag::{Error, Result};
use crate::lexer::{render, Kind, Token};
use crate::sugar::{split_top, toks};

type Tokens = Vec<Token>;

/// What `danger host --header` writes C++ for: every cell, anchor, and task or job that captures one.
#[derive(Debug, Clone, Default)]
pub struct Emitted {
    pub cells: Vec<Cell>,
    pub anchors: Vec<Anchor>,
    pub works: Vec<Work>,
    /// `stop S;`: a cancellation source or a shutdown, which ends every wait that names it.
    pub stops: Vec<Stop>,
    /// Each `param` a cell reads, with its type and value, for the C++ constants.
    pub params: Vec<(String, String, Tokens)>,
}

impl Emitted {
    pub fn is_empty(&self) -> bool {
        self.cells.is_empty() && self.anchors.is_empty() && self.stops.is_empty()
    }

    pub fn stop(&self, name: &str) -> Option<&Stop> {
        self.stops.iter().find(|s| s.name == name)
    }

    /// The cells with a wait that `stop` ends, in the model's order.
    pub fn stopped_by(&self, stop: &str) -> Vec<&Cell> {
        self.cells.iter().filter(|c| c.waits.iter().any(|w| w.unless.iter().any(|u| u == stop))).collect()
    }

    pub fn cell(&self, name: &str) -> Option<&Cell> {
        self.cells.iter().find(|c| c.name == name)
    }
}

/// The type of a value: `bool`, or an unsigned integer of so many bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ty {
    Bool,
    Int(u32),
}

impl Ty {
    pub fn read(text: &str) -> Option<Ty> {
        Some(match text {
            "bool" => Ty::Bool,
            "u8" => Ty::Int(8),
            "u16" => Ty::Int(16),
            "u32" => Ty::Int(32),
            "u64" => Ty::Int(64),
            _ => return None,
        })
    }

    pub fn bits(self) -> u32 {
        match self {
            Ty::Bool => 1,
            Ty::Int(n) => n,
        }
    }

    pub fn danger(self) -> String {
        match self {
            Ty::Bool => "bool".into(),
            Ty::Int(n) => format!("u{n}"),
        }
    }

    pub fn cpp(self) -> String {
        match self {
            Ty::Bool => "bool".into(),
            Ty::Int(n) => format!("std::uint{n}_t"),
        }
    }

    fn mask(self) -> u64 {
        if self.bits() == 64 {
            u64::MAX
        } else {
            (1u64 << self.bits()) - 1
        }
    }
}

#[derive(Debug, Clone)]
pub struct Var {
    pub name: String,
    pub ty: Ty,
    pub init: Expr,
    /// The word it is packed in, and its lowest bit there.
    pub word: usize,
    pub shift: u32,
}

#[derive(Debug, Clone)]
pub struct Arg {
    pub name: String,
    pub ty: Ty,
}

/// A statement of a transition's body. Every right side reads the state before the step.
#[derive(Debug, Clone)]
pub enum Stmt {
    Assign(String, Expr),
    If(Expr, Vec<Stmt>, Vec<Stmt>),
}

#[derive(Debug, Clone)]
pub struct Transition {
    pub name: String,
    pub args: Vec<Arg>,
    pub guard: Option<Expr>,
    pub body: Vec<Stmt>,
    /// `notifies all` (true) or `notifies one` (false).
    pub notifies: Option<bool>,
    /// `counts E`: each call of the effect `E` takes this transition first.
    pub counts: Option<String>,
    pub line: u32,
}

/// `budget NAME: COUNTER <= BOUND;` (or `<`): a cost claim over the cell's vars, an invariant of the model
/// that the C++ checks in each transition that changes what it reads.
#[derive(Debug, Clone)]
pub struct Budget {
    pub name: String,
    pub counter: String,
    /// `<` rather than `<=`.
    pub strict: bool,
    pub bound: Expr,
    pub line: u32,
}

impl Budget {
    /// The vars of its cell that it reads.
    pub fn reads(&self) -> Vec<String> {
        let mut out = vec![self.counter.clone()];
        self.bound.names(&mut out);
        out
    }

    pub fn op(&self) -> &'static str {
        if self.strict {
            "<"
        } else {
            "<="
        }
    }
}

#[derive(Debug, Clone)]
pub struct Wait {
    pub name: String,
    pub args: Vec<Arg>,
    pub pred: Expr,
    pub timeout: Option<Tokens>,
    /// `unless S, ..`: the stops that end it; then a call says whether `pred` held when it ended.
    pub unless: Vec<String>,
    pub line: u32,
}

impl Wait {
    /// The atomic cells this wait's predicate reads, sorted: the C++ wait takes one `const C<Host> &` per cell.
    pub fn reads_of_others(&self) -> Vec<String> {
        let mut out = Vec::new();
        self.pred.others(&mut out);
        out.sort();
        out.dedup();
        out
    }
}

#[derive(Debug, Clone)]
pub struct Cell {
    pub name: String,
    pub guarded: Option<String>,
    /// `#[host(class = "C", name = "m")]`: the class and member; the member is the cell's name by default.
    pub host: Option<(Option<String>, String)>,
    pub vars: Vec<Var>,
    pub transitions: Vec<Transition>,
    pub waits: Vec<Wait>,
    pub budgets: Vec<Budget>,
    pub words: usize,
    pub line: u32,
}

impl Cell {
    pub fn var(&self, name: &str) -> Option<&Var> {
        self.vars.iter().find(|v| v.name == name)
    }

    fn transition(&self, name: &str) -> Option<&Transition> {
        self.transitions.iter().find(|t| t.name == name)
    }

    fn wait(&self, name: &str) -> Option<&Wait> {
        self.waits.iter().find(|w| w.name == name)
    }


    pub fn notifies(&self) -> bool {
        self.transitions.iter().any(|t| t.notifies.is_some())
    }

    /// A guarded cell with a wait or a notify, or an atomic cell with one: it has a condition variable.
    pub fn has_condvar(&self) -> bool {
        self.notifies() || !self.waits.is_empty()
    }

    /// The lock a wait of the cell releases while it sleeps, and a stop takes before it notifies.
    pub fn wait_lock(&self) -> String {
        self.guarded.clone().unwrap_or_else(|| format!("__cell_{}_lock", self.name))
    }
}

/// `stop S;`: a cancellation source (a query killed while it waits) or a shutdown (every waiter):
/// `S.stop()` ends every wait that says `unless S`, now and later.
#[derive(Debug, Clone)]
pub struct Stop {
    pub name: String,
    pub host: Option<(Option<String>, String)>,
    pub line: u32,
}

#[derive(Debug, Clone)]
pub struct Anchor {
    pub name: String,
    pub host: Option<(Option<String>, String)>,
    pub line: u32,
}

/// A task or job, and the anchors it captures.
#[derive(Debug, Clone)]
pub struct Work {
    pub name: String,
    pub task: bool,
    pub pool: Option<String>,
    pub captures: Vec<String>,
    pub line: u32,
}

// ---------------------------------------------------------------------------------------------
// Expressions: the operators a cell allows, typed, written as Danger and as C++.

#[derive(Debug, Clone)]
pub enum Expr {
    Bool(bool),
    /// A literal's digits, without a suffix or `_`.
    Int(String),
    /// A var of the cell, an argument or a param.
    Name(String),
    /// `CELL.VAR` of another, atomic, cell.
    Other(String, String),
    Not(Box<Expr>),
    Bin(&'static str, Box<Expr>, Box<Expr>),
}

const OPS: [(&str, u8); 13] = [("||", 1), ("&&", 2), ("==", 3), ("!=", 3), ("<", 3), ("<=", 3), (">", 3), (">=", 3), ("+", 4), ("-", 4), ("*", 5), ("/", 5), ("%", 5)];

struct ExprParser<'a> {
    tokens: &'a [Token],
    at: usize,
    line: u32,
    /// Whether `CELL.VAR` may name another cell's var.
    others: bool,
}

impl ExprParser<'_> {
    fn err(&self, what: &str) -> Error {
        Error::at(self.line, format!("{what}: a cell's expressions use its vars, the arguments, params, literals, `!`, `&&`, `||`, comparisons, `+`, `-`, `*`, `/` and `%`"))
    }

    fn primary(&mut self) -> Result<Expr> {
        let Some(t) = self.tokens.get(self.at) else { return Err(self.err("an expression ends too soon")) };
        self.at += 1;
        if t.is("!") {
            return Ok(Expr::Not(Box::new(self.primary()?)));
        }
        if t.is("(") {
            let e = self.binary(0)?;
            if !self.tokens.get(self.at).is_some_and(|c| c.is(")")) {
                return Err(self.err("`(` without its `)`"));
            }
            self.at += 1;
            return Ok(e);
        }
        if t.is_ident() && (t.text == "true" || t.text == "false") {
            return Ok(Expr::Bool(t.text == "true"));
        }
        if t.kind == Kind::Literal && t.text.starts_with(|c: char| c.is_ascii_digit()) {
            let plain = t.text.replace('_', "");
            let digits = ["usize", "u64", "u32", "u16", "u8"].iter().find_map(|x| plain.strip_suffix(x).map(str::to_string)).unwrap_or(plain);
            let value = if let Some(hex) = digits.strip_prefix("0x") { u64::from_str_radix(hex, 16).ok() } else { digits.parse::<u64>().ok() };
            let Some(value) = value else { return Err(self.err(&format!("`{}` is not an unsigned integer", t.text))) };
            return Ok(Expr::Int(value.to_string()));
        }
        if t.is_ident() {
            if self.tokens.get(self.at).is_some_and(|d| d.is(".")) {
                let var = self.tokens.get(self.at + 1).filter(|v| v.is_ident());
                match var {
                    Some(v) if self.others && !self.tokens.get(self.at + 2).is_some_and(|p| p.is("(")) => {
                        self.at += 2;
                        return Ok(Expr::Other(t.text.clone(), v.text.clone()));
                    }
                    _ => return Err(self.err(&format!("`{}.` reads another cell's var only in a guarded cell's wait", t.text))),
                }
            }
            if self.tokens.get(self.at).is_some_and(|d| d.is("(") || d.is("[") || d.is("::")) {
                return Err(self.err(&format!("`{}` is called or indexed", t.text)));
            }
            return Ok(Expr::Name(t.text.clone()));
        }
        Err(self.err(&format!("`{}` is not allowed", t.text)))
    }

    fn binary(&mut self, min: u8) -> Result<Expr> {
        let mut left = self.primary()?;
        while let Some(t) = self.tokens.get(self.at) {
            let Some(&(op, prec)) = OPS.iter().find(|(o, _)| t.is(o)) else { break };
            if prec <= min {
                break;
            }
            self.at += 1;
            let right = self.binary(prec)?;
            if prec == 3 && self.tokens.get(self.at).is_some_and(|n| OPS.iter().any(|(o, p)| *p == 3 && n.is(o))) {
                return Err(self.err("comparisons do not chain: add parentheses"));
            }
            left = Expr::Bin(op, Box::new(left), Box::new(right));
        }
        Ok(left)
    }
}

fn parse_expr(tokens: &[Token], line: u32, others: bool) -> Result<Expr> {
    let mut p = ExprParser { tokens, at: 0, line, others };
    if tokens.is_empty() {
        return Err(p.err("an empty expression"));
    }
    let e = p.binary(0)?;
    if let Some(t) = tokens.get(p.at) {
        return Err(p.err(&format!("`{}` is not allowed here", t.text)));
    }
    Ok(e)
}

impl Expr {
    fn others(&self, out: &mut Vec<String>) {
        match self {
            Expr::Other(c, _) => out.push(c.clone()),
            Expr::Not(e) => e.others(out),
            Expr::Bin(_, a, b) => {
                a.others(out);
                b.others(out);
            }
            _ => {}
        }
    }

    fn names(&self, out: &mut Vec<String>) {
        match self {
            Expr::Name(n) => out.push(n.clone()),
            Expr::Not(e) => e.names(out),
            Expr::Bin(_, a, b) => {
                a.names(out);
                b.names(out);
            }
            _ => {}
        }
    }

    /// The type, where `of` gives each name's and `other` each other cell's var's.
    fn ty(&self, line: u32, of: &dyn Fn(&str) -> Option<Ty>, other: &dyn Fn(&str, &str) -> Option<Ty>) -> Result<Ty> {
        let bad = |what: String| Error::at(line, what);
        Ok(match self {
            Expr::Bool(_) => Ty::Bool,
            Expr::Int(_) => Ty::Int(0),
            Expr::Name(n) => of(n).ok_or_else(|| bad(format!("`{n}` is no var of the cell, argument or param")))?,
            Expr::Other(c, v) => other(c, v).ok_or_else(|| bad(format!("`{c}.{v}` is no var of an atomic cell")))?,
            Expr::Not(e) => match e.ty(line, of, other)? {
                Ty::Bool => Ty::Bool,
                Ty::Int(_) => return Err(bad("`!` negates a `bool`: a cell has no bitwise operators".into())),
            },
            Expr::Bin(op, a, b) => {
                let (l, r) = (a.ty(line, of, other)?, b.ty(line, of, other)?);
                let logical = matches!(*op, "&&" | "||");
                let compare = matches!(*op, "==" | "!=" | "<" | "<=" | ">" | ">=");
                match (l, r) {
                    (Ty::Bool, Ty::Bool) if logical || matches!(*op, "==" | "!=") => Ty::Bool,
                    (Ty::Int(x), Ty::Int(y)) if !logical => {
                        if x != 0 && y != 0 && x != y {
                            return Err(bad(format!("`{op}` of a u{x} and a u{y}: a cell does not convert between widths")));
                        }
                        if compare {
                            Ty::Bool
                        } else {
                            Ty::Int(x.max(y))
                        }
                    }
                    _ => return Err(bad(format!("`{op}` of a {} and a {}", name_of(l), name_of(r)))),
                }
            }
        })
    }

    /// As Danger, each name as `name` writes it.
    pub fn danger(&self, name: &dyn Fn(&str) -> String, other: &dyn Fn(&str, &str) -> String) -> String {
        match self {
            Expr::Bool(b) => b.to_string(),
            Expr::Int(d) => d.clone(),
            Expr::Name(n) => name(n),
            Expr::Other(c, v) => other(c, v),
            Expr::Not(e) => format!("(!{})", e.danger(name, other)),
            Expr::Bin(op, a, b) => format!("({} {op} {})", a.danger(name, other), b.danger(name, other)),
        }
    }

    /// As C++: every literal an unsigned 64-bit one, so no operand is signed.
    pub fn cpp(&self, name: &dyn Fn(&str) -> String, other: &dyn Fn(&str, &str) -> String) -> String {
        match self {
            Expr::Bool(b) => b.to_string(),
            Expr::Int(d) => format!("{d}ULL"),
            Expr::Name(n) => name(n),
            Expr::Other(c, v) => other(c, v),
            Expr::Not(e) => format!("(!{})", e.cpp(name, other)),
            Expr::Bin(op, a, b) => format!("({} {op} {})", a.cpp(name, other), b.cpp(name, other)),
        }
    }
}

fn name_of(t: Ty) -> String {
    match t {
        Ty::Bool => "bool".into(),
        Ty::Int(0) => "integer".into(),
        Ty::Int(n) => format!("u{n}"),
    }
}

fn fits(want: Ty, got: Ty) -> bool {
    match (want, got) {
        (Ty::Bool, Ty::Bool) => true,
        (Ty::Int(a), Ty::Int(b)) => b == 0 || a == b,
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------
// Reading the items.

fn deeper(t: &Token) -> i32 {
    match t.text.as_str() {
        "(" | "[" | "{" if t.kind == Kind::Punct => 1,
        ")" | "]" | "}" if t.kind == Kind::Punct => -1,
        _ => 0,
    }
}

fn close_of(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(open) {
        depth += deeper(t);
        if depth == 0 {
            return Some(k);
        }
    }
    None
}

fn next_at_depth(tokens: &[Token], from: usize, what: &[&str]) -> Option<usize> {
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(from) {
        if depth == 0 && what.iter().any(|w| t.is(w)) {
            return Some(k);
        }
        depth += deeper(t);
        if depth < 0 {
            return None;
        }
    }
    None
}

fn is_item_start(tokens: &[Token], i: usize) -> bool {
    i == 0 || matches!(tokens[i - 1].text.as_str(), ";" | "}" | "]")
}

fn is_stmt_start(tokens: &[Token], i: usize) -> bool {
    i == 0 || matches!(tokens[i - 1].text.as_str(), ";" | "}" | "{")
}

/// `(a: u64, b: bool)`: the arguments, from `tokens[open]`; and where the tokens go on.
fn args(tokens: &[Token], open: usize, line: u32, what: &str) -> Result<(Vec<Arg>, usize)> {
    if !tokens.get(open).is_some_and(|t| t.is("(")) {
        return Err(Error::at(line, format!("{what} takes its arguments in parentheses: `()`")));
    }
    let close = close_of(tokens, open).ok_or_else(|| Error::at(line, format!("{what}: `(` without its `)`")))?;
    let mut out: Vec<Arg> = Vec::new();
    let inner = &tokens[open + 1..close];
    if !inner.is_empty() {
        for part in split_top(inner, ",") {
            match part.as_slice() {
                [name, colon, ty] if name.is_ident() && colon.is(":") && Ty::read(&ty.text).is_some() => {
                    if out.iter().any(|a| a.name == name.text) {
                        return Err(Error::at(line, format!("{what}: two arguments named `{}`", name.text)));
                    }
                    out.push(Arg { name: name.text.clone(), ty: Ty::read(&ty.text).unwrap() });
                }
                _ => return Err(Error::at(line, format!("{what}: an argument is `NAME: T`, with `T` a `bool` or `u8` .. `u64`, not `{}`", render(&part)))),
            }
        }
    }
    Ok((out, close + 1))
}

fn body(tokens: &[Token], line: u32) -> Result<Vec<Stmt>> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if t.is("if") {
            let (stmt, next) = if_stmt(tokens, i, line)?;
            out.push(stmt);
            i = next;
            continue;
        }
        let end = next_at_depth(tokens, i, &[";"]).ok_or_else(|| Error::at(line, "a transition's statement ends with `;`"))?;
        match &tokens[i..end] {
            [name, eq, rhs @ ..] if name.is_ident() && eq.is("=") && !rhs.is_empty() => out.push(Stmt::Assign(name.text.clone(), parse_expr(rhs, line, false)?)),
            other => return Err(Error::at(line, format!("a transition's body is `VAR = EXPR;` and `if COND {{ .. }} else {{ .. }}`, not `{}`", render(other)))),
        }
        i = end + 1;
    }
    Ok(out)
}

fn if_stmt(tokens: &[Token], i: usize, line: u32) -> Result<(Stmt, usize)> {
    let open = next_at_depth(tokens, i + 1, &["{"]).ok_or_else(|| Error::at(line, "`if COND { .. }`"))?;
    let close = close_of(tokens, open).ok_or_else(|| Error::at(line, "`{` without its `}`"))?;
    let cond = parse_expr(&tokens[i + 1..open], line, false)?;
    let then = body(&tokens[open + 1..close], line)?;
    if !tokens.get(close + 1).is_some_and(|t| t.is("else")) {
        return Ok((Stmt::If(cond, then, Vec::new()), close + 1));
    }
    if tokens.get(close + 2).is_some_and(|t| t.is("if")) {
        let (inner, next) = if_stmt(tokens, close + 2, line)?;
        return Ok((Stmt::If(cond, then, vec![inner]), next));
    }
    let eopen = close + 2;
    if !tokens.get(eopen).is_some_and(|t| t.is("{")) {
        return Err(Error::at(line, "`else { .. }`"));
    }
    let eclose = close_of(tokens, eopen).ok_or_else(|| Error::at(line, "`{` without its `}`"))?;
    Ok((Stmt::If(cond, then, body(&tokens[eopen + 1..eclose], line)?), eclose + 1))
}

fn assigned(stmts: &[Stmt], out: &mut Vec<String>) {
    for s in stmts {
        match s {
            Stmt::Assign(n, _) => out.push(n.clone()),
            Stmt::If(_, a, b) => {
                assigned(a, out);
                assigned(b, out);
            }
        }
    }
}

/// The host attribute a cell or anchor item carries.
fn host_of(attrs: &[Token], line: u32, what: &str) -> Result<Option<(Option<String>, String)>> {
    if attrs.is_empty() {
        return Ok(None);
    }
    match crate::discipline::host_attribute(attrs) {
        Some(Ok(h)) => Ok(Some((h.class, h.name))),
        Some(Err(why)) => Err(Error::at(line, why)),
        None => Err(Error::at(line, format!("{what} takes `#[host(class = \"C\", name = \"m\")]` and no other attribute, not `{}`", render(attrs)))),
    }
}

/// `cell NAME [guarded by M] { .. }` from `tokens[i]`, the word `cell`: the cell and where the tokens go on.
fn cell_item(tokens: &[Token], i: usize, attrs: &[Token]) -> Result<(Cell, usize)> {
    let line = tokens[i].line;
    let name = tokens[i + 1].text.clone();
    let what = format!("cell `{name}`");
    let open = next_at_depth(tokens, i + 2, &["{", ";"]).filter(|&k| tokens[k].is("{")).ok_or_else(|| Error::at(line, format!("{what} needs a body in braces")))?;
    let guarded = match &tokens[i + 2..open] {
        [] => None,
        [g, b, m] if g.is("guarded") && b.is("by") && m.is_ident() => Some(m.text.clone()),
        _ => return Err(Error::at(line, format!("the item is `cell {name} {{ .. }}` or `cell {name} guarded by MUTEX {{ .. }}`"))),
    };
    let close = close_of(tokens, open).ok_or_else(|| Error::at(line, format!("{what}: `{{` without its `}}`")))?;
    let inner = &tokens[open + 1..close];
    let mut cell = Cell { name: name.clone(), guarded, host: host_of(attrs, line, &what)?, vars: Vec::new(), transitions: Vec::new(), waits: Vec::new(), budgets: Vec::new(), words: 0, line };
    let mut k = 0;
    while k < inner.len() {
        let t = &inner[k];
        let line = t.line;
        let named = inner.get(k + 1).filter(|n| n.is_ident()).map(|n| n.text.clone());
        match (t.text.as_str(), named) {
            ("var", Some(v)) => {
                let end = next_at_depth(inner, k, &[";"]).ok_or_else(|| Error::at(line, "`var NAME: T = INIT;` ends with `;`"))?;
                let (ty, init) = match &inner[k + 2..end] {
                    [colon, ty, eq, init @ ..] if colon.is(":") && eq.is("=") && !init.is_empty() => (Ty::read(&ty.text), init),
                    _ => (None, &inner[0..0]),
                };
                let Some(ty) = ty else { return Err(Error::at(line, format!("{what}: a var is `var {v}: T = INIT;`, with `T` a `bool` or `u8` .. `u64`"))) };
                let init = parse_expr(init, line, false)?;
                if !matches!(init, Expr::Bool(_) | Expr::Int(_) | Expr::Name(_)) {
                    return Err(Error::at(line, format!("{what}: `{v}` starts as a literal or a param")));
                }
                cell.vars.push(Var { name: v, ty, init, word: 0, shift: 0 });
                k = end + 1;
            }
            ("transition", Some(tn)) => {
                let twhat = format!("transition `{name}.{tn}`");
                let (args, at) = args(inner, k + 2, line, &twhat)?;
                let bopen = next_at_depth(inner, at, &["{", ";"]).filter(|&o| inner[o].is("{")).ok_or_else(|| Error::at(line, format!("{twhat} needs a body in braces")))?;
                let bclose = close_of(inner, bopen).ok_or_else(|| Error::at(line, format!("{twhat}: `{{` without its `}}`")))?;
                let mut head = &inner[at..bopen];
                let mut notifies = None;
                if let [rest @ .., n, which] = head {
                    if n.is("notifies") && (which.is("all") || which.is("one")) {
                        notifies = Some(which.is("all"));
                        head = rest;
                    }
                }
                let mut counts = None;
                if let [c, e, rest @ ..] = head {
                    if c.is("counts") && e.is_ident() {
                        counts = Some(e.text.clone());
                        head = rest;
                    }
                }
                let guard = match head {
                    [] => None,
                    [w, g @ ..] if w.is("when") && !g.is_empty() => Some(parse_expr(g, line, false)?),
                    _ => return Err(Error::at(line, format!("{twhat}: after its arguments, `counts EFFECT`, `when GUARD` and then `notifies all` or `notifies one`"))),
                };
                let body = body(&inner[bopen + 1..bclose], line)?;
                cell.transitions.push(Transition { name: tn, args, guard, body, notifies, counts, line });
                k = bclose + 1;
            }
            ("wait", Some(wn)) => {
                let wwhat = format!("wait `{name}.{wn}`");
                let (args, at) = args(inner, k + 2, line, &wwhat)?;
                let end = next_at_depth(inner, at, &[";"]).ok_or_else(|| Error::at(line, format!("{wwhat} ends with `;`")))?;
                let rest = &inner[at..end];
                if !rest.first().is_some_and(|u| u.is("until")) {
                    return Err(Error::at(line, format!("the item is `wait {wn}(..) until PRED [unless S, ..] [for D];`")));
                }
                let rest = &rest[1..];
                let for_at = rest.iter().position(|f| f.is("for"));
                let (rest, timeout) = match for_at {
                    Some(f) => (&rest[..f], Some(rest[f + 1..].to_vec()).filter(|d| !d.is_empty())),
                    None => (rest, None),
                };
                if for_at.is_some() && timeout.is_none() {
                    return Err(Error::at(line, format!("{wwhat}: `for D`, the most ticks it waits")));
                }
                let (pred, unless) = match rest.iter().position(|u| u.is("unless")) {
                    Some(u) => {
                        let names: Vec<String> = split_top(&rest[u + 1..], ",").iter().map(|n| render(n)).collect();
                        if names.is_empty() || names.iter().any(|n| n.is_empty() || n.contains(' ')) {
                            return Err(Error::at(line, format!("{wwhat}: `unless S, ..` names the stops that end it")));
                        }
                        (&rest[..u], names)
                    }
                    None => (rest, Vec::new()),
                };
                let pred = parse_expr(pred, line, true)?;
                cell.waits.push(Wait { name: wn, args, pred, timeout, unless, line });
                k = end + 1;
            }
            ("budget", Some(bn)) => {
                let end = next_at_depth(inner, k, &[";"]).ok_or_else(|| Error::at(line, "`budget NAME: COUNTER <= BOUND;` ends with `;`"))?;
                let shape = format!("{what}: a budget is `budget {bn}: COUNTER <= BOUND;` (or `<`), `COUNTER` a var of the cell");
                let (counter, strict, bound) = match &inner[k + 2..end] {
                    [colon, v, op, bound @ ..] if colon.is(":") && v.is_ident() && (op.is("<=") || op.is("<")) && !bound.is_empty() => (v.text.clone(), op.is("<"), bound),
                    _ => return Err(Error::at(line, shape)),
                };
                let bound = parse_expr(bound, line, false)?;
                cell.budgets.push(Budget { name: bn, counter, strict, bound, line });
                k = end + 1;
            }
            _ => return Err(Error::at(line, format!("{what} holds `var`, `transition`, `wait` and `budget` items, not `{}`", t.text))),
        }
    }
    Ok((cell, close + 1))
}

impl Cell {
    /// Packs the vars and checks every name and expression.
    fn settle(&mut self, params: &[(String, String, Tokens)]) -> Result<()> {
        let what = format!("cell `{}`", self.name);
        if self.vars.is_empty() {
            return Err(Error::at(self.line, format!("{what} has no `var`")));
        }
        let (mut word, mut used) = (0usize, 0u32);
        for v in &mut self.vars {
            if used + v.ty.bits() > 64 {
                word += 1;
                used = 0;
            }
            v.word = word;
            v.shift = used;
            used += v.ty.bits();
        }
        self.words = word + 1;
        let mut names: Vec<String> = vec!["snapshot".into(), "id".into()];
        let mut method = |n: String, line: u32| -> Result<()> {
            if names.contains(&n) {
                return Err(Error::at(line, format!("{what}: `{n}` names two of its members (a var's getter, a transition, `try_T`, `wait_W` and `snapshot` are each a C++ method)")));
            }
            names.push(n);
            Ok(())
        };
        for v in &self.vars {
            method(v.name.clone(), self.line)?;
        }
        for t in &self.transitions {
            method(t.name.clone(), t.line)?;
            method(format!("try_{}", t.name), t.line)?;
        }
        for w in &self.waits {
            method(format!("wait_{}", w.name), w.line)?;
            method(format!("wait_{}_until", w.name), w.line)?;
        }
        let param = |n: &str| params.iter().find(|p| p.0 == n).and_then(|p| Ty::read(&p.1));
        for v in &self.vars {
            let got = v.init.ty(self.line, &param, &|_, _| None)?;
            if !fits(v.ty, got) {
                return Err(Error::at(self.line, format!("{what}: `{}` is a {} and starts as a {}", v.name, v.ty.danger(), name_of(got))));
            }
        }
        let vars: Vec<(String, Ty)> = self.vars.iter().map(|v| (v.name.clone(), v.ty)).collect();
        let scope = |args: &[Arg], n: &str| vars.iter().find(|v| v.0 == n).map(|v| v.1).or_else(|| args.iter().find(|a| a.name == n).map(|a| a.ty)).or_else(|| param(n));
        for t in &self.transitions {
            for a in &t.args {
                if vars.iter().any(|v| v.0 == a.name) {
                    return Err(Error::at(t.line, format!("transition `{}.{}`: the argument `{}` has the name of a var", self.name, t.name, a.name)));
                }
            }
            if t.notifies.is_some() && self.guarded.is_none() && self.words > 1 {
                return Err(Error::at(t.line, format!("transition `{}.{}` notifies, and an atomic cell has a condition variable only when its vars fit in 64 bits", self.name, t.name)));
            }
            let of = |n: &str| scope(&t.args, n);
            if let Some(g) = &t.guard {
                if g.ty(t.line, &of, &|_, _| None)? != Ty::Bool {
                    return Err(Error::at(t.line, format!("transition `{}.{}`: its `when` is a `bool`", self.name, t.name)));
                }
            }
            check_body(&t.body, t.line, &of, &vars)?;
            if t.counts.is_some() {
                if !t.args.is_empty() {
                    return Err(Error::at(t.line, format!("transition `{}.{}` counts an effect, and takes no arguments", self.name, t.name)));
                }
                if self.guarded.is_some() {
                    return Err(Error::at(t.line, format!("transition `{}.{}` counts an effect, and its cell is guarded by a mutex: count in an atomic cell", self.name, t.name)));
                }
            }
        }
        for b in &self.budgets {
            let bwhat = format!("budget `{}` of cell `{}`", b.name, self.name);
            match vars.iter().find(|v| v.0 == b.counter) {
                Some((_, Ty::Int(_))) => {}
                _ => return Err(Error::at(b.line, format!("{bwhat}: `{}` is not an integer var of the cell: a budget bounds a counter", b.counter))),
            }
            let of = |n: &str| vars.iter().find(|v| v.0 == n).map(|v| v.1).or_else(|| param(n));
            let claim = Expr::Bin(b.op(), Box::new(Expr::Name(b.counter.clone())), Box::new(b.bound.clone()));
            if b.bound.ty(b.line, &of, &|_, _| None)? == Ty::Bool {
                return Err(Error::at(b.line, format!("{bwhat}: its bound is an integer")));
            }
            claim.ty(b.line, &of, &|_, _| None)?;
        }
        Ok(())
    }
}

fn check_body(stmts: &[Stmt], line: u32, of: &dyn Fn(&str) -> Option<Ty>, vars: &[(String, Ty)]) -> Result<()> {
    for s in stmts {
        match s {
            Stmt::Assign(n, e) => {
                let Some(ty) = vars.iter().find(|v| v.0 == *n).map(|v| v.1) else { return Err(Error::at(line, format!("a transition assigns only its cell's vars, and `{n}` is none"))) };
                let got = e.ty(line, of, &|_, _| None)?;
                if !fits(ty, got) {
                    return Err(Error::at(line, format!("`{n}` is a {} and is given a {}", ty.danger(), name_of(got))));
                }
            }
            Stmt::If(c, a, b) => {
                if c.ty(line, of, &|_, _| None)? != Ty::Bool {
                    return Err(Error::at(line, "an `if` in a transition tests a `bool`"));
                }
                check_body(a, line, of, vars)?;
                check_body(b, line, of, vars)?;
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Writing it out as Danger.

/// A var of a cell read from `word`, an expression of type u64.
fn decode(v: &Var, word: &str) -> String {
    let bits = if v.shift == 0 { format!("({word})") } else { format!("(({word}) >> {})", v.shift) };
    let masked = if v.ty.bits() == 64 { bits } else { format!("({bits} & {})", v.ty.mask()) };
    match v.ty {
        Ty::Bool => format!("({masked} != 0)"),
        Ty::Int(64) => masked,
        Ty::Int(n) => format!("({masked} as u{n})"),
    }
}

fn word_place(cell: &Cell, k: usize) -> String {
    if cell.words == 1 {
        format!("__cell_{}", cell.name)
    } else {
        format!("__cell_{}[{k}]", cell.name)
    }
}

/// How a proc (`load`) or a claim reads a var.
fn read(cell: &Cell, v: &Var, claim: bool) -> String {
    let place = word_place(cell, v.word);
    decode(v, &if claim { place } else { format!("load {place}") })
}

/// Word `k` of the cell from the value of each var, as `value` names it.
fn encode(cell: &Cell, k: usize, value: &dyn Fn(&Var) -> String) -> String {
    let parts: Vec<String> = cell
        .vars
        .iter()
        .filter(|v| v.word == k)
        .map(|v| {
            let x = format!("(({}) as u64)", value(v));
            let masked = if v.ty.bits() == 64 || v.ty == Ty::Bool { x } else { format!("({x} & {})", v.ty.mask()) };
            if v.shift == 0 {
                masked
            } else {
                format!("({masked} << {})", v.shift)
            }
        })
        .collect();
    parts.join(" | ")
}

fn stmts_danger(stmts: &[Stmt], name: &dyn Fn(&str) -> String, out: &mut String) {
    for s in stmts {
        match s {
            Stmt::Assign(n, e) => out.push_str(&format!("__n_{n} = {}; ", e.danger(name, &|_, _| String::new()))),
            Stmt::If(c, a, b) => {
                out.push_str(&format!("if {} {{ ", c.danger(name, &|_, _| String::new())));
                stmts_danger(a, name, out);
                out.push_str("} ");
                if !b.is_empty() {
                    out.push_str("else { ");
                    stmts_danger(b, name, out);
                    out.push_str("} ");
                }
            }
        }
    }
}

struct Writer<'a> {
    emitted: &'a Emitted,
    fresh: std::cell::Cell<usize>,
    /// The transitions some statement takes with no `try_`: each gets its `_refused` claim.
    refusable: std::cell::RefCell<std::collections::BTreeSet<(String, String)>>,
}

impl Writer<'_> {
    fn fresh(&self) -> usize {
        let n = self.fresh.get();
        self.fresh.set(n + 1);
        n
    }

    /// `CELL.T(args)` taken: the code, with `ok` set when the guard held (a `try_`).
    fn transition(&self, cell: &Cell, t: &Transition, actual: &[Tokens], ok: Option<&str>, line: u32) -> Result<String> {
        if actual.len() != t.args.len() {
            return Err(Error::at(line, format!("transition `{}.{}` takes {} argument{}", cell.name, t.name, t.args.len(), if t.args.len() == 1 { "" } else { "s" })));
        }
        let n = self.fresh();
        let mut s = String::from("{ ");
        for (a, e) in t.args.iter().zip(actual) {
            s.push_str(&format!("let __a{n}_{}: {} = {}; ", a.name, a.ty.danger(), render(e)));
        }
        let inner_open = match &cell.guarded {
            None => format!("lock __cg{n} = __cell_{}_lock {{ ", cell.name),
            Some(_) => "{ ".to_string(),
        };
        s.push_str(&inner_open);
        for k in 0..cell.words {
            s.push_str(&format!("let __w{n}_{k}: u64 = load {}; ", word_place(cell, k)));
        }
        for v in &cell.vars {
            s.push_str(&format!("let __v_{}: {} = {}; ", v.name, v.ty.danger(), decode(v, &format!("__w{n}_{}", v.word))));
        }
        let name = |x: &str| {
            if cell.var(x).is_some() {
                format!("__v_{x}")
            } else if t.args.iter().any(|a| a.name == x) {
                format!("__a{n}_{x}")
            } else {
                x.to_string()
            }
        };
        let guard = t.guard.as_ref().map_or("true".to_string(), |g| g.danger(&name, &|_, _| String::new()));
        s.push_str(&format!("if {guard} {{ "));
        let mut changed = Vec::new();
        assigned(&t.body, &mut changed);
        changed.sort();
        changed.dedup();
        for v in &changed {
            let var = cell.var(v).expect("checked");
            s.push_str(&format!("let mut __n_{v}: {} = __v_{v}; ", var.ty.danger()));
        }
        stmts_danger(&t.body, &name, &mut s);
        for k in 0..cell.words {
            if cell.vars.iter().any(|v| v.word == k && changed.contains(&v.name)) {
                let value = |v: &Var| if changed.contains(&v.name) { format!("__n_{}", v.name) } else { format!("__v_{}", v.name) };
                s.push_str(&format!("store {} = {}; ", word_place(cell, k), encode(cell, k, &value)));
            }
        }
        if let Some(ok) = ok {
            s.push_str(&format!("{ok} = true; "));
        }
        match t.notifies {
            Some(true) => s.push_str(&format!("notify_all {}; ", cell.name)),
            Some(false) => s.push_str(&format!("notify_one {}; ", cell.name)),
            None => {}
        }
        s.push_str("} ");
        if ok.is_none() && t.guard.is_some() {
            s.push_str(&format!("else {{ aux {{ __rf_{}_{} = true; }} }} ", cell.name, t.name));
            self.refusable.borrow_mut().insert((cell.name.clone(), t.name.clone()));
        }
        s.push_str("} }");
        Ok(s)
    }

    /// `S.stop();`: the flag set under the lock each cell with a wait `unless S` waits under, then that cell's
    /// notify, so a waiter that checked the flag under the lock is asleep when the notify comes (the C++ stop
    /// source wakes each waiter's cell the same way, under the cell's wake mutex).
    fn stop(&self, s: &str, locks: &[(String, usize)], at: usize, line: u32) -> Result<String> {
        let cells = self.emitted.stopped_by(s);
        if cells.is_empty() {
            return Ok(format!("store __stop_{s} = true;"));
        }
        let mut code = String::new();
        for c in cells {
            let lock = c.wait_lock();
            if locks.iter().any(|(l, close)| *l == lock && *close > at) {
                return Err(Error::at(line, format!("`{s}.stop();` takes `{lock}`, under which cell `{}` waits, to wake its waiters: call it outside the `lock .. = {lock}` block", c.name)));
            }
            let n = self.fresh();
            code.push_str(&format!("lock __st{n} = {lock} {{ store __stop_{s} = true; }} notify_all {}; ", c.name));
        }
        Ok(code)
    }

    /// The condition of `CELL.wait_W(args)`, with each argument's tokens in place of its name.
    fn predicate(&self, cell: &Cell, w: &Wait, actual: &[Tokens], line: u32) -> Result<String> {
        if actual.len() != w.args.len() {
            return Err(Error::at(line, format!("wait `{}.{}` takes {} argument{}", cell.name, w.name, w.args.len(), if w.args.len() == 1 { "" } else { "s" })));
        }
        for e in actual {
            if !matches!(e.as_slice(), [t] if t.is_ident() || t.kind == Kind::Literal) {
                return Err(Error::at(line, format!("wait `{}.{}`: an argument is a local or a literal, since the predicate reads it at each wakeup, not `{}`", cell.name, w.name, render(e))));
            }
        }
        let name = |x: &str| {
            if let Some(v) = cell.var(x) {
                read(cell, v, false)
            } else if let Some(k) = w.args.iter().position(|a| a.name == x) {
                format!("({})", render(&actual[k]))
            } else {
                x.to_string()
            }
        };
        let other = |c: &str, v: &str| {
            let cell = self.emitted.cell(c).expect("checked");
            read(cell, cell.var(v).expect("checked"), false)
        };
        Ok(w.pred.danger(&name, &other))
    }
}

/// The argument lists of a call: `(a, b)` from `tokens[open]`.
fn actuals(tokens: &[Token], open: usize, line: u32) -> Result<(Vec<Tokens>, usize)> {
    let close = close_of(tokens, open).ok_or_else(|| Error::at(line, "`(` without its `)`"))?;
    let inner = &tokens[open + 1..close];
    let list = if inner.is_empty() { Vec::new() } else { split_top(inner, ",") };
    Ok((list, close + 1))
}

/// Where the code stands: in a proc-like body, whose reads are loads; in a claim; or elsewhere.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    Code,
    Claim,
    Other,
}

fn place_of(word: &str) -> Option<Place> {
    Some(match word {
        "proc" | "machine" | "task" | "job" | "callback" => Place::Code,
        "invariant" | "lemma" | "property" | "cover" | "transition" | "model" | "monitor" | "fair" => Place::Claim,
        "fn" | "spec" | "shared" | "aux" | "param" | "const" | "static" | "struct" | "enum" | "impl" | "mod" | "use" | "effect" | "type" | "trait" => Place::Other,
        _ => return None,
    })
}

/// The tokens with every cell, anchor and capture written as Danger, and what the emitter needs.
pub fn expand(tokens: Vec<Token>) -> Result<(Vec<Token>, Emitted)> {
    let any = tokens.iter().enumerate().any(|(i, t)| (t.is("cell") || t.is("anchor") || t.is("stop")) && is_item_start(&tokens, i) && tokens.get(i + 1).is_some_and(Token::is_ident) && (!t.is("stop") || tokens.get(i + 2).is_some_and(|s| s.is(";"))));
    if !any {
        return Ok((tokens, Emitted::default()));
    }
    let mut emitted = Emitted::default();
    let mut rest: Tokens = Vec::new();
    // Params, for the expressions of the cells.
    let mut params: Vec<(String, String, Tokens)> = Vec::new();
    let mut depth = 0i32;
    for (i, t) in tokens.iter().enumerate() {
        if depth == 0 && t.is("param") && is_item_start(&tokens, i) {
            if let (Some(n), Some(c), Some(ty)) = (tokens.get(i + 1), tokens.get(i + 2), tokens.get(i + 3)) {
                if n.is_ident() && c.is(":") {
                    let end = next_at_depth(&tokens, i, &[";"]).unwrap_or(i);
                    let eq = tokens[i..end].iter().position(|t| t.is("=")).map(|k| i + k);
                    let value = eq.map(|e| tokens[e + 1..end].to_vec()).unwrap_or_default();
                    params.push((n.text.clone(), ty.text.clone(), value));
                }
            }
        }
        depth += deeper(t);
    }
    // The items.
    let mut i = 0;
    depth = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let top = depth == 0 && is_item_start(&tokens, i);
        let named = tokens.get(i + 1).is_some_and(Token::is_ident);
        let stop_item = t.is("stop") && tokens.get(i + 2).is_some_and(|s| s.is(";"));
        if top && named && (t.is("cell") || t.is("anchor") || stop_item) {
            // The attribute right before it is the item's.
            let mut attrs = Vec::new();
            if rest.last().is_some_and(|l| l.is("]")) {
                let mut d = 0i32;
                let mut k = rest.len();
                while k > 0 {
                    k -= 1;
                    d += deeper(&rest[k]);
                    if d == 0 {
                        break;
                    }
                }
                if k > 0 && rest[k - 1].is("#") {
                    attrs = rest.split_off(k - 1);
                }
            }
            if stop_item {
                let name = tokens[i + 1].text.clone();
                let host = host_of(&attrs, t.line, &format!("stop `{name}`"))?;
                emitted.stops.push(Stop { name, host, line: t.line });
                i += 3;
                continue;
            }
            if t.is("anchor") {
                let line = t.line;
                if !tokens.get(i + 2).is_some_and(|s| s.is(";")) {
                    return Err(Error::at(line, "the item is `anchor NAME;`"));
                }
                let name = tokens[i + 1].text.clone();
                let host = host_of(&attrs, line, &format!("anchor `{name}`"))?;
                emitted.anchors.push(Anchor { name, host, line });
                i += 3;
                continue;
            }
            let (cell, next) = cell_item(&tokens, i, &attrs)?;
            emitted.cells.push(cell);
            i = next;
            continue;
        }
        // `task T [on P] captures A, B {`, `job J(x: u64) on P captures A {`
        if top && named && (t.is("task") || t.is("job")) {
            if let Some(open) = next_at_depth(&tokens, i + 2, &["{", ";"]).filter(|&o| tokens[o].is("{")) {
                let head = &tokens[i + 2..open];
                let at = head.iter().position(|h| h.is("captures"));
                let pool = head.iter().position(|h| h.is("on")).and_then(|k| head.get(k + 1)).map(|p| p.text.clone());
                let captures: Vec<String> = at.map(|k| split_top(&head[k + 1..], ",").iter().map(|p| render(p)).collect()).unwrap_or_default();
                if at.is_some() && (captures.is_empty() || captures.iter().any(|c| c.is_empty() || c.contains(' '))) {
                    return Err(Error::at(t.line, format!("`{} {} .. captures A, B {{ .. }}` names the anchors it uses", t.text, tokens[i + 1].text)));
                }
                emitted.works.push(Work { name: tokens[i + 1].text.clone(), task: t.is("task"), pool, captures, line: t.line });
                rest.push(t.clone());
                rest.push(tokens[i + 1].clone());
                rest.extend(head[..at.unwrap_or(head.len())].iter().cloned());
                i = open;
                continue;
            }
        }
        depth += deeper(t);
        rest.push(t.clone());
        i += 1;
    }
    // Names and expressions.
    let mut seen = std::collections::BTreeSet::new();
    for (name, line) in emitted.cells.iter().map(|c| (&c.name, c.line)).chain(emitted.anchors.iter().map(|a| (&a.name, a.line))).chain(emitted.stops.iter().map(|s| (&s.name, s.line))) {
        if !seen.insert(name.clone()) {
            return Err(Error::at(line, format!("`{name}` names two cells, anchors or stops")));
        }
    }
    let mut used_params = std::collections::BTreeSet::new();
    let snapshot = emitted.clone();
    for cell in &mut emitted.cells {
        cell.settle(&params)?;
        let mut names = Vec::new();
        for v in &cell.vars {
            v.init.names(&mut names);
        }
        for t in &cell.transitions {
            if let Some(g) = &t.guard {
                g.names(&mut names);
            }
            body_names(&t.body, &mut names);
        }
        for w in &cell.waits {
            w.pred.names(&mut names);
        }
        for b in &cell.budgets {
            b.bound.names(&mut names);
        }
        used_params.extend(names.into_iter().filter(|n| params.iter().any(|p| p.0 == *n)));
    }
    for cell in &emitted.cells {
        if cell.guarded.is_none() && !cell.waits.is_empty() && cell.words > 1 {
            return Err(Error::at(cell.line, format!("cell `{}` has a `wait`, and an atomic cell has a condition variable only when its vars fit in 64 bits", cell.name)));
        }
        for w in &cell.waits {
            for u in &w.unless {
                if emitted.stops.iter().all(|s| s.name != *u) {
                    return Err(Error::at(w.line, format!("wait `{}.{}` is `unless {u}`, and there is no `stop {u};`", cell.name, w.name)));
                }
                if w.args.iter().any(|a| a.name == *u) {
                    return Err(Error::at(w.line, format!("wait `{}.{}`: the argument `{u}` has the name of a stop", cell.name, w.name)));
                }
            }
            if w.unless.len() != w.unless.iter().collect::<std::collections::BTreeSet<_>>().len() {
                return Err(Error::at(w.line, format!("wait `{}.{}` names a stop twice", cell.name, w.name)));
            }
        }
        for w in &cell.waits {
            let param = |n: &str| params.iter().find(|p| p.0 == n).and_then(|p| Ty::read(&p.1));
            let of = |n: &str| cell.var(n).map(|v| v.ty).or_else(|| w.args.iter().find(|a| a.name == n).map(|a| a.ty)).or_else(|| param(n));
            let other = |c: &str, v: &str| snapshot.cell(c).filter(|o| o.guarded.is_none()).and_then(|o| o.vars.iter().find(|x| x.name == v)).map(|x| x.ty);
            if w.pred.ty(w.line, &of, &other)? != Ty::Bool {
                return Err(Error::at(w.line, format!("wait `{}.{}`: its `until` is a `bool`", cell.name, w.name)));
            }
        }
    }
    emitted.params = params.iter().filter(|p| used_params.contains(&p.0)).cloned().collect();
    // The budgets' names (what a counted effect's calls take first is written by `count_effects`).
    let mut budgets = std::collections::BTreeSet::new();
    for cell in &emitted.cells {
        for b in &cell.budgets {
            if !budgets.insert(b.name.clone()) {
                return Err(Error::at(b.line, format!("`{}` names two budgets", b.name)));
            }
        }
    }
    for w in &emitted.works {
        for a in &w.captures {
            if !emitted.anchors.iter().any(|x| x.name == *a) {
                return Err(Error::at(w.line, format!("`{}` captures `{a}`, and there is no `anchor {a};`", w.name)));
            }
        }
    }
    let writer = Writer { emitted: &emitted, fresh: std::cell::Cell::new(0), refusable: Default::default() };
    let mut out = writer.rewrite(&rest)?;
    let line = emitted.cells.first().map(|c| c.line).or(emitted.anchors.first().map(|a| a.line)).or(emitted.stops.first().map(|s| s.line)).unwrap_or(1);
    let mut items = String::new();
    for cell in &emitted.cells {
        let init = |v: &Var| v.init.danger(&|n: &str| n.to_string(), &|_, _| String::new());
        let words: Vec<String> = (0..cell.words).map(|k| encode(cell, k, &init)).collect();
        if cell.words == 1 {
            items.push_str(&format!("shared __cell_{}: u64 = {}; ", cell.name, words[0]));
        } else {
            items.push_str(&format!("shared __cell_{}: [u64; {}] = [{}]; ", cell.name, cell.words, words.join(", ")));
        }
        if cell.guarded.is_none() {
            // A notify is a host statement, which takes `__host` (level 0): the lock it is under is above it.
            let level = if cell.has_condvar() { 1 } else { 0 };
            items.push_str(&format!("shared __cell_{}_lock: Mutex<bool> level {level} = false; ", cell.name));
        }
        if cell.has_condvar() {
            items.push_str(&format!("condvar {}; ", cell.name));
        }
    }
    for cell in &emitted.cells {
        for b in &cell.budgets {
            let name = |n: &str| cell.var(n).map_or(n.to_string(), |v| read(cell, v, true));
            let counter = read(cell, cell.var(&b.counter).expect("checked"), true);
            items.push_str(&format!("invariant {}: {counter} {} {}; ", b.name, b.op(), b.bound.danger(&name, &|_, _| String::new())));
        }
    }
    for (c, t) in writer.refusable.borrow().iter() {
        items.push_str(&format!("aux __rf_{c}_{t}: bool = false; invariant {c}_{t}_refused: !__rf_{c}_{t}; "));
    }
    for a in &emitted.anchors {
        items.push_str(&format!("shared __anchor_{}: bool = false; ", a.name));
    }
    for s in &emitted.stops {
        items.push_str(&format!("shared __stop_{}: bool = false; ", s.name));
    }
    for w in &emitted.works {
        for a in &w.captures {
            if w.task {
                items.push_str(&format!("invariant {}_within_{a}: !__anchor_{a} || (!{}.active() && !{}.running()); ", w.name, w.name, w.name));
            } else {
                let p = w.pool.as_deref().unwrap_or("?");
                items.push_str(&format!("invariant {}_within_{a}: !__anchor_{a} || ({p}.queued() == 0 && {p}.busy() == 0); ", w.name));
            }
        }
    }
    out.extend(toks(&items, line));
    Ok((out, emitted))
}

/// `transition T() counts E` of a cell `C`: each call of the effect `E` in a proc, task, job or callback, a
/// statement `E(..);` or `let x: T = E(..);`, becomes `C.T(); E(..);`. Before the effects are lowered, so that
/// what the call takes first is the cell's transition as `expand` writes it.
pub fn count_effects(tokens: Vec<Token>) -> Result<Vec<Token>> {
    if !tokens.iter().any(|t| t.is("counts")) {
        return Ok(tokens);
    }
    let mut effects: Vec<String> = Vec::new();
    // The effect, the cell and the transition that counts it.
    let mut counted: Vec<(String, String, String, u32)> = Vec::new();
    let mut depth = 0i32;
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if depth == 0 && is_item_start(&tokens, i) {
            if t.is("effect") {
                if let Some(n) = tokens.get(i + 1).filter(|n| n.is_ident()) {
                    effects.push(n.text.clone());
                }
            }
            if t.is("cell") && tokens.get(i + 1).is_some_and(Token::is_ident) {
                let cell = tokens[i + 1].text.clone();
                if let Some(close) = next_at_depth(&tokens, i + 2, &["{"]).and_then(|o| close_of(&tokens, o)) {
                    for k in i + 2..close {
                        if tokens[k].is("transition") && tokens.get(k + 1).is_some_and(Token::is_ident) && tokens.get(k + 2).is_some_and(|o| o.is("(")) {
                            let after = close_of(&tokens, k + 2).map_or(k, |c| c + 1);
                            if tokens.get(after).is_some_and(|c| c.is("counts")) {
                                if let Some(e) = tokens.get(after + 1).filter(|e| e.is_ident()) {
                                    counted.push((e.text.clone(), cell.clone(), tokens[k + 1].text.clone(), tokens[k].line));
                                }
                            }
                        }
                    }
                    i = close + 1;
                    continue;
                }
            }
        }
        depth += deeper(t);
        i += 1;
    }
    for (k, (e, c, tn, line)) in counted.iter().enumerate() {
        if !effects.contains(e) {
            return Err(Error::at(*line, format!("transition `{c}.{tn}` counts `{e}`, and there is no `effect {e}(..)`")));
        }
        if let Some((_, c2, t2, _)) = counted[..k].iter().find(|x| x.0 == *e) {
            return Err(Error::at(*line, format!("transition `{c}.{tn}` counts `{e}`, and so does `{c2}.{t2}`: one transition counts an effect")));
        }
    }
    let mut out: Tokens = Vec::new();
    let mut place = Place::Other;
    depth = 0;
    for (i, t) in tokens.iter().enumerate() {
        if depth == 0 && is_item_start(&tokens, i) {
            if let Some(p) = place_of(&t.text) {
                place = p;
            }
        }
        let call = place == Place::Code && t.is_ident() && tokens.get(i + 1).is_some_and(|o| o.is("(")) && (i == 0 || !tokens[i - 1].is("."));
        if let Some((e, c, tn, _)) = counted.iter().find(|x| call && x.0 == t.text) {
            let line = t.line;
            let shape = || Error::at(line, format!("effect `{e}` is counted by `{c}.{tn}`: call it as a statement, `{e}(..);` or `let x: T = {e}(..);`"));
            let close = close_of(&tokens, i + 1).ok_or_else(shape)?;
            if !tokens.get(close + 1).is_some_and(|s| s.is(";")) {
                return Err(shape());
            }
            let at = if is_stmt_start(&tokens, i) { Some(out.len()) } else { let_start(&out) };
            let Some(at) = at else { return Err(shape()) };
            out.splice(at..at, toks(&format!("{c}.{tn}();"), line));
        }
        depth += deeper(t);
        out.push(t.clone());
    }
    Ok(out)
}

fn body_names(stmts: &[Stmt], out: &mut Vec<String>) {
    for s in stmts {
        match s {
            Stmt::Assign(_, e) => e.names(out),
            Stmt::If(c, a, b) => {
                c.names(out);
                body_names(a, out);
                body_names(b, out);
            }
        }
    }
}

impl Writer<'_> {
    fn rewrite(&self, tokens: &[Token]) -> Result<Tokens> {
        let mut out = Vec::new();
        let mut depth = 0i32;
        let mut place = Place::Other;
        // The `lock G = M { .. }` blocks around: the mutex and where its block closes.
        let mut locks: Vec<(String, usize)> = Vec::new();
        let mut i = 0;
        while i < tokens.len() {
            let t = &tokens[i];
            let line = t.line;
            locks.retain(|(_, close)| *close > i);
            if depth == 0 && is_item_start(tokens, i) {
                if let Some(p) = place_of(&t.text) {
                    place = p;
                }
            }
            let start = is_stmt_start(tokens, i);
            if start && t.is("lock") && tokens.get(i + 1).is_some_and(Token::is_ident) && tokens.get(i + 2).is_some_and(|e| e.is("=")) {
                if let (Some(m), Some(open)) = (tokens.get(i + 3).filter(|m| m.is_ident()), next_at_depth(tokens, i + 3, &["{"])) {
                    if let Some(close) = close_of(tokens, open) {
                        locks.push((m.text.clone(), close));
                    }
                }
            }
            // `release A;`
            if start && t.is("release") && tokens.get(i + 2).is_some_and(|s| s.is(";")) {
                if let Some(a) = tokens.get(i + 1).filter(|a| self.emitted.anchors.iter().any(|x| x.name == a.text)) {
                    out.extend(toks(&format!("store __anchor_{} = true;", a.text), line));
                    i += 3;
                    continue;
                }
            }
            // `A.released()`
            if t.is_ident() && self.emitted.anchors.iter().any(|a| a.name == t.text) && tokens.get(i + 1).is_some_and(|d| d.is(".")) && (i == 0 || !tokens[i - 1].is(".")) {
                if tokens.get(i + 2).is_some_and(|r| r.is("released")) && tokens.get(i + 3).is_some_and(|o| o.is("(")) && tokens.get(i + 4).is_some_and(|c| c.is(")")) {
                    let code = if place == Place::Claim { format!("__anchor_{}", t.text) } else { format!("(load __anchor_{})", t.text) };
                    out.extend(toks(&code, line));
                    i += 5;
                    continue;
                }
                return Err(Error::at(line, format!("an anchor has `{}.released()` and nothing else", t.text)));
            }
            // `S.stop();` and `S.stopped()`
            if t.is_ident() && self.emitted.stop(&t.text).is_some() && tokens.get(i + 1).is_some_and(|d| d.is(".")) && (i == 0 || !tokens[i - 1].is(".")) {
                let called = |m: &str| tokens.get(i + 2).is_some_and(|r| r.is(m)) && tokens.get(i + 3).is_some_and(|o| o.is("(")) && tokens.get(i + 4).is_some_and(|c| c.is(")"));
                if called("stopped") {
                    let code = if place == Place::Claim { format!("__stop_{}", t.text) } else { format!("(load __stop_{})", t.text) };
                    out.extend(toks(&code, line));
                    i += 5;
                    continue;
                }
                if called("stop") && place == Place::Code && start && tokens.get(i + 5).is_some_and(|s| s.is(";")) {
                    out.extend(toks(&self.stop(&t.text, &locks, i, line)?, line));
                    i += 6;
                    continue;
                }
                return Err(Error::at(line, format!("a stop has `{}.stop();`, a statement of a proc, a task, a job or a callback, and `{}.stopped()`", t.text, t.text)));
            }
            let cell = (t.is_ident() && tokens.get(i + 1).is_some_and(|d| d.is(".")) && (i == 0 || !tokens[i - 1].is(".")))
                .then(|| self.emitted.cell(&t.text))
                .flatten();
            let Some(cell) = cell else {
                depth += deeper(t);
                out.push(t.clone());
                i += 1;
                continue;
            };
            let Some(member) = tokens.get(i + 2).filter(|m| m.is_ident()).map(|m| m.text.clone()) else {
                return Err(Error::at(line, format!("`{}.` names a var, a transition or a wait of the cell", cell.name)));
            };
            // `CELL.sleeping(P)`, `CELL.timed(P)`, `CELL.waiters()` in a claim: the cell's condition variable's.
            if place == Place::Claim && cell.has_condvar() && ["sleeping", "timed", "waiters"].contains(&member.as_str()) && tokens.get(i + 3).is_some_and(|o| o.is("(")) {
                out.extend(tokens[i..i + 3].iter().cloned());
                i += 3;
                continue;
            }
            let under_guard = || cell.guarded.as_ref().is_none_or(|m| locks.iter().any(|(l, _)| l == m));
            let need_guard = |what: &str| -> Result<()> {
                if under_guard() {
                    Ok(())
                } else {
                    Err(Error::at(line, format!("{what} of cell `{}` is outside a `lock .. = {} {{ .. }}` block: the cell is guarded by `{}`, so take it in one", cell.name, cell.guarded.as_deref().unwrap_or(""), cell.guarded.as_deref().unwrap_or(""))))
                }
            };
            // A var, read.
            if !tokens.get(i + 3).is_some_and(|o| o.is("(")) {
                let Some(v) = cell.var(&member) else { return Err(Error::at(line, format!("cell `{}` has no var `{member}`", cell.name))) };
                let after = tokens.get(i + 3);
                let written = after.is_some_and(|a| a.kind == Kind::Punct && (a.is("=") || (a.text.ends_with('=') && !matches!(a.text.as_str(), "==" | "!=" | "<=" | ">="))));
                let before = i.checked_sub(1).map(|b| &tokens[b]).filter(|b| ["store", "fetch", "swap", "cas", "cas_weak", "load", "&", "mut"].iter().any(|w| b.is(w)));
                if written || before.is_some() {
                    return Err(Error::at(line, format!("`{}.{member}` is written only by the transitions of cell `{}`, and read as `{}.{member}`", cell.name, cell.name, cell.name)));
                }
                match place {
                    Place::Claim => out.extend(toks(&read(cell, v, true), line)),
                    Place::Code => {
                        need_guard(&format!("a read of `{}.{member}`", cell.name))?;
                        out.extend(toks(&read(cell, v, false), line));
                    }
                    Place::Other => return Err(Error::at(line, format!("`{}.{member}` is read in a proc, a task, a job, a callback or a claim", cell.name))),
                }
                i += 3;
                continue;
            }
            if place != Place::Code {
                return Err(Error::at(line, format!("`{}.{member}(..)` is a statement of a proc, a task, a job or a callback", cell.name)));
            }
            let (actual, after) = actuals(tokens, i + 3, line)?;
            // `let NAME[: bool] = CELL.try_T(..);` and `let NAME[: bool] = CELL.wait_W(..) for D;`
            let binding = out_binding(&out);
            let bound = binding.is_some();
            if let Some(tn) = member.strip_prefix("try_").filter(|n| cell.transition(n).is_some()) {
                let Some((name, keep)) = binding else { return Err(Error::at(line, format!("`{}.{member}(..)` is a `bool`: `let ok: bool = {}.{member}(..);`", cell.name, cell.name))) };
                if !tokens.get(after).is_some_and(|s| s.is(";")) {
                    return Err(Error::at(line, format!("`let {name} = {}.{member}(..);` ends there", cell.name)));
                }
                need_guard(&format!("transition `{member}`"))?;
                out.truncate(keep);
                let code = self.transition(cell, cell.transition(tn).expect("found"), &actual, Some(&name), line)?;
                out.extend(toks(&format!("let mut {name}: bool = false; {code}"), line));
                i = after + 1;
                continue;
            }
            if let Some(wn) = member.strip_prefix("wait_").filter(|n| cell.wait(n).is_some()) {
                let w = cell.wait(wn).expect("found");
                let end = next_at_depth(tokens, after, &[";"]).ok_or_else(|| Error::at(line, "a wait ends with `;`"))?;
                let timeout = match &tokens[after..end] {
                    [] => w.timeout.clone(),
                    [f, d @ ..] if f.is("for") && !d.is_empty() => Some(d.to_vec()),
                    _ => return Err(Error::at(line, format!("the statement is `{}.{member}(..);` or `let woke: bool = {}.{member}(..) for D;`", cell.name, cell.name))),
                };
                let innermost = locks.iter().filter(|(_, c)| *c > i).min_by_key(|(_, c)| *c).map(|(m, _)| m.clone());
                if cell.guarded.is_some() && innermost.as_deref() != cell.guarded.as_deref() {
                    return Err(Error::at(line, format!("wait `{}.{wn}` is a statement of a `lock .. = {} {{ .. }}` block, which it releases while it waits", cell.name, cell.guarded.as_deref().unwrap_or(""))));
                }
                if !w.unless.is_empty() && !bound {
                    return Err(Error::at(
                        line,
                        format!("wait `{}.{wn}` ends when `{}` stops, too: its outcome is a `bool` the code must handle, `let ok: bool = {}.{member}(..);` (false: stopped{})", cell.name, w.unless.join("` or `"), cell.name, if timeout.is_some() { " or timed out" } else { "" }),
                    ));
                }
                if bound && timeout.is_none() && w.unless.is_empty() {
                    return Err(Error::at(line, format!("wait `{}.{wn}` with no timeout ends when its predicate holds: write it as a statement, or give it `for D`", cell.name)));
                }
                if !bound && !start {
                    return Err(Error::at(line, format!("wait `{}.{wn}` is a statement", cell.name)));
                }
                let pred = self.predicate(cell, w, &actual, line)?;
                let timeout = timeout.map(|d| format!(" for ({})", render(&d))).unwrap_or_default();
                let mut until = pred.clone();
                for u in &w.unless {
                    until = format!("({until}) || (load __stop_{u})");
                }
                // A stoppable wait's `bool` is its predicate when it ends, not the condition it waits for.
                let result = match (&binding, w.unless.is_empty()) {
                    (Some((ok, _)), false) => format!(" {ok} = {pred};"),
                    _ => String::new(),
                };
                let mut code = format!("wait {} until {until}{timeout};{result}", cell.name);
                if cell.guarded.is_none() {
                    // An atomic cell's wait releases the cell's own leaf lock, which its notifying transitions take.
                    let n = self.fresh();
                    let head = match &binding {
                        Some((ok, keep)) => {
                            out.truncate(*keep);
                            format!("let {ok}: bool = ")
                        }
                        None => String::new(),
                    };
                    code = format!("lock __cw{n} = __cell_{}_lock {{ {head}{code} }}", cell.name);
                }
                out.extend(toks(&code, line));
                i = end + 1;
                continue;
            }
            if let Some(tr) = cell.transition(&member) {
                if !start || !tokens.get(after).is_some_and(|s| s.is(";")) {
                    return Err(Error::at(line, format!("`{}.{member}(..);` is a statement: `let ok: bool = {}.try_{member}(..);` says whether it was taken", cell.name, cell.name)));
                }
                need_guard(&format!("transition `{member}`"))?;
                out.extend(toks(&self.transition(cell, tr, &actual, None, line)?, line));
                i = after + 1;
                continue;
            }
            return Err(Error::at(line, format!("cell `{}` has no transition `{member}`, `try_` of one, or `wait_` of a wait", cell.name)));
        }
        Ok(out)
    }
}

/// When the tokens written end with `let [mut] NAME [: T] =` at a statement's start: where that `let` begins.
fn let_start(out: &[Token]) -> Option<usize> {
    if !out.last().is_some_and(|e| e.is("=")) {
        return None;
    }
    let from = out.len().saturating_sub(8);
    (from..out.len()).rev().take_while(|&k| !matches!(out[k].text.as_str(), ";" | "{" | "}")).find(|&k| out[k].is("let") && is_stmt_start(out, k))
}

/// When the tokens written end with `let [mut] NAME [: bool] =` at a statement's start: the name,
/// and where that `let` begins.
fn out_binding(out: &[Token]) -> Option<(String, usize)> {
    let eq = out.len().checked_sub(1).filter(|&k| out[k].is("="))?;
    let mut k = eq;
    let mut ty = false;
    if k >= 2 && out[k - 1].is("bool") && out[k - 2].is(":") {
        k -= 2;
        ty = true;
    }
    let name = out.get(k.checked_sub(1)?).filter(|n| n.is_ident())?.text.clone();
    let mut at = k - 1;
    if at >= 1 && out[at - 1].is("mut") {
        at -= 1;
    }
    let _ = ty;
    (at >= 1 && out[at - 1].is("let") && is_stmt_start(out, at - 1)).then(|| (name, at - 1))
}
