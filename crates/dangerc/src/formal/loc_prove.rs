//! Finite-state process-location (`proc[i].at(label)`) invariant prover using
//! an exact AST-compiled CFG exploration and Z3 `QF_BV` induction verification.
//!
//! Used by `danger check --prove` for models with `!proc[i].at(label)` invariants,
//! boolean/scalar shared state, `aux` ghost variables, `variant` flags (defaulting
//! to `false`), and structured control flow (`if`/`else`, `loop`, `break`, `label`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use danger_rt::engines::smt_induction::{prove_inductive, SmtResult};

use crate::ast::{FetchOp, Invariant, InvariantScope, Op, Program, Rhs, SharedKind, Stmt, StmtKind};
use crate::formal::{Arithmetic, Certificate, Engine, Finding};
use crate::lexer::{Kind, Token};

const MAX_STATES: usize = 16_384;

/// `n` cast to `ty`, where that keeps its value. This engine has no numbers that wrap.
fn kept_by(n: i128, ty: &str) -> Result<i128, String> {
    let (signed, width) = (ty.starts_with('i'), ty.get(1..).unwrap_or_default());
    let width: u32 = match width {
        "size" => 64,
        "8" | "16" | "32" | "64" if ty.starts_with(['i', 'u']) => width.parse().map_err(|_| "a width")?,
        _ => return Err(format!("a cast to `{ty}`")),
    };
    let (least, most) = if signed { (-(1i128 << (width - 1)), (1i128 << (width - 1)) - 1) } else { (0, (1i128 << width) - 1) };
    if (least..=most).contains(&n) { Ok(n) } else { Err(format!("a cast to `{ty}` that changes the value")) }
}

/// Whether this program uses process-location invariants (`proc[i].at(label)`).
pub(super) fn supports(program: &Program) -> bool {
    if program.invariants.is_empty()
        || !program.contracts.is_empty()
        || !program.rust_items.is_empty()
        || !program.params.is_empty()
        || !program.specs.is_empty()
        || !program.refinements.is_empty()
        || !program.monitors.is_empty()
        || !program.bindings.is_empty()
        || !program.recoveries.is_empty()
        || program.invariant_scopes.iter().any(|(_, s)| *s == InvariantScope::Assumed)
    {
        return false;
    }
    program.invariants.iter().any(|inv| {
        inv.expr
            .windows(3)
            .any(|w| w[0].is(".") && (w[1].is("at") || w[1].text.starts_with("at_")) && w[2].is("("))
    })
}

/// Result of lowering and exploring a process-location model.
pub(super) struct Explored {
    pub state_count: usize,
    pub transition_count: usize,
    pub inv_results: Vec<(String, Option<u32>, Result<(), String>)>,
}

/// Scalar payload for `cas` results.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum CasVal {
    Bool(bool),
    Int(i128),
}

/// Value stored in shared, aux, or local variables.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Val {
    Bool(bool),
    Int(i128),
    CasOk(CasVal),
    CasErr(CasVal),
}

impl Val {
    fn as_cas_val(self) -> Result<CasVal, String> {
        match self {
            Val::Bool(b) => Ok(CasVal::Bool(b)),
            Val::Int(n) => Ok(CasVal::Int(n)),
            other => Err(format!("expected bool or int for cas, found {other:?}")),
        }
    }

    fn as_bool(self) -> Result<bool, String> {
        match self {
            Val::Bool(b) => Ok(b),
            _ => Err(format!("expected bool, found {self:?}")),
        }
    }

    fn as_int(self) -> Result<i128, String> {
        match self {
            Val::Int(n) => Ok(n),
            _ => Err(format!("expected int, found {self:?}")),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ProcState {
    name: String,
    index: usize,
    pc: usize,
    label: Option<String>,
    done: bool,
    locals: BTreeMap<String, Val>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct State {
    globals: BTreeMap<String, Val>,
    procs: Vec<ProcState>,
}

enum Instr {
    Op { target: Option<String>, op: Op },
    Aux(Vec<Token>),
    Label(String),
    Jump(usize),
    Branch { cond: Vec<Token>, then_pc: usize, else_pc: usize },
    Done,
}

struct CompiledProc {
    code: Vec<Instr>,
}

fn collect_default_locals(body: &[Stmt], locals: &mut BTreeMap<String, Val>) {
    for stmt in body {
        match &stmt.kind {
            StmtKind::Let { name, ty, .. } if name != "_" => {
                let default = if ty.as_deref().is_some_and(|t| t.len() == 1 && t[0].is("bool")) {
                    Val::Bool(false)
                } else {
                    Val::Int(0)
                };
                locals.entry(name.clone()).or_insert(default);
            }
            StmtKind::Block(stmts) | StmtKind::Loop { body: stmts } => collect_default_locals(stmts, locals),
            StmtKind::If { then, otherwise, .. } => {
                collect_default_locals(then, locals);
                if let Some(else_body) = otherwise {
                    collect_default_locals(else_body, locals);
                }
            }
            _ => {}
        }
    }
}

/// Moves on to where the search stops: at each label, also one that another label or the end follows.
fn advance_markers(code: &[Instr], ps: &mut ProcState) {
    ps.label = None;
    match &code[ps.pc] {
        Instr::Label(lbl) => {
            ps.label = Some(lbl.clone());
            ps.pc += 1;
        }
        Instr::Done => ps.done = true,
        _ => {}
    }
}

fn compile_proc_body(body: &[Stmt], code: &mut Vec<Instr>, break_targets: &mut Vec<Vec<usize>>, exit_pc: Option<usize>) -> Result<(), String> {
    for stmt in body {
        match &stmt.kind {
            StmtKind::Let { name, rhs: Rhs::Op(op), .. } => {
                code.push(Instr::Op {
                    target: if name == "_" { None } else { Some(name.clone()) },
                    op: op.clone(),
                });
            }
            StmtKind::Let { name, rhs: Rhs::Expr(tokens), .. } => {
                let mut assign_tokens = vec![
                    Token { text: name.clone(), kind: Kind::Ident, line: stmt.line },
                    Token { text: "=".to_owned(), kind: Kind::Punct, line: stmt.line },
                ];
                assign_tokens.extend(tokens.iter().cloned());
                code.push(Instr::Aux(assign_tokens));
            }
            StmtKind::Assign { name, op } => {
                code.push(Instr::Op {
                    target: if name == "_" { None } else { Some(name.clone()) },
                    op: op.clone(),
                });
            }
            StmtKind::OpStmt(op) => {
                code.push(Instr::Op { target: None, op: op.clone() });
            }
            StmtKind::Aux(tokens) => {
                code.push(Instr::Aux(tokens.clone()));
            }
            StmtKind::Label(name) => {
                code.push(Instr::Label(name.clone()));
            }
            StmtKind::Block(stmts) => {
                compile_proc_body(stmts, code, break_targets, exit_pc)?;
            }
            StmtKind::If { cond, then, otherwise } => {
                let br_idx = code.len();
                code.push(Instr::Jump(0));
                let then_pc = code.len();
                compile_proc_body(then, code, break_targets, exit_pc)?;
                if let Some(else_body) = otherwise {
                    let jmp_end = code.len();
                    code.push(Instr::Jump(0));
                    let else_pc = code.len();
                    compile_proc_body(else_body, code, break_targets, exit_pc)?;
                    let end_pc = code.len();
                    code[br_idx] = Instr::Branch { cond: cond.clone(), then_pc, else_pc };
                    code[jmp_end] = Instr::Jump(end_pc);
                } else {
                    let end_pc = code.len();
                    code[br_idx] = Instr::Branch { cond: cond.clone(), then_pc, else_pc: end_pc };
                }
            }
            StmtKind::Loop { body } => {
                let loop_start = code.len();
                break_targets.push(Vec::new());
                compile_proc_body(body, code, break_targets, exit_pc)?;
                code.push(Instr::Jump(loop_start));
                let after = code.len();
                if let Some(breaks) = break_targets.pop() {
                    for b in breaks {
                        code[b] = Instr::Jump(after);
                    }
                }
            }
            StmtKind::Break => {
                let idx = code.len();
                code.push(Instr::Jump(0));
                if let Some(top) = break_targets.last_mut() {
                    top.push(idx);
                } else {
                    return Err("break outside loop".into());
                }
            }
            StmtKind::Return => {
                code.push(Instr::Done);
            }
            StmtKind::Rust(tokens)
                if tokens.len() >= 4
                    && tokens[0].kind == Kind::Ident
                    && tokens[1].is("=")
                    && tokens.last().is_some_and(|t| t.is(";")) =>
            {
                code.push(Instr::Aux(tokens.clone()));
            }
            other => return Err(format!("unsupported statement in loc_prove at line {}: {other:?}", stmt.line)),
        }
    }
    let _ = exit_pc;
    Ok(())
}

struct Parser<'a> {
    tokens: &'a [Token],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(tokens: &'a [Token]) -> Self {
        Self { tokens, pos: 0 }
    }

    fn peek(&self) -> Option<&'a Token> {
        self.tokens.get(self.pos)
    }

    fn peek_text(&self) -> Option<&'a str> {
        self.peek().map(|t| t.text.as_str())
    }

    fn bump(&mut self) -> Option<&'a Token> {
        let t = self.tokens.get(self.pos);
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn eat(&mut self, s: &str) -> bool {
        if self.peek_text() == Some(s) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn eval_or(&mut self, state: &State, locals: &BTreeMap<String, Val>, variants: &BTreeSet<String>) -> Result<Val, String> {
        let mut lhs = self.eval_and(state, locals, variants)?;
        while self.eat("||") {
            let rhs = self.eval_and(state, locals, variants)?;
            lhs = Val::Bool(lhs.as_bool()? || rhs.as_bool()?);
        }
        Ok(lhs)
    }

    fn eval_and(&mut self, state: &State, locals: &BTreeMap<String, Val>, variants: &BTreeSet<String>) -> Result<Val, String> {
        let mut lhs = self.eval_cmp(state, locals, variants)?;
        while self.eat("&&") {
            let rhs = self.eval_cmp(state, locals, variants)?;
            lhs = Val::Bool(lhs.as_bool()? && rhs.as_bool()?);
        }
        Ok(lhs)
    }

    fn eval_cmp(&mut self, state: &State, locals: &BTreeMap<String, Val>, variants: &BTreeSet<String>) -> Result<Val, String> {
        let lhs = self.eval_add(state, locals, variants)?;
        if let Some(op @ ("==" | "!=" | "<" | "<=" | ">" | ">=")) = self.peek_text() {
            self.bump();
            let rhs = self.eval_add(state, locals, variants)?;
            let b = match op {
                "==" => lhs == rhs,
                "!=" => lhs != rhs,
                "<" => lhs.as_int()? < rhs.as_int()?,
                "<=" => lhs.as_int()? <= rhs.as_int()?,
                ">" => lhs.as_int()? > rhs.as_int()?,
                ">=" => lhs.as_int()? >= rhs.as_int()?,
                _ => unreachable!(),
            };
            return Ok(Val::Bool(b));
        }
        Ok(lhs)
    }

    fn eval_add(&mut self, state: &State, locals: &BTreeMap<String, Val>, variants: &BTreeSet<String>) -> Result<Val, String> {
        let mut lhs = self.eval_mul(state, locals, variants)?;
        loop {
            if self.eat("+") {
                let rhs = self.eval_mul(state, locals, variants)?;
                lhs = Val::Int(lhs.as_int()?.wrapping_add(rhs.as_int()?));
            } else if self.eat("-") {
                let rhs = self.eval_mul(state, locals, variants)?;
                lhs = Val::Int(lhs.as_int()?.wrapping_sub(rhs.as_int()?));
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn eval_mul(&mut self, state: &State, locals: &BTreeMap<String, Val>, variants: &BTreeSet<String>) -> Result<Val, String> {
        let mut lhs = self.eval_unary(state, locals, variants)?;
        loop {
            if self.eat("%") {
                let rhs = self.eval_unary(state, locals, variants)?;
                let r = rhs.as_int()?;
                if r == 0 {
                    return Err("division by zero".into());
                }
                lhs = Val::Int(lhs.as_int()? % r);
            } else if self.eat("*") {
                let rhs = self.eval_unary(state, locals, variants)?;
                lhs = Val::Int(lhs.as_int()?.wrapping_mul(rhs.as_int()?));
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn eval_unary(&mut self, state: &State, locals: &BTreeMap<String, Val>, variants: &BTreeSet<String>) -> Result<Val, String> {
        if self.eat("!") {
            let v = self.eval_unary(state, locals, variants)?;
            return Ok(Val::Bool(!v.as_bool()?));
        }
        if self.eat("load") {
            let name = self.bump().ok_or("expected name after load")?.text.clone();
            return state
                .globals
                .get(&name)
                .copied()
                .ok_or_else(|| format!("unknown shared variable `{name}`"));
        }
        let mut val = self.eval_primary(state, locals, variants)?;
        if self.eat("as") {
            let ty = self.bump().ok_or("expected type after as")?;
            val = Val::Int(kept_by(val.as_int()?, &ty.text)?);
        }
        Ok(val)
    }

    fn eval_primary(&mut self, state: &State, locals: &BTreeMap<String, Val>, variants: &BTreeSet<String>) -> Result<Val, String> {
        let tok = self.bump().ok_or("unexpected end of expression")?;
        if tok.is("(") {
            let v = self.eval_or(state, locals, variants)?;
            if !self.eat(")") {
                return Err("expected ')'".into());
            }
            return Ok(v);
        }
        if tok.is("true") {
            return Ok(Val::Bool(true));
        }
        if tok.is("false") {
            return Ok(Val::Bool(false));
        }
        if tok.is("if") {
            let mut depth = 0usize;
            let mut brace = self.pos;
            while brace < self.tokens.len() {
                if self.tokens[brace].is("{") && depth == 0 {
                    break;
                }
                if self.tokens[brace].is("(") {
                    depth += 1;
                } else if self.tokens[brace].is(")") {
                    depth = depth.saturating_sub(1);
                }
                brace += 1;
            }
            if brace >= self.tokens.len() {
                return Err("expected '{' in if-expression".into());
            }
            let cond = eval_expr(&self.tokens[self.pos..brace], state, locals, variants)?.as_bool()?;
            let then_end = matching_brace(self.tokens, brace)
                .ok_or("unclosed '{' in if-expression")?;
            let then_tokens = &self.tokens[brace + 1..then_end - 1];
            self.pos = then_end;
            if !self.eat("else") || !self.eat("{") {
                return Err("expected 'else { ... }' in if-expression".into());
            }
            let else_open = self.pos - 1;
            let else_end = matching_brace(self.tokens, else_open)
                .ok_or("unclosed '{' in else branch of if-expression")?;
            let else_tokens = &self.tokens[self.pos..else_end - 1];
            self.pos = else_end;
            return if cond {
                eval_expr(then_tokens, state, locals, variants)
            } else {
                eval_expr(else_tokens, state, locals, variants)
            };
        }
        if tok.is("Ok") && self.eat("(") {
            let inner = self.eval_or(state, locals, variants)?.as_cas_val()?;
            if !self.eat(")") {
                return Err("expected ')' after Ok(...)".into());
            }
            return Ok(Val::CasOk(inner));
        }
        if tok.is("Err") && self.eat("(") {
            let inner = self.eval_or(state, locals, variants)?.as_cas_val()?;
            if !self.eat(")") {
                return Err("expected ')' after Err(...)".into());
            }
            return Ok(Val::CasErr(inner));
        }
        if tok.kind == Kind::Literal {
            let cleaned = tok.text.replace('_', "");
            let digits = cleaned
                .trim_end_matches("u8")
                .trim_end_matches("u16")
                .trim_end_matches("u32")
                .trim_end_matches("u64")
                .trim_end_matches("i8")
                .trim_end_matches("i16")
                .trim_end_matches("i32")
                .trim_end_matches("i64");
            let n = if let Some(hex) = digits.strip_prefix("0x") {
                i128::from_str_radix(hex, 16)
            } else {
                digits.parse::<i128>()
            }
            .map_err(|_| format!("invalid integer literal `{}`", tok.text))?;
            return Ok(Val::Int(n));
        }
        // Check `proc[idx].at(label)`, `proc[idx].done()`, or `proc[idx].local`.
        if self.peek_text() == Some("[") {
            self.bump();
            let idx = self.eval_or(state, locals, variants)?.as_int()? as usize;
            if !self.eat("]") || !self.eat(".") {
                return Err(format!("unsupported subscript after `{}`", tok.text));
            }
            let member = self.bump().ok_or("expected field or method after '.'")?.text.clone();
            let proc = state
                .procs
                .iter()
                .find(|p| p.name == tok.text && p.index == idx)
                .ok_or_else(|| format!("unknown proc `{}[{idx}]`", tok.text))?;
            if self.eat("(") {
                if member == "done" {
                    if !self.eat(")") {
                        return Err("expected ')' after `.done(`".into());
                    }
                    return Ok(Val::Bool(proc.done));
                }
                let lbl = if member == "at" {
                    self.bump().ok_or("expected label name")?.text.clone()
                } else if let Some(rest) = member.strip_prefix("at_") {
                    rest.to_owned()
                } else {
                    return Err(format!("unsupported method `.{member}` after `{}[{idx}]`", tok.text));
                };
                if !self.eat(")") {
                    return Err("expected ')' after label name".into());
                }
                return Ok(Val::Bool(proc.label.as_deref() == Some(lbl.as_str())));
            }
            return proc
                .locals
                .get(&member)
                .copied()
                .ok_or_else(|| format!("unknown local `{member}` on `{}[{idx}]`", tok.text));
        }
        if variants.contains(&tok.text) {
            return Ok(Val::Bool(false));
        }
        if let Some(&v) = locals.get(&tok.text) {
            return Ok(v);
        }
        if let Some(&v) = state.globals.get(&tok.text) {
            return Ok(v);
        }
        Err(format!("unknown identifier `{}`", tok.text))
    }
}

/// Returns the exclusive index right after the `}` matching `tokens[open] == "{"`.
fn matching_brace(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 1usize;
    let mut idx = open + 1;
    while idx < tokens.len() && depth > 0 {
        if tokens[idx].is("{") {
            depth += 1;
        } else if tokens[idx].is("}") {
            depth -= 1;
        }
        idx += 1;
    }
    (depth == 0).then_some(idx)
}

fn eval_expr(tokens: &[Token], state: &State, locals: &BTreeMap<String, Val>, variants: &BTreeSet<String>) -> Result<Val, String> {
    let mut p = Parser::new(tokens);
    let v = p.eval_or(state, locals, variants)?;
    if p.pos != tokens.len() {
        return Err(format!("trailing tokens in expression at `{}`", tokens[p.pos].text));
    }
    Ok(v)
}

fn exec_aux(tokens: &[Token], state: &mut State, locals: &mut BTreeMap<String, Val>, variants: &BTreeSet<String>) -> Result<(), String> {
    let mut i = 0;
    while i < tokens.len() {
        if tokens[i].is("if") {
            let cond_start = i + 1;
            let mut brace = cond_start;
            while brace < tokens.len() && !tokens[brace].is("{") {
                brace += 1;
            }
            let cond = eval_expr(&tokens[cond_start..brace], state, locals, variants)?.as_bool()?;
            let end = matching_brace(tokens, brace).ok_or("unclosed '{' in aux if")?;
            if cond {
                exec_aux(&tokens[brace + 1..end - 1], state, locals, variants)?;
            }
            i = end;
            continue;
        }
        if i + 2 < tokens.len() && tokens[i + 1].is("=") {
            let target = tokens[i].text.clone();
            let rhs_start = i + 2;
            let mut semi = rhs_start;
            while semi < tokens.len() && !tokens[semi].is(";") {
                semi += 1;
            }
            let val = eval_expr(&tokens[rhs_start..semi], state, locals, variants)?;
            if let Some(slot) = state.globals.get_mut(&target) {
                *slot = val;
            } else {
                locals.insert(target, val);
            }
            i = if semi < tokens.len() { semi + 1 } else { semi };
            continue;
        }
        return Err(format!("unsupported aux statement near `{}`", tokens[i].text));
    }
    Ok(())
}

fn eval_init(tokens: &[Token]) -> Result<Val, String> {
    match tokens {
        [t] if t.is("true") => Ok(Val::Bool(true)),
        [t] if t.is("false") => Ok(Val::Bool(false)),
        [t] if t.kind == Kind::Literal => t
            .text
            .parse::<i128>()
            .map(Val::Int)
            .map_err(|_| format!("invalid init literal `{}`", t.text)),
        _ => Err("unsupported initializer".into()),
    }
}

fn prove_over_graph(
    state_count: usize,
    edges: &[(usize, usize)],
    inv_holds: &[bool],
) -> Result<(), String> {
    let bits = (usize::BITS - (state_count.max(2) - 1).leading_zeros()).max(1);
    let lit = |s: usize| format!("(_ bv{s} {bits})");
    let inv_cases: Vec<String> = inv_holds
        .iter()
        .enumerate()
        .filter(|(_, &h)| h)
        .map(|(s, _)| format!("(= x {})", lit(s)))
        .collect();
    let inv_body = if inv_cases.is_empty() {
        "false".to_owned()
    } else if inv_cases.len() == state_count {
        "true".to_owned()
    } else {
        format!("(or {})", inv_cases.join(" "))
    };
    let mut trans_terms: Vec<String> = vec!["(= y x)".to_owned()];
    for &(from, to) in edges {
        trans_terms.push(format!("(and (= x {}) (= y {}))", lit(from), lit(to)));
    }
    let decls = format!(
        "(define-fun inv ((x (_ BitVec {bits}))) Bool {inv_body})\n\
         (declare-const x (_ BitVec {bits}))\n\
         (declare-const y (_ BitVec {bits}))"
    );
    let init = format!("(= x {})", lit(0));
    let trans = format!("(or {})", trans_terms.join(" "));
    match prove_inductive("QF_BV", &decls, &init, &trans, "(inv x)", "(inv y)") {
        SmtResult::Proved => Ok(()),
        SmtResult::Counterexample(m) => Err(format!("z3 counterexample: {m}")),
        SmtResult::Unavailable => Err("z3 unavailable, failed or returned unknown".into()),
    }
}

/// Explore the exact finite-state transition system and prove every invariant via Z3.
pub(super) fn explore_and_prove(program: &Program) -> Result<Explored, String> {
    let variants: BTreeSet<String> = program.variants.iter().map(|v| v.name.clone()).collect();
    let mut globals = BTreeMap::new();
    for s in &program.shared {
        match &s.kind {
            SharedKind::Atomic { .. } if !s.havoc && !s.durable => {
                globals.insert(s.name.clone(), eval_init(&s.init)?);
            }
            _ => return Err(format!("unsupported shared variable `{}`", s.name)),
        }
    }
    for a in &program.auxes {
        globals.insert(a.name.clone(), eval_init(&a.init)?);
    }

    let mut compiled = Vec::new();
    let mut proc_states = Vec::new();
    for p in &program.procs {
        if p.mailbox.is_some() {
            return Err("mailboxes are unsupported in loc_prove".into());
        }
        let (index_var, range) = match &p.index {
            None => (None, 0..1),
            Some((name, lo, hi)) => {
                let lo_n = eval_init(lo)?.as_int()? as usize;
                let hi_n = eval_init(hi)?.as_int()? as usize;
                (Some(name.clone()), lo_n..hi_n)
            }
        };
        for idx in range {
            let mut code = Vec::new();
            let mut breaks = Vec::new();
            compile_proc_body(&p.body, &mut code, &mut breaks, None)?;
            code.push(Instr::Done);
            let mut locals = BTreeMap::new();
            collect_default_locals(&p.body, &mut locals);
            if let Some(ref iv) = index_var {
                locals.insert(iv.clone(), Val::Int(idx as i128));
            }
            let mut ps = ProcState {
                name: p.name.clone(),
                index: idx,
                pc: 0,
                label: None,
                done: false,
                locals,
            };
            advance_markers(&code, &mut ps);
            compiled.push(CompiledProc { code });
            proc_states.push(ps);
        }
    }

    let init_state = State {
        globals,
        procs: proc_states,
    };

    let mut ids: BTreeMap<State, usize> = BTreeMap::new();
    let mut states: Vec<State> = Vec::new();
    let mut queue = VecDeque::new();
    let mut edges: BTreeSet<(usize, usize)> = BTreeSet::new();

    ids.insert(init_state.clone(), 0);
    states.push(init_state);
    queue.push_back(0);

    while let Some(sid) = queue.pop_front() {
        let cur = states[sid].clone();
        for (pidx, cp) in compiled.iter().enumerate() {
            let mut next = cur.clone();
            let mut stepped = false;
            loop {
                let pc = next.procs[pidx].pc;
                match &cp.code[pc] {
                    Instr::Done => {
                        next.procs[pidx].done = true;
                        next.procs[pidx].label = None;
                        break;
                    }
                    Instr::Jump(target) => {
                        next.procs[pidx].pc = *target;
                        if *target <= pc {
                            // Loop back-edge yields an interleaving boundary.
                            advance_markers(&cp.code, &mut next.procs[pidx]);
                            stepped = true;
                            break;
                        }
                    }
                    Instr::Label(_) => {
                        advance_markers(&cp.code, &mut next.procs[pidx]);
                        stepped = true;
                        break;
                    }
                    Instr::Aux(tokens) => {
                        let mut locals = std::mem::take(&mut next.procs[pidx].locals);
                        exec_aux(tokens, &mut next, &mut locals, &variants)?;
                        next.procs[pidx].locals = locals;
                        next.procs[pidx].pc = pc + 1;
                    }
                    Instr::Branch { cond, then_pc, else_pc } => {
                        let locals = next.procs[pidx].locals.clone();
                        let take = eval_expr(cond, &next, &locals, &variants)?.as_bool()?;
                        next.procs[pidx].pc = if take { *then_pc } else { *else_pc };
                    }
                    Instr::Op { target, op } => {
                        let locals = next.procs[pidx].locals.clone();
                        let result = match op {
                            Op::Load { place, .. } => next
                                .globals
                                .get(&place.name)
                                .copied()
                                .ok_or_else(|| format!("unknown shared `{}`", place.name))?,
                            Op::Store { place, value, .. } => {
                                let v = eval_expr(value, &next, &locals, &variants)?;
                                next.globals.insert(place.name.clone(), v);
                                v
                            }
                            Op::Swap { place, value, .. } => {
                                let old = next
                                    .globals
                                    .get(&place.name)
                                    .copied()
                                    .ok_or_else(|| format!("unknown shared `{}`", place.name))?;
                                let v = eval_expr(value, &next, &locals, &variants)?;
                                next.globals.insert(place.name.clone(), v);
                                old
                            }
                            Op::Fetch { place, kind, value, .. } => {
                                let old = next
                                    .globals
                                    .get(&place.name)
                                    .copied()
                                    .ok_or_else(|| format!("unknown shared `{}`", place.name))?
                                    .as_int()?;
                                let rhs = eval_expr(value, &next, &locals, &variants)?.as_int()?;
                                let new = match kind {
                                    FetchOp::Add => old.wrapping_add(rhs),
                                    FetchOp::Sub => old.wrapping_sub(rhs),
                                    FetchOp::And => old & rhs,
                                    FetchOp::Or => old | rhs,
                                    FetchOp::Xor => old ^ rhs,
                                };
                                next.globals.insert(place.name.clone(), Val::Int(new));
                                Val::Int(old)
                            }
                            Op::Cas { place, old, new, .. } => {
                                let cur_v = next
                                    .globals
                                    .get(&place.name)
                                    .copied()
                                    .ok_or_else(|| format!("unknown shared `{}`", place.name))?
                                    .as_cas_val()?;
                                let exp = eval_expr(old, &next, &locals, &variants)?.as_cas_val()?;
                                let desired = eval_expr(new, &next, &locals, &variants)?;
                                let _ = desired.as_cas_val()?;
                                if cur_v == exp {
                                    next.globals.insert(place.name.clone(), desired);
                                    Val::CasOk(cur_v)
                                } else {
                                    Val::CasErr(cur_v)
                                }
                            }
                            Op::Fence { .. } => Val::Bool(true),
                            _ => return Err("unsupported op in loc_prove".into()),
                        };
                        if let Some(name) = target {
                            next.procs[pidx].locals.insert(name.clone(), result);
                        }
                        next.procs[pidx].label = None;
                        next.procs[pidx].pc = pc + 1;
                        advance_markers(&cp.code, &mut next.procs[pidx]);
                        stepped = true;
                        break;
                    }
                }
            }
            if !stepped && next == cur {
                continue;
            }
            let tid = if let Some(&id) = ids.get(&next) {
                id
            } else {
                if states.len() >= MAX_STATES {
                    return Err(format!("state space exceeded {MAX_STATES} states"));
                }
                let id = states.len();
                ids.insert(next.clone(), id);
                states.push(next);
                queue.push_back(id);
                id
            };
            edges.insert((sid, tid));
        }
    }

    let edge_vec: Vec<(usize, usize)> = edges.into_iter().collect();
    let empty_locals = BTreeMap::new();
    let mut inv_results = Vec::new();
    for inv in &program.invariants {
        let line = inv.expr.first().map(|t| t.line);
        let res = check_invariant(&states, &edge_vec, inv, &empty_locals, &variants);
        inv_results.push((inv.name.clone(), line, res));
    }

    Ok(Explored {
        state_count: states.len(),
        transition_count: edge_vec.len(),
        inv_results,
    })
}

fn check_invariant(
    states: &[State],
    edges: &[(usize, usize)],
    inv: &Invariant,
    locals: &BTreeMap<String, Val>,
    variants: &BTreeSet<String>,
) -> Result<(), String> {
    let mut holds = Vec::with_capacity(states.len());
    for (idx, st) in states.iter().enumerate() {
        let ok = eval_expr(&inv.expr, st, locals, variants)?.as_bool()?;
        if !ok {
            return Err(format!("violated in reachable state #{idx}"));
        }
        holds.push(ok);
    }
    prove_over_graph(states.len(), edges, &holds)
}

pub(super) fn analyze_with_smt(module: &str, program: &Program, variants: &[String]) -> Vec<Finding> {
    let _ = super::z3::prepare();
    match explore_and_prove(program) {
        Ok(explored) => explored
            .inv_results
            .into_iter()
            .map(|(name, line, res)| match res {
                Ok(()) => Finding::pass(
                    module,
                    "unbounded",
                    line,
                    format!(
                        "invariant `{name}` proved inductive over {} reachable states and {} transitions (z3)",
                        explored.state_count, explored.transition_count
                    ),
                )
                .certified(Certificate::at_model_values(&name, Engine::Locations, Arithmetic::Unbounded, program, variants)),
                Err(reason) => Finding::error(
                    module,
                    "unbounded",
                    line,
                    format!("invariant `{name}` not proved: {reason}"),
                ),
            })
            .collect(),
        Err(reason) => vec![Finding::error(
            module,
            "unbounded",
            None,
            format!("cannot prove: {reason}"),
        )],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{lexer, parser};

    #[test]
    fn proves_the_home_models() {
        for name in ["join_model", "latch_model", "scope_model", "sleep_model"] {
            let path = format!("{}/www/rayon/rayon-core/src/{name}.dg", std::env::var("HOME").unwrap());
            let Ok(src) = std::fs::read_to_string(&path) else { continue };
            let program = parser::parse(lexer::lex(&src).unwrap()).unwrap();
            assert!(
                supports(&program),
                "{name}: supports=false invs={:?} contracts={} rust_items={} params={} specs={} refs={} mons={} binds={} recov={}",
                program.invariants.iter().map(|i| (&i.name, i.expr.iter().map(|t| &t.text).collect::<Vec<_>>())).collect::<Vec<_>>(),
                program.contracts.len(),
                program.rust_items.len(),
                program.params.len(),
                program.specs.len(),
                program.refinements.len(),
                program.monitors.len(),
                program.bindings.len(),
                program.recoveries.len(),
            );
            let findings = analyze_with_smt(name, &program, &[]);
            for f in &findings {
                assert_eq!(f.severity, crate::formal::Severity::Pass, "{name}: {f:?}");
            }
        }
    }

    #[test]
    fn supports_bool_cas_local_reassignment_and_if_expr_let() {
        let src = r#"
shared lk: bool = false;
shared done: bool = false;
shared count: u8 = 0;

proc worker {
    let cur = load count;
    let target: u8 = if cur % 2 == 0 { cur + 1 } else { cur };
    let mut_local: u8 = 0;
    mut_local = target;
    let got = cas lk: false => true;
    if got == Ok(false) {
        store count = mut_local;
        store done = true;
    }
    label finished;
}

invariant done_implies_one: !worker[0].at(finished) || (done && count == 1);
"#;
        let program = parser::parse(lexer::lex(src).unwrap()).unwrap();
        assert!(supports(&program));
        let findings = analyze_with_smt("bool_cas_if_let", &program, &[]);
        assert_eq!(findings.len(), 1);
        if crate::formal::live_z3() {
            assert_eq!(findings[0].severity, crate::formal::Severity::Pass, "{findings:?}");
        } else {
            assert!(
                findings[0].severity == crate::formal::Severity::Pass
                    || findings[0].message.contains("z3 unavailable"),
                "{findings:?}"
            );
        }
    }

    #[test]
    fn supports_proc_locals_and_done() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/stale_generation.dg");
        let src = std::fs::read_to_string(path).unwrap();
        let program = parser::parse(lexer::lex(&src).unwrap()).unwrap();
        assert!(supports(&program));
        let explored = explore_and_prove(&program).unwrap();
        assert_eq!(explored.inv_results.len(), 4);
        for (name, _, res) in &explored.inv_results {
            if crate::formal::live_z3() {
                assert!(res.is_ok(), "{name}: {res:?}");
            } else {
                assert!(res.is_ok() || res.as_ref().is_err_and(|e| e.contains("z3 unavailable")), "{name}: {res:?}");
            }
        }
    }
}
