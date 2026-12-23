//! Induction over arbitrary sequences of literal updates to one fixed-width atomic.
//!
//! Each proof uses the actual invariant, initializer and every possible writer.
//! Forgetting control flow admits extra steps. It can prevent induction, but cannot
//! remove an execution. See docs/formal-induction.md for the supported fragment.

use danger_rt::engines::smt_induction::{prove_inductive, SmtResult};
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{FetchOp, InvariantScope, Op, Program, Rhs, SharedKind, Stmt, StmtKind};
use crate::formal::Finding;
use crate::lexer::{Kind, Token};

pub(super) type Lowered<'a> = Result<Words<'a>, String>;

pub(super) fn analyze_with_smt(module: &str, program: &Program, lowered: Option<&Lowered<'_>>) -> Vec<Finding> {
    let Some(lowered) = lowered else {
        return program
            .invariants
            .iter()
            .map(|inv| {
                Finding::info(
                    module,
                    "unbounded",
                    inv.expr.first().map(|t| t.line),
                    format!("invariant `{}`: induction not requested", inv.name),
                )
            })
            .collect();
    };
    if program.invariants.is_empty() {
        return vec![Finding::error(module, "unbounded", None, "--prove requires a state invariant")];
    }

    let words = match lowered {
        Ok(words) => words,
        Err(reason) => {
            if super::loc_prove::supports(program) {
                return super::loc_prove::analyze_with_smt(module, program);
            }
            return vec![Finding::error(module, "unbounded", None, format!("cannot prove: {reason}"))];
        }
    };
    program
        .invariants
        .iter()
        .map(|inv| {
            let line = inv.expr.first().map(|t| t.line);
            let result = query(words, &inv.expr).and_then(Obligation::prove);
            match result {
                Ok(()) => Finding::pass(
                    module,
                    "unbounded",
                    line,
                    format!(
                        "invariant `{}` proved inductive under arbitrary sequences of atomic updates (z3)",
                        inv.name
                    ),
                ),
                Err(reason) => {
                    Finding::error(module, "unbounded", line, format!("invariant `{}` not proved: {reason}", inv.name))
                }
            }
        })
        .collect()
}

pub(super) type Words<'a> = BTreeMap<&'a str, Word<'a>>;

// The solver and AnTT use these same checked bit patterns and transitions.
// Neither emitted proof can contain raw source tokens.
pub(super) struct Word<'a> {
    pub prim: &'a str,
    pub bits: u32,
    pub init: u64,
    pub writes: Vec<Update>,
}

#[derive(Clone, Copy)]
pub(super) enum Update {
    Set(u64),
    Fetch(FetchOp, u64),
    Cas(u64, u64),
}

pub(super) struct Predicate<'a> {
    pub word: &'a Word<'a>,
    pub mask: Option<u64>,
    pub constant: u64,
    pub comparison: Comparison,
}

#[derive(Clone, Copy)]
pub(super) enum Comparison {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Word<'_> {
    // Only validated numbers reach SMT. In particular, signed comparisons and
    // the single representable minimum negative value use the declared width.
    fn literal(&self, tokens: &[Token]) -> Result<u64, String> {
        let invalid = || format!("expected an in-range integer literal of type `{}`", self.prim);
        let signed = self.prim.starts_with('i');
        let (negative, token) = match tokens {
            [t] => (false, t),
            [minus, t] if signed && minus.is("-") => (true, t),
            _ => return Err(invalid()),
        };
        let magnitude = u128::from(super::scalar::magnitude(self.prim, token).ok_or_else(invalid)?);
        let modulus = 1u128 << self.bits;
        let limit = if signed { modulus / 2 } else { modulus };
        if magnitude >= limit && !(negative && magnitude == limit) {
            return Err(invalid());
        }
        let value = if negative {
            (modulus - magnitude) % modulus
        } else {
            magnitude
        };
        Ok(value as u64)
    }

    fn record(&mut self, op: &Op) -> Result<(), String> {
        let update = match op {
            Op::Store { value, .. } | Op::Swap { value, .. } => Update::Set(self.literal(value)?),
            // Atomic fetch arithmetic wraps, including every successful checked
            // model step. Inductiveness does not prove overflow freedom.
            Op::Fetch { kind, value, .. } => Update::Fetch(*kind, self.literal(value)?),
            Op::Cas { old, new, .. } => Update::Cas(self.literal(old)?, self.literal(new)?),
            Op::Load { until: None, .. } => return Ok(()),
            _ => return Err("unsupported atomic operation".into()),
        };
        self.writes.push(update);
        Ok(())
    }
}

pub(super) fn lower_program(program: &Program) -> Lowered<'_> {
    let (_, infos) = crate::sema::analyze(program).map_err(|e| e.to_string())?;
    // Translation validation removes only the guarantees it has already proved.
    // A remaining contract can neither supply an assumption nor inherit a pass.
    if let Some(contract) = program.contracts.first() {
        return Err(format!("unproved or unsupported contract `{}`", contract.name));
    }
    if !program.rust_items.is_empty()
        || !program.auxes.is_empty()
        || !program.params.is_empty()
        || !program.variants.is_empty()
        || !program.transitions.is_empty()
        || !program.properties.is_empty()
        || !program.fairness.is_empty()
        || !program.specs.is_empty()
        || !program.refinements.is_empty()
        || !program.monitors.is_empty()
        || !program.bindings.is_empty()
        || !program.recoveries.is_empty()
        || program.models.iter().any(|m| !m.values.is_empty() || !m.constraints.is_empty())
        || program.invariant_scopes.iter().any(|(_, scope)| *scope == InvariantScope::Assumed)
    {
        return Err("only unconditional state invariants in a scalar atomic model are supported".into());
    }
    let mut names = BTreeSet::new();
    for inv in &program.invariants {
        if !names.insert(&inv.name) {
            return Err(format!("duplicate invariant `{}`", inv.name));
        }
    }

    let mut words = Words::new();
    for shared in &program.shared {
        let prim = match &shared.kind {
            SharedKind::Atomic { prim } if !shared.havoc && !shared.durable => prim.as_str(),
            _ => return Err(format!("unsupported shared state `{}`", shared.name)),
        };
        let bits = match prim {
            "i8" | "u8" => 8,
            "i16" | "u16" => 16,
            "i32" | "u32" => 32,
            "i64" | "u64" => 64,
            _ => return Err(format!("unsupported atomic type `{prim}`")),
        };
        let mut word = Word { prim, bits, init: 0, writes: Vec::new() };
        word.init = word.literal(&shared.init)?;
        words.insert(&shared.name, word);
    }
    for (proc, info) in program.procs.iter().zip(infos) {
        if let Some((name, lo, hi)) = &proc.index {
            let bound =
                |tokens: &[Token]| matches!(tokens, [t] if t.kind == Kind::Literal && t.text.parse::<usize>().is_ok());
            if words.contains_key(name.as_str()) || !bound(lo) || !bound(hi) {
                return Err(format!("unsupported index for proc `{}`", proc.name));
            }
        }
        if proc.mailbox.is_some() {
            return Err("mailboxes are unsupported".into());
        }
        lower_statements(&proc.body, &mut words, &info.real_locals)?;
    }
    Ok(words)
}

fn lower_statements(stmts: &[Stmt], words: &mut Words<'_>, locals: &BTreeSet<String>) -> Result<(), String> {
    for stmt in stmts {
        let op = match &stmt.kind {
            StmtKind::Loop { body } | StmtKind::Block(body) => {
                lower_statements(body, words, locals)?;
                continue;
            }
            StmtKind::Break | StmtKind::Continue | StmtKind::Return => continue,
            StmtKind::Assign { name, op } if locals.contains(name) => op,
            StmtKind::OpStmt(op) | StmtKind::Let { aux: false, ty: None, rhs: Rhs::Op(op), .. } => op,
            _ => return Err(format!("unsupported statement at line {}", stmt.line)),
        };
        if matches!(op, Op::Fence) {
            continue;
        }
        let place = op
            .place()
            .filter(|p| p.index.is_none())
            .ok_or_else(|| format!("expected a scalar atomic operation at line {}", stmt.line))?;
        let word = words.get_mut(place.name.as_str()).ok_or_else(|| format!("unknown word `{}`", place.name))?;
        word.record(op).map_err(|e| format!("line {}: {e}", stmt.line))?;
    }
    Ok(())
}

fn unparen(tokens: &[Token]) -> &[Token] {
    // Only remove parentheses around the entire expression. In (x) == (0)
    // the first closing parenthesis belongs to the left operand.
    if let [open, body @ .., close] = tokens {
        if open.is("(") && close.is(")") {
            let mut depth = 0;
            for token in body {
                if token.is("(") {
                    depth += 1;
                } else if token.is(")") {
                    if depth == 0 {
                        return tokens;
                    }
                    depth -= 1;
                }
            }
            if depth == 0 {
                return body;
            }
        }
    }
    tokens
}

// Use a single SMT definition for both occurrences of the predicate, so
// renaming a variable cannot accidentally change any other term.
struct Obligation {
    declarations: String,
    initial: String,
    transition: String,
}

impl Obligation {
    fn prove(self) -> Result<(), String> {
        match prove_inductive("QF_BV", &self.declarations, &self.initial, &self.transition, "(inv x)", "(inv y)") {
            SmtResult::Proved => Ok(()),
            SmtResult::Counterexample(model) if model.starts_with("base case failed:") => {
                Err("initial state violates the invariant (z3)".into())
            }
            SmtResult::Counterexample(_) => Err("an allowed update can break the invariant (z3 induction step)".into()),
            SmtResult::Unavailable => Err("z3 unavailable, failed or returned incomplete or unknown evidence".into()),
        }
    }
}

// Match the whole predicate. No source identifier or unchecked token is copied
// into the query. Other words, reads, and failed CAS operations stutter on x.
pub(super) fn predicate<'a>(words: &'a Words<'a>, predicate: &[Token]) -> Result<Predicate<'a>, String> {
    let unsupported = "expected a comparison between one atomic word (optionally masked) and a literal";
    let tokens = unparen(predicate);
    if tokens.iter().any(|t| t.is("&&") || t.is("||")) {
        return Err("compound predicates are unsupported by scalar induction".into());
    }
    let i = tokens
        .iter()
        .position(|t| matches!(t.text.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">="))
        .ok_or(unsupported)?;
    let lhs = unparen(&tokens[..i]);
    let rhs = unparen(&tokens[i + 1..]);
    let reversed = !lhs.first().is_some_and(Token::is_ident);
    let (term, constant) = if reversed { (rhs, lhs) } else { (lhs, rhs) };
    let (name, rest) = term.split_first().ok_or(unsupported)?;
    let word = words.get(name.text.as_str()).ok_or(unsupported)?;
    let mask = match rest {
        [] => None,
        [and, mask @ ..] if and.is("&") => Some(word.literal(mask)?),
        _ => return Err(unsupported.into()),
    };
    let constant = word.literal(constant)?;
    let comparison = match (tokens[i].text.as_str(), reversed) {
        ("==", _) => Comparison::Eq,
        ("!=", _) => Comparison::Ne,
        ("<", false) | (">", true) => Comparison::Lt,
        ("<=", false) | (">=", true) => Comparison::Le,
        (">", false) | ("<", true) => Comparison::Gt,
        (">=", false) | ("<=", true) => Comparison::Ge,
        _ => return Err(unsupported.into()),
    };
    Ok(Predicate {
        word,
        mask,
        constant,
        comparison,
    })
}

fn query(words: &Words<'_>, tokens: &[Token]) -> Result<Obligation, String> {
    let Predicate {
        word,
        mask,
        constant,
        comparison,
    } = predicate(words, tokens)?;
    let bits = word.bits;
    let literal = |value: u64| format!("(_ bv{value} {bits})");
    let a = mask.map_or_else(|| "x".to_owned(), |mask| format!("(bvand x {})", literal(mask)));
    let b = literal(constant);
    let compare = match (comparison, word.prim.starts_with('i')) {
        (Comparison::Eq, _) => "=",
        (Comparison::Ne, _) => "distinct",
        (Comparison::Lt, true) => "bvslt",
        (Comparison::Lt, false) => "bvult",
        (Comparison::Le, true) => "bvsle",
        (Comparison::Le, false) => "bvule",
        (Comparison::Gt, true) => "bvsgt",
        (Comparison::Gt, false) => "bvugt",
        (Comparison::Ge, true) => "bvsge",
        (Comparison::Ge, false) => "bvuge",
    };
    let mut writes = BTreeSet::new();
    for &update in &word.writes {
        let term = match update {
            Update::Set(value) => literal(value),
            Update::Fetch(kind, value) => {
                let f = match kind {
                    FetchOp::Add => "bvadd",
                    FetchOp::Sub => "bvsub",
                    FetchOp::And => "bvand",
                    FetchOp::Or => "bvor",
                    FetchOp::Xor => "bvxor",
                };
                format!("({f} x {})", literal(value))
            }
            Update::Cas(old, new) => format!("(ite (= x {}) {} x)", literal(old), literal(new)),
        };
        writes.insert(format!("(= y {term})"));
    }
    let writes = writes.into_iter().collect::<Vec<_>>().join(" ");
    Ok(Obligation {
        declarations: format!(
            "(define-fun inv ((x (_ BitVec {bits}))) Bool ({compare} {a} {b}))\n\
             (declare-const x (_ BitVec {bits}))\n\
             (declare-const y (_ BitVec {bits}))"
        ),
        initial: format!("(= x {})", literal(word.init)),
        transition: format!("(or (= y x) {writes})"),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formal::Severity;
    use crate::{lexer, parser};

    fn parse(src: &str) -> Program {
        parser::parse(lexer::lex(src).unwrap()).unwrap()
    }

    #[test]
    fn refuses_unsupported_models_and_partial_token_matches() {
        for src in [
            "shared x: u8 = 0; proc p { fetch x += 1; }",
            "shared x: u8 = 0; proc p { fetch x += 1; } invariant bad: xx >= 0;",
            "shared x: u8 = 0; invariant bad: x >= 0 && false;",
            "shared x: u8 = 0; invariant bad: x >= 0; invariant bad: x != 0;",
            "shared x: u8 = 0; assumed invariant assumed_ok: x >= 0;",
            "shared x: u8 = 0; guarantees wrong: false; invariant bad: x >= 0;",
            "shared x: u8 = 0; requires assumption: true; invariant bad: x >= 0;",
            "shared x: u8 = 256; invariant bad: x >= 0;",
            "shared x: i8 = 0x80i8; invariant bad: x < 0;",
            "shared x: i8 = -129; invariant bad: x < 0;",
            "shared x: u8 = 0; invariant bad: x >= -1;",
            "shared x: u8 = 0; invariant bad: x >= 0i8;",
            "shared x: u8 = 0; shared y: u8 = 0; invariant bad: x >= y;",
            "#[model(havoc)] shared x: u8 = 0; invariant bad: x >= 0;",
            "shared x: usize = 0; invariant bad: x >= 0;",
            "shared x: u8 = 0; proc p { fetch x += 2; store x = f(); } invariant bad: x >= 0;",
            "shared x: u8 = 0; proc p { let v = load x; store x = v; } invariant bad: x >= 0;",
            "shared x: u8 = 0; proc p { loop { f(); } } invariant bad: x >= 0;",
        ] {
            let program = parse(src);
            let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)));
            assert!(!findings.is_empty());
            for finding in findings {
                assert_eq!(finding.severity, Severity::Error, "{src}");
                assert!(!finding.message.contains("z3"), "{src}: {}", finding.message);
            }
        }
    }

    #[test]
    fn lowers_actual_predicate_and_all_writers_without_a_solver() {
        let program = parse(
            "
            shared x: i8 = -128;
            shared xx: u8 = 0;
            proc p {
                let mut old = load x;
                loop {
                    old = fetch x += 1;
                    fetch xx += 7;
                    let prev = swap x = -2;
                    cas_weak x: 3 => 4;
                    store x = 5;
                }
            }
            invariant mask: (x & 0x7f) < 12;
        ",
        );
        let words = lower_program(&program).unwrap();
        let goal = query(&words, &program.invariants[0].expr).unwrap();
        assert!(goal.declarations.contains("(bvslt (bvand x (_ bv127 8)) (_ bv12 8))"));
        assert_eq!(goal.initial, "(= x (_ bv128 8))");
        for expected in [
            "(= y x)",
            "(= y (bvadd x (_ bv1 8)))",
            "(= y (_ bv254 8))",
            "(= y (ite (= x (_ bv3 8)) (_ bv4 8) x))",
            "(= y (_ bv5 8))",
        ] {
            assert!(goal.transition.contains(expected), "{}", goal.transition);
        }
        assert!(!goal.transition.contains("bv7 "));
    }

    #[test]
    fn z3_checks_initial_state_closure_and_fixed_width_arithmetic() {
        if !danger_rt::engines::smt_induction::z3_available() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        for (ty, init, body, predicate, expected) in [
            ("u8", "0", "fetch x += 1;", "x > 7", "initial state"),
            ("u8", "0", "fetch x += 1;", "x == 0", "induction step"),
            ("u8", "0", "fetch x += 1;", "(x) <= (1)", "induction step"),
            ("i8", "127", "fetch x += 1;", "x >= 0", "induction step"),
            ("u8", "255", "fetch x += 1;", "x != 0", "induction step"),
            ("u8", "0", "fetch x -= 1;", "x <= 1", "induction step"),
            ("u8", "0", "fetch x += 2; store x = 1;", "x & 1 == 0", "induction step"),
            ("u8", "0", "swap x = 1;", "x == 0", "induction step"),
            ("u8", "0", "cas x: 0 => 1;", "x == 0", "induction step"),
            ("u8", "0", "cas_weak x: 1 => 2;", "x == 0", "proved inductive"),
            ("u64", "18446744073709551615", "", "0 < x", "proved inductive"),
            ("i8", "-128i8", "store x = -1;", "-1 >= x", "proved inductive"),
            ("u32", "0", "fetch x += 2; fetch x -= 4;", "(x & 1) == 0", "proved inductive"),
            ("u16", "2", "fetch x |= 4; fetch x &= 0xff; fetch x ^= 6;", "x & 1 == 0", "proved inductive"),
        ] {
            let src = format!("shared x: {ty} = {init}; proc p[i in 0..2] {{ {body} }} invariant test: {predicate};");
            let program = parse(&src);
            let findings = analyze_with_smt("test", &program, Some(&lower_program(&program)));
            assert_eq!(findings.len(), 1);
            let severity = if expected == "proved inductive" { Severity::Pass } else { Severity::Error };
            assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
            assert!(findings[0].message.contains(expected), "{src}: {findings:?}");
        }
    }
}
