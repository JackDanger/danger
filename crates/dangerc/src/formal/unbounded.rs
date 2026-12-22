//! Induction over arbitrary sequences of literal updates to one fixed-width atomic.
//!
//! Each proof uses the actual invariant, initializer and every possible writer.
//! Forgetting control flow admits extra steps. It can prevent induction, but cannot
//! remove an execution. See docs/formal-induction.md for the supported fragment.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::process::{Command, Stdio};

use crate::ast::{FetchOp, InvariantScope, Op, Program, Rhs, SharedKind, Stmt, StmtKind};
use crate::formal::Finding;
use crate::lexer::{Kind, Token};

pub fn analyze_with_smt(module: &str, program: &Program, use_smt: bool) -> Vec<Finding> {
    if !use_smt {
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
    }
    if program.invariants.is_empty() {
        return vec![Finding::error(module, "unbounded", None, "--prove requires a state invariant")];
    }

    let words = match lower_program(program) {
        Ok(words) => words,
        Err(reason) => return vec![Finding::error(module, "unbounded", None, format!("cannot prove: {reason}"))],
    };
    program
        .invariants
        .iter()
        .map(|inv| {
            let line = inv.expr.first().map(|t| t.line);
            match query(&words, &inv.expr) {
                Ok(smt) => match run_z3(&smt) {
                    Ok(()) => Finding::pass(
                        module,
                        "unbounded",
                        line,
                        format!("invariant `{}` proved inductive for all N (z3)", inv.name),
                    ),
                    Err(reason) => Finding::error(
                        module,
                        "unbounded",
                        line,
                        format!("invariant `{}` failed induction (z3): {reason}", inv.name),
                    ),
                },
                Err(reason) => Finding::error(
                    module,
                    "unbounded",
                    line,
                    format!("invariant `{}` not proved: {reason}", inv.name),
                ),
            }
        })
        .collect()
}

type Words<'a> = BTreeMap<&'a str, Word<'a>>;

struct Word<'a> {
    prim: &'a str,
    bits: u32,
    init: String,
    writes: BTreeSet<String>,
}

impl Word<'_> {
    // Only validated numbers reach SMT. In particular, signed comparisons and
    // the single representable minimum negative value use the declared width.
    fn literal(&self, tokens: &[Token]) -> Result<String, String> {
        let invalid = || format!("expected an in-range integer literal of type `{}`", self.prim);
        let signed = self.prim.starts_with('i');
        let (negative, token) = match tokens {
            [t] => (false, t),
            [minus, t] if signed && minus.is("-") => (true, t),
            _ => return Err(invalid()),
        };
        if token.kind != Kind::Literal {
            return Err(invalid());
        }
        let digits = token.text.strip_suffix(self.prim).unwrap_or(&token.text);
        let (radix, digits) = if let Some(d) = digits.strip_prefix("0x") {
            (16, d)
        } else if let Some(d) = digits.strip_prefix("0b") {
            (2, d)
        } else if let Some(d) = digits.strip_prefix("0o") {
            (8, d)
        } else {
            (10, digits)
        };
        let magnitude = u128::from_str_radix(&digits.replace('_', ""), radix).map_err(|_| invalid())?;
        let modulus = 1u128 << self.bits;
        let limit = if signed { modulus / 2 } else { modulus };
        if magnitude >= limit && !(negative && magnitude == limit) {
            return Err(invalid());
        }
        let value = if negative { (modulus - magnitude) % modulus } else { magnitude };
        Ok(format!("(_ bv{value} {})", self.bits))
    }

    fn record(&mut self, op: &Op) -> Result<(), String> {
        let update = match op {
            Op::Store { value, .. } | Op::Swap { value, .. } => self.literal(value)?,
            Op::Fetch { kind, value, .. } => {
                // Atomic fetch arithmetic wraps. This also includes every successful
                // checked model step. Inductiveness does not prove overflow freedom.
                let f = match kind {
                    FetchOp::Add => "bvadd",
                    FetchOp::Sub => "bvsub",
                    FetchOp::And => "bvand",
                    FetchOp::Or => "bvor",
                    FetchOp::Xor => "bvxor",
                };
                format!("({f} x {})", self.literal(value)?)
            }
            Op::Cas { old, new, .. } => {
                format!("(ite (= x {}) {} x)", self.literal(old)?, self.literal(new)?)
            }
            Op::Load { until: None, .. } => return Ok(()),
            _ => return Err("unsupported atomic operation".into()),
        };
        self.writes.insert(format!("(= y {update})"));
        Ok(())
    }
}

fn lower_program(program: &Program) -> Result<Words<'_>, String> {
    let (_, infos) = crate::sema::analyze(program).map_err(|e| e.to_string())?;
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
        || program.contracts.iter().any(|c| c.kind != crate::ast::ContractKind::Guarantees)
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
        let mut word = Word { prim, bits, init: String::new(), writes: BTreeSet::new() };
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

// Match the whole predicate. No source identifier or unchecked token is copied
// into the query. Other words, reads, and failed CAS operations stutter on x.
fn query(words: &Words<'_>, predicate: &[Token]) -> Result<String, String> {
    let unsupported = "expected a comparison between one atomic word (optionally masked) and a literal";
    let tokens = unparen(predicate);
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
    let term = match rest {
        [] => "x".to_string(),
        [and, mask @ ..] if and.is("&") => format!("(bvand x {})", word.literal(mask)?),
        _ => return Err(unsupported.into()),
    };
    let constant = word.literal(constant)?;
    let (a, b) = if reversed { (constant, term) } else { (term, constant) };
    let compare = match (tokens[i].text.as_str(), word.prim.starts_with('i')) {
        ("==", _) => "=",
        ("!=", _) => "distinct",
        ("<", true) => "bvslt",
        ("<", false) => "bvult",
        ("<=", true) => "bvsle",
        ("<=", false) => "bvule",
        (">", true) => "bvsgt",
        (">", false) => "bvugt",
        (">=", true) => "bvsge",
        (">=", false) => "bvuge",
        _ => return Err(unsupported.into()),
    };
    let bits = word.bits;
    let init = &word.init;
    let writes = word.writes.iter().cloned().collect::<Vec<_>>().join(" ");
    Ok(format!(
        "(set-logic QF_BV)\n\
         (define-fun inv ((x (_ BitVec {bits}))) Bool ({compare} {a} {b}))\n\
         (declare-const x (_ BitVec {bits}))\n\
         (declare-const y (_ BitVec {bits}))\n\
         (push 1)\n\
         (assert (not (inv {init})))\n\
         (check-sat)\n\
         (pop 1)\n\
         (assert (inv x))\n\
         (assert (or (= y x) {writes}))\n\
         (assert (not (inv y)))\n\
         (check-sat)\n\
         (echo \"done\")\n"
    ))
}

fn run_z3(smt: &str) -> Result<(), String> {
    let mut child = Command::new("z3")
        .args(["-in", "-smt2", "-T:5"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot start z3: {e}"))?;
    let mut input = child.stdin.take().expect("piped z3 stdin");
    // Drain stdout/stderr concurrently, including if the solver rejects a large query.
    let output = std::thread::scope(|scope| {
        let writer = scope.spawn(move || input.write_all(smt.as_bytes()));
        let result = child.wait_with_output();
        writer.join().unwrap().map_err(|e| format!("cannot send query to z3: {e}"))?;
        result.map_err(|e| format!("cannot read z3 output: {e}"))
    })?;
    solver_result(output.status.success(), &output.stderr, &output.stdout)
}

fn solver_result(success: bool, stderr: &[u8], stdout: &[u8]) -> Result<(), String> {
    if !success || !stderr.is_empty() {
        return Err("z3 exited unsuccessfully or reported a diagnostic".into());
    }
    // The trailing echo rules out a truncated response after either check.
    let text = std::str::from_utf8(stdout).map_err(|_| "invalid z3 output")?;
    if !text.ends_with('\n') {
        return Err("truncated z3 response".into());
    }
    match text.lines().collect::<Vec<_>>().as_slice() {
        ["unsat", "unsat", "done"] => Ok(()),
        ["sat", "sat" | "unsat", "done"] => Err("initial state violates the invariant (z3)".into()),
        ["unsat", "sat", "done"] => Err("an allowed update can break the invariant (z3 induction step)".into()),
        _ => Err("incomplete, unknown or invalid z3 response".into()),
    }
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
    fn requires_two_unsats_and_clean_completion() {
        let good = b"unsat\nunsat\ndone\n";
        assert!(solver_result(true, b"", good).is_ok());
        assert!(solver_result(false, b"", good).is_err());
        assert!(solver_result(true, b"error", good).is_err());
        for i in 0..good.len() {
            assert!(solver_result(true, b"", &good[..i]).is_err());
        }
        for output in [
            "unsat\ndone\n",
            "unsat\nunknown\ndone\n",
            "unknown\nunsat\ndone\n",
            "unsat\nunsat\nunsat\ndone\n",
            "(error)\nunsat\nunsat\ndone\n",
            "sat\nunsat\ndone\n",
            "unsat\nsat\ndone\n",
            "sat\nsat\ndone\n",
        ] {
            assert!(solver_result(true, b"", output.as_bytes()).is_err(), "{output}");
        }
    }

    #[test]
    fn refuses_unsupported_models_and_partial_token_matches() {
        for src in [
            "shared x: u8 = 0; proc p { fetch x += 1; }",
            "shared x: u8 = 0; proc p { fetch x += 1; } invariant bad: xx >= 0;",
            "shared x: u8 = 0; invariant bad: x >= 0 && false;",
            "shared x: u8 = 0; invariant bad: x >= 0; invariant bad: x != 0;",
            "shared x: u8 = 0; assumed invariant assumed_ok: x >= 0;",
            "shared x: u8 = 256; invariant bad: x >= 0;",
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
            let findings = analyze_with_smt("test", &parse(src), true);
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
        let smt = query(&words, &program.invariants[0].expr).unwrap();
        for expected in [
            "(bvslt (bvand x (_ bv127 8)) (_ bv12 8))",
            "(not (inv (_ bv128 8)))",
            "(= y (bvadd x (_ bv1 8)))",
            "(= y (_ bv254 8))",
            "(= y (ite (= x (_ bv3 8)) (_ bv4 8) x))",
            "(= y (_ bv5 8))",
            "(assert (inv x))",
            "(assert (not (inv y)))",
        ] {
            assert!(smt.contains(expected), "{smt}");
        }
        assert!(!smt.contains("bv7 "));
    }

    #[test]
    fn z3_checks_initial_state_closure_and_fixed_width_arithmetic() {
        if Command::new("z3").arg("--version").output().is_err() {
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
            let findings = analyze_with_smt("test", &parse(&src), true);
            assert_eq!(findings.len(), 1);
            let severity = if expected == "proved inductive" { Severity::Pass } else { Severity::Error };
            assert_eq!(findings[0].severity, severity, "{src}: {findings:?}");
            assert!(findings[0].message.contains(expected), "{src}: {findings:?}");
        }
    }
}
