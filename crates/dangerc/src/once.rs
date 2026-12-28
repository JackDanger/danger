//! Which `while` loops run at least once, whatever the params are.
//!
//! What stands behind such a loop does not follow what stands before it, so [`crate::moments`] need
//! not make a step between the two. A loop counts if each part of its condition is true for the
//! literals that the locals in it were just given, and for the least that an unsigned sum of params
//! can be. All else is taken to be unknown.
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{walk, Proc, Program, Rhs, Stmt, StmtKind};
use crate::lexer::{Kind, Token};

/// The line and the text of a loop, by which the placement of the steps finds it.
pub type Loops = BTreeSet<(u32, String)>;

const UNSIGNED: &[&str] = &["u8", "u16", "u32", "u64", "u128", "usize"];

#[derive(Clone, Copy, PartialEq)]
enum Value {
    Number(u128),
    Truth(bool),
}

/// The locals whose values are known.
type Known = BTreeMap<String, Value>;

pub fn loops(program: &Program, proc: &Proc) -> Loops {
    let mut jumps = false;
    walk(&proc.body, &mut |s| jumps |= matches!(s.kind, StmtKind::Goto(_) | StmtKind::Label(_)));
    if jumps {
        return Loops::new();
    }
    let mut finder = Finder { program, once: Loops::new(), unsure: Loops::new() };
    finder.block(&proc.body, Known::new());
    // Two loops may stand on one line.
    &finder.once - &finder.unsure
}

struct Finder<'p> {
    program: &'p Program,
    once: Loops,
    unsure: Loops,
}

/// Every word in a statement and in the blocks inside it, also in its strings.
fn words(s: &Stmt) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    walk(std::slice::from_ref(s), &mut |s| {
        let mut add = |text: &str| out.extend(text.split(|c: char| !(c.is_alphanumeric() || c == '_')).map(str::to_owned));
        match &s.kind {
            StmtKind::Let { name, .. } | StmtKind::Assign { name, .. } | StmtKind::For { var: name, .. } => add(name),
            StmtKind::Lock { guard, lock, .. } => [guard, lock].into_iter().for_each(|n| add(n)),
            StmtKind::Receive { arms, .. } => arms.iter().filter_map(|a| a.from.as_ref()).for_each(|n| add(n)),
            _ => {}
        }
        s.tokens().into_iter().flatten().for_each(|t| add(&t.text));
    });
    out
}

impl Finder<'_> {
    fn block(&mut self, body: &[Stmt], mut known: Known) {
        for s in body {
            let touched = words(s);
            let mut inside = known.clone();
            match &s.kind {
                StmtKind::If { cond, then, otherwise } => {
                    self.block(then, given(cond, known.clone()));
                    self.block(otherwise.as_deref().unwrap_or_default(), known.clone());
                }
                _ => {
                    if let StmtKind::While { cond, .. } = &s.kind {
                        let kept = if self.holds(cond, &known) { &mut self.once } else { &mut self.unsure };
                        kept.insert((s.line, s.source.clone()));
                    }
                    inside.retain(|name, _| !touched.contains(name));
                    s.children().into_iter().for_each(|body| self.block(body, inside.clone()));
                }
            }
            known.retain(|name, _| !touched.contains(name));
            if let StmtKind::Let { name, rhs: Rhs::Expr(tokens), .. } = &s.kind {
                if let [one] = &tokens[..] {
                    known.extend(literal(one).map(|value| (name.clone(), value)));
                }
            }
        }
    }

    fn holds(&self, cond: &[Token], known: &Known) -> bool {
        parts(cond, "&&").into_iter().all(|part| {
            if let Some((name, wanted)) = bare(part) {
                return known.get(name) == Some(&Value::Truth(wanted));
            }
            let sides = |by: &str| match parts(part, by)[..] {
                [a, b] => Some((a, b)),
                _ => None,
            };
            let exact = |side: &[Token]| match side {
                [one] => match literal(one).or_else(|| known.get(&one.text).copied()) {
                    Some(Value::Number(n)) => Some(n),
                    _ => None,
                },
                _ => None,
            };
            let below = |a: &[Token], b: &[Token], gap: u128| Some((exact(a)?.checked_add(gap)?) <= self.least(b, known, 4)?);
            let told = sides("<")
                .map(|(a, b)| below(a, b, 1))
                .or_else(|| sides(">").map(|(a, b)| below(b, a, 1)))
                .or_else(|| sides("<=").map(|(a, b)| below(a, b, 0)))
                .or_else(|| sides(">=").map(|(a, b)| below(b, a, 0)))
                .or_else(|| sides("==").map(|(a, b)| Some(exact(a)? == exact(b)?)))
                .or_else(|| sides("!=").map(|(a, b)| Some(exact(a)? != exact(b)?)));
            told.flatten() == Some(true)
        })
    }

    /// The least that an unsigned expression can be, if it gives a value at all.
    fn least(&self, expr: &[Token], known: &Known, depth: usize) -> Option<u128> {
        let sum = parts(expr, "+");
        if sum.len() > 1 {
            return sum.into_iter().map(|part| self.least(part, known, depth)).try_fold(0u128, |all, one| all.checked_add(one?));
        }
        // A quotient or a product of what is unsigned is unsigned.
        for by in ["/", "*"] {
            let factors = parts(expr, by);
            if factors.len() > 1 {
                return factors.into_iter().map(|part| self.least(part, known, depth)).collect::<Option<Vec<_>>>().map(|_| 0);
            }
        }
        match expr {
            [one] => match literal(one).or_else(|| known.get(&one.text).copied()) {
                Some(Value::Number(n)) => Some(n),
                Some(Value::Truth(_)) => None,
                None => {
                    let param = self.program.params.iter().find(|p| p.name == one.text)?;
                    matches!(&param.ty[..], [ty] if UNSIGNED.iter().any(|u| ty.is(u))).then_some(0)
                }
            },
            [name, open, close] if open.is("(") && close.is(")") && depth > 0 => {
                let mut named = self.program.rust_items.iter().filter(|i| i.name.as_deref() == Some(&name.text));
                let (item, None) = (named.next()?, named.next()) else { return None };
                // `fn NAME() -> TYPE { EXPR }`, where the expression has no block of its own.
                let at = item.body.iter().position(|t| t.is("{"))?;
                let [head @ .., arrow, ty] = &item.body[..at] else { return None };
                let [inner @ .., last] = &item.body[at + 1..] else { return None };
                let plain = item.keyword == "fn" && arrow.is("->") && UNSIGNED.iter().any(|u| ty.is(u)) && last.is("}");
                let short = !inner.iter().any(|t| ["{", ";", "return"].iter().any(|w| t.is(w)));
                (plain && short && head.ends_with_call()).then(|| self.least(inner, &Known::new(), depth - 1))?
            }
            _ => None,
        }
    }
}

trait Head {
    fn ends_with_call(&self) -> bool;
}

impl Head for [Token] {
    /// Whether a function's head takes no arguments.
    fn ends_with_call(&self) -> bool {
        matches!(self, [.., open, close] if open.is("(") && close.is(")"))
    }
}

/// What else is known where the condition held.
fn given(cond: &[Token], mut known: Known) -> Known {
    for (name, wanted) in parts(cond, "&&").into_iter().filter_map(bare) {
        known.insert(name.to_owned(), Value::Truth(wanted));
    }
    known
}

/// `x` or `!x`.
fn bare(part: &[Token]) -> Option<(&str, bool)> {
    match part {
        [name] if name.is_ident() && literal(name).is_none() => Some((&name.text, true)),
        [not, name] if not.is("!") && name.is_ident() => Some((&name.text, false)),
        _ => None,
    }
}

fn literal(t: &Token) -> Option<Value> {
    match t.text.as_str() {
        "true" => Some(Value::Truth(true)),
        "false" => Some(Value::Truth(false)),
        text if t.kind != Kind::Punct => text.parse().ok().map(Value::Number),
        _ => None,
    }
}

/// The parts between an operator outside of any brackets. One part, if a weaker operator is there.
fn parts<'t>(tokens: &'t [Token], by: &str) -> Vec<&'t [Token]> {
    const ORDER: &[&[&str]] = &[&["||", "..", "..=", "=", "=>"], &["&&"], &["==", "!=", "<", ">", "<=", ">="], &["|", "^", "&", "<<", ">>"], &["+", "-"], &["*", "/", "%", "as"]];
    let level = ORDER.iter().position(|ops| ops.contains(&by)).unwrap_or(0);
    let (mut depth, mut from, mut out) = (0i32, 0, Vec::new());
    for (at, t) in tokens.iter().enumerate() {
        depth += i32::from(["(", "[", "{"].iter().any(|w| t.is(w))) - i32::from([")", "]", "}"].iter().any(|w| t.is(w)));
        if depth == 0 && t.is(by) {
            out.push(&tokens[from..at]);
            from = at + 1;
        } else if depth == 0 && ORDER[..=level].iter().flat_map(|ops| ops.iter()).any(|w| t.is(w)) {
            return vec![tokens];
        }
    }
    out.push(&tokens[from..]);
    out
}

#[cfg(test)]
mod tests {
    use crate::ast::Only;

    fn runs(before: &str, cond: &str) -> bool {
        let source = format!(
            "param N: usize = 3;\nparam D: i64 = 3;\nshared x: u8 = 0;\nfn most() -> usize {{ N / 2 + 1 }}\nfn some() -> usize {{ N * 2 }}\nfn odd() -> i64 {{ D / 2 + 1 }}\nproc p {{\n{before}\nwhile {cond} {{ store x = 1; }}\n}}\ninvariant c: x < 2;\n"
        );
        let program = crate::parser::parse(crate::lexer::lex(&source).unwrap()).unwrap().for_build(Only::Model);
        !super::loops(&program, &program.procs[0]).is_empty()
    }

    #[test]
    fn a_loop_whose_condition_must_hold_at_first_is_found() {
        for (before, cond) in [
            ("let mut n: usize = 0;", "n < most()"),
            ("let mut n: usize = 0; let mut end = false;", "n < most() && !end"),
            ("let mut n: usize = 0;", "N + 1 > n"),
            ("let mut n: usize = 2;", "n <= 2"),
            ("let mut go = true; store x = 0;", "go"),
        ] {
            assert!(runs(before, cond), "{before} {cond}");
        }
    }

    #[test]
    fn a_loop_that_may_not_run_is_not() {
        for (before, cond) in [
            ("let mut n: usize = 0;", "n < N"),
            ("let mut n: usize = 0;", "n < some()"),
            ("let mut n: usize = 1;", "n < most()"),
            ("let mut n: i64 = 0;", "n < odd()"),
            ("let mut n: usize = 0; if load x == 1 { n = 9; }", "n < most()"),
            ("let mut n: usize = 0; n += 5;", "n < most()"),
            ("let mut n: usize = 0; let end = load x == 1;", "n < most() && !end"),
            ("let mut n: usize = 0;", "n < most() - 1"),
            ("let mut n: usize = 0;", "n < most() && n > 0 || n > 4"),
            ("let mut n: usize = 0; let n = load x as usize;", "n < most()"),
            ("let mut n: usize = 0; for k in 0..2 { n += k; }", "n < most()"),
        ] {
            assert!(!runs(before, cond), "{before} {cond}");
        }
    }
}
