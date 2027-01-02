//! Pure inputs shared with fanout: no calls into the program, even when
//! lowering duplicates the divisor. Plan-only functions are evaluated here.
use super::parse::Parser;
use crate::diag::{Error, Result};
use crate::lexer::Token;
use std::collections::BTreeMap;

pub(super) type Env = BTreeMap<String, u64>;

#[derive(Clone)]
pub(super) enum Expr {
    Num(u64),
    Name(String),
    Binary(String, Box<Expr>, Box<Expr>),
}

/// `A OP B`, a comparison of two expressions: what an `unless` of an `ensures` says.
#[derive(Clone)]
pub(super) struct Cond {
    pub lhs: Expr,
    pub op: String,
    pub rhs: Expr,
}

impl Cond {
    pub(super) fn holds(&self, env: &Env) -> std::result::Result<bool, String> {
        let (a, b) = (self.lhs.eval(env)?, self.rhs.eval(env)?);
        Ok(match self.op.as_str() {
            "==" => a == b,
            "!=" => a != b,
            "<" => a < b,
            "<=" => a <= b,
            ">" => a > b,
            _ => a >= b,
        })
    }

    pub(super) fn text(&self) -> String {
        format!("{} {} {}", self.lhs.text(), self.op, self.rhs.text())
    }

    /// The comparison as Rust over `env`, a `BTreeMap<&str, u64>`: `None` when a name is missing
    /// or the arithmetic fails, as the cost monitor's bounds are.
    pub(super) fn rust_over_env(&self) -> String {
        format!("(|| Some({} {} {}))()", rust_of(&self.lhs), self.op, rust_of(&self.rhs))
    }
}

fn rust_of(e: &Expr) -> String {
    match e {
        Expr::Num(n) => format!("{n}u64"),
        Expr::Name(name) => format!("env.get({name:?}).copied()?"),
        Expr::Binary(op, a, b) => format!("__dg_bin({op:?}, Some({}), Some({}))?", rust_of(a), rust_of(b)),
    }
}

impl Parser<'_> {
    pub(super) fn cond(&mut self) -> Result<Cond> {
        let lhs = self.expr()?;
        let op = self.next()?.text.clone();
        if !matches!(op.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=") {
            return self.fail("`unless { A OP B }` compares two expressions with == != < <= > or >=");
        }
        let rhs = self.expr()?;
        Ok(Cond { lhs, op, rhs })
    }

    pub(super) fn expr(&mut self) -> Result<Expr> {
        self.binary(0, 0)
    }

    fn binary(&mut self, min: u8, depth: usize) -> Result<Expr> {
        if depth > 64 {
            return self.fail("expression nesting exceeds 64");
        }
        let mut lhs = if self.take("(") {
            let e = self.binary(0, depth + 1)?;
            self.need(")")?;
            e
        } else {
            let t = self.next()?;
            if t.is_ident() && !matches!(t.text.as_str(), "true" | "false") {
                if matches!(t.text.as_str(), "ceil_div" | "min" | "max") && self.take("(") {
                    let a = self.binary(0, depth + 1)?;
                    self.need(",")?;
                    let b = self.binary(0, depth + 1)?;
                    self.need(")")?;
                    Expr::Binary(t.text.clone(), Box::new(a), Box::new(b))
                } else {
                    Expr::Name(t.text.clone())
                }
            } else {
                let raw = t.text.strip_suffix("u64").unwrap_or(&t.text);
                Expr::Num(
                    raw.replace('_', "")
                        .parse()
                        .map_err(|_| Error::at(t.line, "expected decimal u64 or name"))?,
                )
            }
        };
        let mut level = depth;
        loop {
            let prec = match self.peek() {
                "+" | "-" => 1,
                "*" | "/" | "%" => 2,
                _ => break,
            };
            if prec < min {
                break;
            }
            level += 1;
            let op = self.next()?.text.clone();
            lhs = Expr::Binary(op, Box::new(lhs), Box::new(self.binary(prec + 1, level)?));
        }
        Ok(lhs)
    }
}

impl Expr {
    /// Shape of the expression for diagnostics: `min(n, 2)`.
    pub(super) fn text(&self) -> String {
        match self {
            Self::Num(n) => n.to_string(),
            Self::Name(n) => n.clone(),
            Self::Binary(op, a, b) => format!("{op}({},{})", a.text(), b.text()),
        }
    }

    pub(super) fn eval(&self, env: &Env) -> std::result::Result<u64, String> {
        match self {
            Self::Num(n) => Ok(*n),
            Self::Name(name) => env
                .get(name)
                .copied()
                .ok_or_else(|| format!("unknown parameter `{name}`")),
            Self::Binary(op, a, b) => {
                let (a, b) = (a.eval(env)?, b.eval(env)?);
                match op.as_str() {
                    "+" => a.checked_add(b),
                    "-" => a.checked_sub(b),
                    "*" => a.checked_mul(b),
                    "/" => a.checked_div(b),
                    "%" => a.checked_rem(b),
                    "ceil_div" => a.checked_div(b).map(|q| q + u64::from(a % b != 0)),
                    "min" => Some(a.min(b)),
                    "max" => Some(a.max(b)),
                    _ => unreachable!(),
                }
                .ok_or_else(|| {
                    format!("invalid u64 arithmetic: {op} on {a}, {b} (overflow or zero divisor)")
                })
            }
        }
    }

    fn rust(&self, line: u32) -> Result<String> {
        Ok(match self {
            Self::Num(n) => format!("{n}u64"),
            Self::Name(n) => format!("(0u64 + {n})"),
            Self::Binary(op, a, b) if op.len() == 1 => {
                format!("({} {op} {})", a.rust(line)?, b.rust(line)?)
            }
            _ => {
                return Err(Error::at(
                    line,
                    "only + - * / % are allowed in fanout inputs",
                ))
            }
        })
    }
}

pub(crate) fn lower(tokens: &[Token]) -> Result<String> {
    let mut p = Parser::new(tokens);
    let e = p.expr()?;
    if !p.peek().is_empty() {
        return p.fail("unexpected token in fanout input");
    }
    e.rust(tokens[0].line)
}
