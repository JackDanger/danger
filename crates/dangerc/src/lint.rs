//! `danger lint FILE.dg [--prod SHAPE.dg]`: the places where a program that declares a production
//! shape still has the model's shape written into it.
//!
//! A model checks a protocol at small sizes (3 replicas, 8 names, 6 slots), and runs at large ones
//! (64 replicas, 64 names, 95 slots). Each size is a shape parameter: a constant with a model value
//! and a production bound. It is declared `shape NAME: TYPE = MODEL prod PROD;`, or given by a file
//! of `const`s with the production values (`--prod shape_prod.dg`): a constant of the program that
//! the file sets to another value is a shape parameter, and so is each constant computed from one.
//! The lint then reads every `fn` that is not `#[model]` (a model's own helpers may assume its sizes)
//! and reports:
//!
//! - `literal-bound`: a loop range, or a comparison with a literal, whose bound or count is the model
//!   value of a shape parameter (or one less): `for r in 0..3` where the program says `NR` is 3 and
//!   64 in production. A constant that is no shape parameter but has a shape's model value counts too.
//!   Each order comparison is a bound, the literal on either side: `x < 3`, `x >= 3`, `x > 2` and
//!   `3 > x` all read 3. An equality is none: `ph == 2` is a code far more often than a size.
//! - `literal-cap`: a counter of a loop over a shape parameter, capped by or reduced to a literal that
//!   is below the parameter's production bound: `k < 4`, `k >= 4`, `4 > k`, `k == 4` and `k & 3` in a
//!   loop over `NX`.
//! - `sentinel`: a variable that starts at `u64::MAX` (or `!0`) and is lowered only under a
//!   condition, then bounds a comparison: where every read it waits for fails, the bound admits
//!   everything, as a failed listing taken for "no floor".
//!
//! A value that only looks like a size is marked so: `#[not_shape] const MAXA: u64 = 8;` for a
//! constant (a retry cap, a code), and a `// not_shape` comment for the literals of one line. The
//! lint counts the sites each mark suppresses, and warns of a mark that suppresses none.
//!
//! What the lint cannot see is a status read with the wrong meaning: `status != 0` for "absent",
//! where an error is a third value. That needs the status's values in a type (see FEATURE_REQUESTS).

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::ExitCode;

use crate::ast::{Only, Program};
use crate::diag::{Error, Result};
use crate::lexer::{Kind, Token};

/// A shape parameter: its model value and its production bound.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Shape {
    pub name: String,
    pub model: u64,
    pub prod: u64,
    /// Declared with `shape`, or given by the production file; not computed from another.
    pub declared: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    pub line: u32,
    pub function: String,
    pub rule: &'static str,
    pub message: String,
}

/// A name, and the tokens of its production bound.
type Bound = (String, Vec<Token>);

/// `shape NAME: TYPE = MODEL prod PROD;` becomes `const NAME: TYPE = MODEL;`, and the production
/// bound is kept. Returns the tokens and each name with the tokens of its bound.
pub fn expand(tokens: Vec<Token>) -> Result<(Vec<Token>, Vec<Bound>)> {
    if !tokens.iter().any(|t| t.is("shape")) {
        return Ok((tokens, Vec::new()));
    }
    let mut out = Vec::with_capacity(tokens.len());
    let mut shapes = Vec::new();
    let mut depth = 0i32;
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let starts = depth == 0 && t.is("shape") && tokens.get(i + 1).is_some_and(Token::is_ident) && tokens.get(i + 2).is_some_and(|n| n.is(":"));
        if !starts {
            match t.text.as_str() {
                "{" | "(" | "[" if t.kind == Kind::Punct => depth += 1,
                "}" | ")" | "]" if t.kind == Kind::Punct => depth -= 1,
                _ => {}
            }
            out.push(t.clone());
            i += 1;
            continue;
        }
        let line = t.line;
        let name = tokens[i + 1].text.clone();
        let end = (i..tokens.len()).find(|&k| tokens[k].is(";")).ok_or_else(|| Error::at(line, format!("`shape {name}` needs a `;`")))?;
        let prod_at = (i..end).find(|&k| tokens[k].is("prod")).ok_or_else(|| {
            Error::at(line, format!("`shape {name}: T = MODEL prod PROD;` gives the production bound after `prod`"))
        })?;
        if prod_at + 1 >= end {
            return Err(Error::at(line, format!("`shape {name}` needs a bound after `prod`")));
        }
        out.push(Token { kind: Kind::Ident, text: "const".into(), line });
        out.extend(tokens[i + 1..prod_at].iter().cloned());
        out.push(tokens[end].clone());
        shapes.push((name, tokens[prod_at + 1..end].to_vec()));
        i = end + 1;
    }
    Ok((out, shapes))
}

/// The value of an integer literal: `3`, `4usize`, `0x1f`, `1_000_u64`.
pub fn int_value(text: &str) -> Option<u64> {
    let t = text.replace('_', "");
    let (digits, radix) = match t.get(..2) {
        Some("0x") => (&t[2..], 16),
        Some("0b") => (&t[2..], 2),
        Some("0o") => (&t[2..], 8),
        _ => (&t[..], 10),
    };
    let end = digits.find(|c: char| !c.is_digit(radix)).unwrap_or(digits.len());
    let suffix = &digits[end..];
    if !(suffix.is_empty() || ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "isize"].contains(&suffix)) {
        return None;
    }
    u64::from_str_radix(&digits[..end], radix).ok()
}

/// A small evaluator of the constant expressions that sizes are written in.
pub(crate) struct Eval<'a> {
    tokens: &'a [Token],
    at: usize,
    env: &'a BTreeMap<String, u64>,
}

impl Eval<'_> {
    pub(crate) fn of(tokens: &[Token], env: &BTreeMap<String, u64>) -> Option<u64> {
        let mut e = Eval { tokens, at: 0, env };
        let v = e.binary(0)?;
        (e.at == tokens.len()).then_some(v)
    }

    fn peek(&self) -> Option<&str> {
        self.tokens.get(self.at).map(|t| t.text.as_str())
    }

    fn binary(&mut self, level: usize) -> Option<u64> {
        const LEVELS: &[&[&str]] = &[&["|"], &["^"], &["&"], &["<<", ">>"], &["+", "-"], &["*", "/", "%"]];
        if level == LEVELS.len() {
            return self.unary();
        }
        let mut left = self.binary(level + 1)?;
        while let Some(op) = self.peek().filter(|op| LEVELS[level].contains(op)).map(str::to_owned) {
            self.at += 1;
            let right = self.binary(level + 1)?;
            left = match op.as_str() {
                "|" => left | right,
                "^" => left ^ right,
                "&" => left & right,
                "<<" => left.checked_shl(u32::try_from(right).ok()?)?,
                ">>" => left.checked_shr(u32::try_from(right).ok()?)?,
                "+" => left.checked_add(right)?,
                "-" => left.checked_sub(right)?,
                "*" => left.checked_mul(right)?,
                "/" => left.checked_div(right)?,
                _ => left.checked_rem(right)?,
            };
        }
        Some(left)
    }

    fn unary(&mut self) -> Option<u64> {
        let t = self.tokens.get(self.at)?.clone();
        self.at += 1;
        let mut v = if t.is("(") {
            let v = self.binary(0)?;
            if self.peek() != Some(")") {
                return None;
            }
            self.at += 1;
            v
        } else if t.is("!") {
            !self.unary()?
        } else if t.kind == Kind::Literal {
            int_value(&t.text)?
        } else if t.is_ident() && self.peek() == Some("::") {
            self.at += 1;
            let what = self.tokens.get(self.at)?.text.clone();
            self.at += 1;
            match (t.text.as_str(), what.as_str()) {
                ("u64" | "usize", "MAX") => u64::MAX,
                ("u32", "MAX") => u32::MAX as u64,
                ("u16", "MAX") => u16::MAX as u64,
                ("u8", "MAX") => u8::MAX as u64,
                _ => return None,
            }
        } else if t.is_ident() {
            *self.env.get(&t.text)?
        } else {
            return None;
        };
        while self.peek() == Some("as") {
            self.at += 2;
            match self.tokens.get(self.at - 1).map(|t| t.text.as_str()) {
                Some("u8") => v &= u8::MAX as u64,
                Some("u16") => v &= u16::MAX as u64,
                Some("u32") => v &= u32::MAX as u64,
                _ => {}
            }
        }
        Some(v)
    }
}

/// `const NAME: T = EXPR;` items of a token stream, by name.
pub(crate) fn consts(tokens: &[Token]) -> Vec<(String, Vec<Token>, u32)> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "{" | "(" | "[" if t.kind == Kind::Punct => depth += 1,
            "}" | ")" | "]" if t.kind == Kind::Punct => depth -= 1,
            _ => {}
        }
        if depth != 0 || !t.is("const") || !tokens.get(i + 1).is_some_and(Token::is_ident) || !tokens.get(i + 2).is_some_and(|c| c.is(":")) {
            continue;
        }
        let Some(eq) = (i..tokens.len()).take_while(|&k| !tokens[k].is(";")).find(|&k| tokens[k].is("=")) else { continue };
        let Some(end) = (eq..tokens.len()).find(|&k| tokens[k].is(";")) else { continue };
        out.push((tokens[i + 1].text.clone(), tokens[eq + 1..end].to_vec(), t.line));
    }
    out
}

/// Every constant's value, evaluated in declaration order (and again until nothing changes, for
/// one that names a later one), with `over` in place of the program's own values.
pub(crate) fn values(items: &[(String, Vec<Token>, u32)], over: &BTreeMap<String, u64>) -> BTreeMap<String, u64> {
    let mut env: BTreeMap<String, u64> = over.clone();
    loop {
        let before = env.len();
        for (name, expr, _) in items {
            if over.contains_key(name) || env.contains_key(name) {
                continue;
            }
            if let Some(v) = Eval::of(expr, &env) {
                env.insert(name.clone(), v);
            }
        }
        if env.len() == before {
            break;
        }
    }
    env
}

/// The shape parameters of a program: its `shape` items, the constants that `prod` (a file of
/// `const`s) gives other values, and every constant computed from one.
pub fn shapes(program: &Program, tokens: &[Token], prod: Option<&[Token]>) -> Result<Vec<Shape>> {
    let mut items = consts(tokens);
    let mut seen: BTreeSet<String> = items.iter().map(|(n, _, _)| n.clone()).collect();
    for p in &program.params {
        if seen.insert(p.name.clone()) {
            items.push((p.name.clone(), p.value.clone(), p.line));
        }
    }
    let model = values(&items, &BTreeMap::new());
    let mut over: BTreeMap<String, u64> = BTreeMap::new();
    let mut declared: BTreeSet<String> = BTreeSet::new();
    // Evaluate `shape` prod bounds against `prod` values as they become known, falling back to `model`.
    let mut pending: Vec<&(String, Vec<Token>)> = program.shapes.iter().collect();
    loop {
        let mut prod_env = model.clone();
        prod_env.extend(over.iter().map(|(k, &v)| (k.clone(), v)));
        let before = over.len();
        let mut next_pending = Vec::new();
        for s in pending {
            let (name, bound) = s;
            let names_pending = bound.iter().any(|t| t.is_ident() && !over.contains_key(&t.text) && program.shapes.iter().any(|(n, _)| n == &t.text && n != name));
            if names_pending {
                next_pending.push(s);
                continue;
            }
            let v = Eval::of(bound, &prod_env).ok_or_else(|| Error::at(bound.first().map_or(0, |t| t.line), format!("`shape {name}`: its `prod` bound is no constant")))?;
            over.insert(name.clone(), v);
            declared.insert(name.clone());
        }
        if next_pending.is_empty() {
            break;
        }
        if over.len() == before {
            let mut prod_env = model.clone();
            prod_env.extend(over.iter().map(|(k, &v)| (k.clone(), v)));
            for (name, bound) in next_pending {
                let v = Eval::of(bound, &prod_env).ok_or_else(|| Error::at(bound.first().map_or(0, |t| t.line), format!("`shape {name}`: its `prod` bound is no constant")))?;
                over.insert(name.clone(), v);
                declared.insert(name.clone());
            }
            break;
        }
        pending = next_pending;
    }
    if let Some(prod) = prod {
        let theirs = consts(prod);
        let values_there = values(&theirs, &BTreeMap::new());
        for (name, _, _) in &theirs {
            if let (Some(&p), Some(&m)) = (values_there.get(name), model.get(name)) {
                if p != m && !over.contains_key(name) {
                    over.insert(name.clone(), p);
                    declared.insert(name.clone());
                }
            }
        }
    }
    let prod_values = values(&items, &over);
    let mut out: Vec<Shape> = Vec::new();
    for (name, _, _) in &items {
        if let (Some(&m), Some(&p)) = (model.get(name), prod_values.get(name)) {
            if m != p {
                out.push(Shape { name: name.clone(), model: m, prod: p, declared: declared.contains(name) });
            }
        }
    }
    Ok(out)
}

/// The comparison at `k`, `a OP b` with one side a lone literal (or a constant, as `is_value` says)
/// and the other a plain operand: the literal's index and the operator read with the operand first,
/// so `3 > x` is `x < 3`. `x < 3 + k`, `2 * k < 3` and a generic `Vec<u8>` are none.
fn compared(body: &[Token], k: usize, is_value: impl Fn(&Token) -> bool) -> Option<(usize, &'static str)> {
    const ARITH: [&str; 13] = ["+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", ".", "::", "as"];
    let op = match body[k].text.as_str() {
        "<" => ["<", ">"],
        "<=" => ["<=", ">="],
        ">" => [">", "<"],
        ">=" => [">=", "<="],
        "==" => ["==", "=="],
        "!=" => ["!=", "!="],
        _ => return None,
    };
    let left = body.get(k.checked_sub(1)?)?;
    let right = body.get(k + 1)?;
    if is_value(right) {
        // `x < 3 as u64` compares with 3; `x < 3 as u64 + k` does not.
        let mut next = k + 2;
        if body.get(next).is_some_and(|n| n.is("as")) {
            next += 2;
        }
        if body.get(next).is_some_and(|n| ARITH.contains(&n.text.as_str()) || n.is("(")) {
            return None;
        }
        let operand = (left.is_ident() && !left.is("as")) || left.is(")") || left.is("]");
        return operand.then_some((k + 1, op[0]));
    }
    if is_value(left) {
        // `(3 > x)` compares with 3; `k + 3 > x` does not.
        if k.checked_sub(2).is_some_and(|p| ARITH.contains(&body[p].text.as_str())) {
            return None;
        }
        let operand = right.is_ident() || right.is("(");
        return operand.then_some((k - 1, op[1]));
    }
    None
}

/// Where a count read `x OP v` stops: `x < v`, `x >= v` and `x == v` at v, `x <= v` and `x > v` at
/// one past it.
fn stops_at(op: &str, v: u64) -> Option<u64> {
    match op {
        "<" | ">=" | "==" | "!=" => Some(v),
        "<=" | ">" => v.checked_add(1),
        _ => None,
    }
}

fn literal(t: &Token) -> Option<u64> {
    (t.kind == Kind::Literal).then(|| int_value(&t.text)).flatten()
}

/// The matching closing bracket of the opening bracket at `open`.
fn close_of(tokens: &[Token], open: usize) -> usize {
    crate::sugar::matching_close(tokens, open).unwrap_or(tokens.len() - 1)
}

/// The `#[not_shape] const NAME` items of a token stream, with their lines.
pub(crate) fn not_shape_consts(tokens: &[Token]) -> Vec<(String, u32)> {
    let mut out = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        if !(t.is("#") && tokens.get(i + 1).is_some_and(|n| n.is("[")) && tokens.get(i + 2).is_some_and(|n| n.is("not_shape")) && tokens.get(i + 3).is_some_and(|n| n.is("]"))) {
            continue;
        }
        // Past any other attribute and a `pub`, to the `const NAME`.
        let mut k = i + 4;
        while tokens.get(k).is_some_and(|n| n.is("#")) && tokens.get(k + 1).is_some_and(|n| n.is("[")) {
            k = close_of(tokens, k + 1) + 1;
        }
        if tokens.get(k).is_some_and(|n| n.is("pub")) {
            k += 1;
            if tokens.get(k).is_some_and(|n| n.is("(")) {
                k = close_of(tokens, k) + 1;
            }
        }
        if let (Some(c), Some(name)) = (tokens.get(k), tokens.get(k + 1)) {
            if c.is("const") && name.is_ident() {
                out.push((name.text.clone(), t.line));
            }
        }
    }
    out
}

/// The `#[not_shape] fn NAME` (or deprecated `#[model_only] fn NAME`) items of a token stream.
pub(crate) fn model_only_fns(tokens: &[Token]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for (i, t) in tokens.iter().enumerate() {
        if !(t.is("#") && tokens.get(i + 1).is_some_and(|n| n.is("[")) && tokens.get(i + 2).is_some_and(|n| n.is("not_shape") || n.is("model_only")) && tokens.get(i + 3).is_some_and(|n| n.is("]"))) {
            continue;
        }
        let mut k = i + 4;
        while tokens.get(k).is_some_and(|n| n.is("#")) && tokens.get(k + 1).is_some_and(|n| n.is("[")) {
            k = close_of(tokens, k + 1) + 1;
        }
        if tokens.get(k).is_some_and(|n| n.is("pub")) {
            k += 1;
            if tokens.get(k).is_some_and(|n| n.is("(")) {
                k = close_of(tokens, k) + 1;
            }
        }
        while tokens.get(k).is_some_and(|n| matches!(n.text.as_str(), "const" | "unsafe" | "async")) {
            k += 1;
        }
        if let (Some(f), Some(name)) = (tokens.get(k), tokens.get(k + 1)) {
            if f.is("fn") && name.is_ident() {
                out.insert(name.text.clone());
            }
        }
    }
    out
}

/// The lines of a source that carry a `// not_shape` comment.
pub fn marked_lines(text: &str) -> BTreeSet<u32> {
    let marked = |l: &str| l.match_indices("//").any(|(at, _)| l[at + 2..].trim_start().strip_prefix("not_shape").is_some_and(|r| !r.starts_with(|c: char| c.is_alphanumeric() || c == '_')));
    text.lines().enumerate().filter(|(_, l)| marked(l)).map(|(n, _)| n as u32 + 1).collect()
}

/// What the lint found, and what the `not_shape` marks kept from it.
#[derive(Debug, Clone, Default)]
pub struct Report {
    pub shapes: Vec<Shape>,
    pub found: Vec<Finding>,
    /// The findings that a mark suppressed, each with the `#[not_shape]` constant that did, or
    /// `None` for a `// not_shape` line.
    pub suppressed: Vec<(Finding, Option<String>)>,
    /// A mark that suppressed nothing: stale, or on a value the lint never reads as a bound.
    pub warnings: Vec<(u32, String)>,
}

struct Linter<'a> {
    shapes: &'a [Shape],
    codes: &'a [crate::codes::Codes],
    records: &'a [crate::records::Record],
    type_array_shapes: BTreeMap<String, String>,
    field_shapes: BTreeMap<String, String>,
    global_array_shapes: BTreeMap<String, String>,
    plain: BTreeMap<String, u64>,
    function: String,
    found: Vec<Finding>,
    not_shape: BTreeSet<String>,
    marks: &'a BTreeSet<u32>,
    /// The `#[not_shape]` constant that the bound being read names.
    via: Option<String>,
    suppressed: Vec<(Finding, Option<String>)>,
    used_consts: BTreeSet<String>,
    used_lines: BTreeSet<u32>,
}

impl Linter<'_> {
    fn report(&mut self, line: u32, rule: &'static str, message: String) {
        // A sentinel is no size: a mark does not hide it.
        let by_const = self.via.clone().filter(|_| rule != "sentinel");
        let by_line = rule != "sentinel" && self.marks.contains(&line);
        if let Some(c) = &by_const {
            self.used_consts.insert(c.clone());
        } else if by_line {
            self.used_lines.insert(line);
        }
        let same = |f: &Finding| f.line == line && f.rule == rule && f.function == self.function;
        let finding = Finding { line, function: self.function.clone(), rule, message };
        if by_const.is_some() || by_line {
            if !self.suppressed.iter().any(|(f, _)| same(f)) {
                self.suppressed.push((finding, by_const));
            }
        } else if !self.found.iter().any(same) {
            self.found.push(finding);
        }
    }

    /// Reads a bound whose value comes from `t`, a literal or a constant.
    fn bound_at(&mut self, t: &Token, what: &str, value: u64, count: Option<u64>, tied: Option<&[Shape]>) {
        self.via = (t.is_ident() && self.not_shape.contains(&t.text)).then(|| t.text.clone());
        self.bound(t.line, what, value, count, tied);
        self.via = None;
    }

    /// The shapes whose model value is `v`, or one more than `v`, and that grow in production. Sizes
    /// of 64 and more are left out unless tied to an array type: there a literal is far more often
    /// a word's width than a size.
    fn like(&self, v: u64) -> Vec<String> {
        if v < 2 {
            return Vec::new();
        }
        let mut names: Vec<String> = self
            .shapes
            .iter()
            // A model size of 64 or more reads as a word's width or an offset, which literals are.
            .filter(|s| s.prod > s.model && s.model < 64 && (s.model == v || (s.model == v + 1 && v >= 2)))
            .map(|s| if s.model == v { format!("`{}` ({} here, {} in production)", s.name, s.model, s.prod) } else { format!("`{} - 1` ({} here)", s.name, v) })
            .collect();
        names.dedup();
        names
    }

    fn like_in(&self, v: u64, tied: &[Shape]) -> Vec<String> {
        if v < 2 {
            return Vec::new();
        }
        let mut names: Vec<String> = tied
            .iter()
            .filter(|s| s.prod > s.model && (s.model == v || (s.model == v + 1 && v >= 2)))
            .map(|s| if s.model == v { format!("`{}` ({} here, {} in production)", s.name, s.model, s.prod) } else { format!("`{} - 1` ({} here)", s.name, v) })
            .collect();
        names.dedup();
        names
    }

    fn bound(&mut self, line: u32, what: &str, value: u64, count: Option<u64>, tied: Option<&[Shape]>) {
        let pick = |v: u64| match tied {
            Some(list) => self.like_in(v, list),
            None => self.like(v),
        };
        let like = pick(value);
        let steps = count.filter(|&c| c != value).map(|c| (c, pick(c))).filter(|(_, l)| !l.is_empty());
        let mut says = Vec::new();
        if !like.is_empty() {
            says.push(format!("{what} is the model's shape: {}", like.join(" or ")));
        }
        if let Some((c, steps)) = steps {
            says.push(format!("{} its {c} steps are {}", if says.is_empty() { format!("{what} is a literal, and") } else { ";".to_string() }, steps.join(" or ")));
        }
        if !says.is_empty() {
            self.report(line, "literal-bound", format!("{}. Write the shape parameter, which production makes larger", says.concat()));
        }
    }

    fn local_array_shapes(&self, body: &[Token]) -> BTreeMap<String, String> {
        let growing: BTreeSet<&str> = self.shapes.iter().filter(|s| s.prod > s.model).map(|s| s.name.as_str()).collect();
        let mut locals = self.global_array_shapes.clone();
        if let Some(sig_open) = body.iter().position(|t| t.is("(")) {
            let sig_close = close_of(body, sig_open);
            for param in crate::sugar::split_top(&body[sig_open + 1..sig_close], ",") {
                if let Some(colon) = param.iter().position(|t| t.is(":")) {
                    let name = param[..colon].iter().rfind(|t| t.is_ident() && !t.is("mut"));
                    if let (Some(name), Some(shape)) = (name, array_shape_in_ty(&param[colon + 1..], &growing, &self.type_array_shapes)) {
                        locals.insert(name.text.clone(), shape);
                    }
                }
            }
            if let Some(body_open) = body[sig_close..].iter().position(|t| t.is("{")).map(|o| sig_close + o) {
                let body_close = close_of(body, body_open);
                let fn_body = &body[body_open + 1..body_close];
                let mut i = 0;
                while i < fn_body.len() {
                    if !fn_body[i].is("let") {
                        i += 1;
                        continue;
                    }
                    let mut k = i + 1;
                    if fn_body.get(k).is_some_and(|t| t.is("mut")) {
                        k += 1;
                    }
                    let Some(var) = fn_body.get(k).filter(|t| t.is_ident()) else {
                        i += 1;
                        continue;
                    };
                    if fn_body.get(k + 1).is_some_and(|t| t.is(":")) {
                        let end = (k + 2..fn_body.len()).find(|&j| fn_body[j].is("=") || fn_body[j].is(";")).unwrap_or(fn_body.len());
                        if let Some(shape) = array_shape_in_ty(&fn_body[k + 2..end], &growing, &self.type_array_shapes) {
                            locals.insert(var.text.clone(), shape);
                        }
                    } else if fn_body.get(k + 1).is_some_and(|t| t.is("=")) && fn_body.get(k + 2).is_some_and(|t| t.is("[")) {
                        let close = close_of(fn_body, k + 2);
                        if let Some(shape) = array_shape_in_ty(&fn_body[k + 2..=close], &growing, &self.type_array_shapes) {
                            locals.insert(var.text.clone(), shape);
                        }
                    }
                    i = k + 1;
                }
            }
        }
        locals
    }

    fn shape_named(&self, name: &str) -> Option<&Shape> {
        self.shapes.iter().find(|s| s.name == name && s.prod > s.model)
    }

    fn indexed_shapes(&self, body: &[Token], idx_var: &str, locals: &BTreeMap<String, String>) -> Vec<Shape> {
        let mut out: Vec<Shape> = Vec::new();
        for (i, t) in body.iter().enumerate() {
            if !t.is("[") || i == 0 {
                continue;
            }
            let close = close_of(body, i);
            let inner = &body[i + 1..close];
            let matches_var = matches!(inner, [v] if v.text == idx_var)
                || (inner.len() == 3 && inner[0].text == idx_var && inner[1].is("as") && inner[2].is_ident());
            if !matches_var {
                continue;
            }
            let shape_name = if i >= 2 && body[i - 2].is(".") && body[i - 1].is_ident() {
                self.field_shapes.get(&body[i - 1].text)
            } else if body[i - 1].is_ident() {
                locals.get(&body[i - 1].text)
            } else {
                None
            };
            if let Some(shape) = shape_name.and_then(|n| self.shape_named(n)) {
                if !out.iter().any(|existing| existing.name == shape.name) {
                    out.push(shape.clone());
                }
            }
        }
        out
    }

    fn array_indexes(&mut self, body: &[Token], locals: &BTreeMap<String, String>) {
        let mut hits: Vec<(u32, Option<String>, String)> = Vec::new();
        for (i, t) in body.iter().enumerate() {
            if !t.is("[") || i == 0 {
                continue;
            }
            let close = close_of(body, i);
            let inner = &body[i + 1..close];
            let tok = match inner {
                [v] => v,
                [v, as_kw, ty] if as_kw.is("as") && ty.is_ident() => v,
                _ => continue,
            };
            let val = literal(tok).or_else(|| self.plain.get(&tok.text).copied().filter(|_| tok.is_ident()));
            let Some(val) = val.filter(|&v| v >= 1) else { continue };
            let (arr_name, shape_name) = if i >= 2 && body[i - 2].is(".") && body[i - 1].is_ident() {
                (&body[i - 1].text, self.field_shapes.get(&body[i - 1].text))
            } else if body[i - 1].is_ident() {
                (&body[i - 1].text, locals.get(&body[i - 1].text))
            } else {
                continue;
            };
            let Some(shape) = shape_name.and_then(|n| self.shape_named(n)) else { continue };
            if val != shape.model - 1 && val != shape.model {
                continue;
            }
            let rel = if val == shape.model {
                format!("`{}`", shape.name)
            } else {
                format!("`{} - 1`", shape.name)
            };
            let via = (tok.is_ident() && self.not_shape.contains(&tok.text)).then(|| tok.text.clone());
            hits.push((
                tok.line,
                via,
                format!(
                    "indexing `{arr_name}` (length `{}`, {} here, {} in production) with `{}` ({rel}). Write the shape parameter, which production makes larger",
                    shape.name, shape.model, shape.prod, tok.text
                ),
            ));
        }
        for (line, via, msg) in hits {
            self.via = via;
            self.report(line, "literal-bound", msg);
            self.via = None;
        }
    }

    /// The largest production bound of the shape parameters that `tokens` name.
    fn grows(&self, tokens: &[Token]) -> Option<&Shape> {
        tokens.iter().filter_map(|t| self.shapes.iter().find(|s| s.name == t.text && s.prod > s.model)).max_by_key(|s| s.prod)
    }

    fn function(&mut self, body: &[Token]) {
        if !self.shapes.is_empty() {
            let locals = self.local_array_shapes(body);
            self.bounds(body, &locals);
            self.array_indexes(body, &locals);
            self.loops(body);
            self.sentinels(body);
            self.masked_accumulators(body);
            self.literal_handles(body);
        }
        if !self.codes.is_empty() && !self.records.is_empty() {
            self.status_folds(body);
        }
    }

    /// `status-fold`: comparing a `codes`-typed record field with `!=` or an ordering operator
    /// against one code folds distinct codes (such as `NONODE` and `ERR`) together.
    fn status_folds(&mut self, body: &[Token]) {
        let mut getters: BTreeMap<String, &crate::codes::Codes> = BTreeMap::new();
        for r in self.records {
            let p = r.prefix();
            for f in &r.fields {
                if let Some((cname, _)) = &f.codes {
                    if let Some(fam) = self.codes.iter().find(|c| c.name == *cname && c.entries.len() >= 3) {
                        getters.insert(format!("{p}_{}", f.name), fam);
                    }
                }
            }
        }
        if getters.is_empty() {
            return;
        }
        let mut const_to_fam: BTreeMap<String, (&crate::codes::Codes, String)> = BTreeMap::new();
        for fam in self.codes.iter().filter(|c| c.entries.len() >= 3) {
            let upper = fam.prefix().to_uppercase();
            for (n, _) in &fam.entries {
                const_to_fam.insert(format!("{upper}_{n}"), (fam, format!("{upper}_{n}")));
            }
        }
        let mut locals: BTreeMap<String, &crate::codes::Codes> = BTreeMap::new();
        for i in 0..body.len() {
            if body[i].is("let") {
                let mut k = i + 1;
                if body.get(k).is_some_and(|t| t.is("mut")) {
                    k += 1;
                }
                if let Some(var) = body.get(k).filter(|t| t.is_ident()) {
                    let mut eq = k + 1;
                    while body.get(eq).is_some_and(|t| !t.is("=") && !t.is(";")) {
                        eq += 1;
                    }
                    if body.get(eq).is_some_and(|t| t.is("=")) {
                        let fam = body.get(eq + 1).filter(|t| t.is_ident()).and_then(|t| {
                            if body.get(eq + 2).is_some_and(|p| p.is("(")) {
                                getters.get(&t.text).copied()
                            } else {
                                None
                            }
                        });
                        match fam {
                            Some(f) => { locals.insert(var.text.clone(), f); }
                            None => { locals.remove(&var.text); }
                        }
                    }
                }
            }
            let op = body[i].text.as_str();
            if !matches!(op, "!=" | "<" | "<=" | ">" | ">=") {
                continue;
            }
            let getter_before = |pos: usize| -> Option<&crate::codes::Codes> {
                let prev = body.get(pos.checked_sub(1)?)?;
                if prev.is_ident() {
                    return locals.get(&prev.text).copied();
                }
                if prev.is(")") {
                    let mut d = 0i32;
                    for j in (0..pos).rev() {
                        if body[j].is(")") { d += 1; } else if body[j].is("(") {
                            d -= 1;
                            if d == 0 {
                                return body.get(j.checked_sub(1)?).and_then(|f| getters.get(&f.text).copied());
                            }
                        }
                    }
                }
                None
            };
            let getter_after = |pos: usize| -> Option<&crate::codes::Codes> {
                let next = body.get(pos + 1)?;
                if next.is_ident() {
                    if body.get(pos + 2).is_some_and(|p| p.is("(")) {
                        return getters.get(&next.text).copied();
                    }
                    return locals.get(&next.text).copied();
                }
                None
            };
            let match_fold = if let Some((fam, cname)) = body.get(i + 1).and_then(|t| const_to_fam.get(&t.text)) {
                getter_before(i).filter(|f| f.name == fam.name).map(|f| (f, cname.as_str()))
            } else if let Some((fam, cname)) = i.checked_sub(1).and_then(|p| body.get(p)).and_then(|t| const_to_fam.get(&t.text)) {
                getter_after(i).filter(|f| f.name == fam.name).map(|f| (f, cname.as_str()))
            } else {
                None
            };
            if let Some((fam, cname)) = match_fold {
                let upper = fam.prefix().to_uppercase();
                let others: Vec<String> = fam
                    .entries
                    .iter()
                    .map(|(n, _)| format!("{upper}_{n}"))
                    .filter(|n| n != cname)
                    .collect();
                self.report(
                    body[i].line,
                    "status-fold",
                    format!(
                        "comparing `{}` value with `{op} {cname}` folds {} together; compare with `==` or match every code",
                        fam.name,
                        others.join(", ")
                    ),
                );
            }
        }
    }

    /// `masked-accumulator`: a state word or function parameter incremented and masked/wrapped
    /// below the largest production shape.
    fn masked_accumulators(&mut self, body: &[Token]) {
        let Some(biggest) = self.shapes.iter().filter(|s| s.prod > s.model).max_by_key(|s| s.prod) else {
            return;
        };
        if biggest.prod < 4 {
            return;
        }
        let Some(sig_open) = body.iter().position(|t| t.is("(")) else { return };
        let sig_close = close_of(body, sig_open);
        let mut params = BTreeSet::new();
        let mut depth = 0i32;
        for j in sig_open + 1..sig_close {
            let t = &body[j];
            match t.text.as_str() {
                "(" | "[" | "{" | "<" => depth += 1,
                ")" | "]" | "}" | ">" => depth -= 1,
                _ if depth == 0 && t.is_ident() && body.get(j + 1).is_some_and(|n| n.is(":")) => {
                    params.insert(t.text.clone());
                }
                _ => {}
            }
        }
        let Some(body_open) = body[sig_close..].iter().position(|t| t.is("{")).map(|o| sig_close + o) else {
            return;
        };
        let body_close = close_of(body, body_open);
        let fn_body = &body[body_open + 1..body_close];
        let mut start = 0usize;
        let mut brace = 0i32;
        let mut stmts: Vec<&[Token]> = Vec::new();
        for (i, t) in fn_body.iter().enumerate() {
            if t.is("{") {
                brace += 1;
            } else if t.is("}") {
                brace -= 1;
            }
            if (t.is(";") || t.is("{") || t.is("}")) && brace >= 0 {
                if start < i {
                    stmts.push(&fn_body[start..i]);
                }
                start = i + 1;
            }
        }
        if start < fn_body.len() {
            stmts.push(&fn_body[start..]);
        }
        fn mask_cap(slice: &[Token], at: usize) -> Option<(u64, &Token)> {
            let op = slice.get(at)?;
            let lit = slice.get(at + 1)?;
            let val = literal(lit)?;
            if op.is("&") {
                val.checked_add(1).filter(|v| *v >= 2 && v.is_power_of_two()).map(|cap| (cap, lit))
            } else if op.is("%") && val >= 2 {
                Some((val, lit))
            } else {
                None
            }
        }
        for stmt in stmts {
            let has_add = stmt.iter().any(|t| t.is("+") || t.is("+=") || t.is("wrapping_add") || t.is("saturating_add"));
            if !has_add {
                continue;
            }
            let rhs = match stmt.iter().position(|t| t.is("=") || t.is("+=")) {
                Some(eq) => &stmt[eq + 1..],
                None => stmt,
            };
            let is_local_zero = stmt.first().is_some_and(|t| t.is("let"));
            if is_local_zero {
                continue;
            }
            let reads_state_slot = rhs.iter().any(|t| t.is("["));
            let reads_param = rhs.iter().enumerate().any(|(i, t)| {
                t.is_ident()
                    && params.contains(&t.text)
                    && i.checked_sub(1).is_none_or(|p| !rhs[p].is(".") && !rhs[p].is("::"))
            });
            if !reads_state_slot && !reads_param {
                continue;
            }
            for i in 0..rhs.len() {
                if let Some((cap, lit)) = mask_cap(rhs, i) {
                    if cap < biggest.prod {
                        let applied_to_state = i > 0 && (rhs[i - 1].is("]") || rhs[i - 1].is(")") || (rhs[i - 1].is_ident() && params.contains(&rhs[i - 1].text)));
                        if applied_to_state {
                            self.report(
                                lit.line,
                                "masked-accumulator",
                                format!(
                                    "state accumulator masks/wraps at {cap}, below production shape `{}` ({} here, {} in production): values past {cap} will wrap in production",
                                    biggest.name, biggest.model, biggest.prod
                                ),
                            );
                            break;
                        }
                    }
                }
            }
        }
    }

    /// `literal-handle`: a literal matching a shape (or shape - 1) passed as a call argument or
    /// stored directly into an array/state slot.
    fn literal_handles(&mut self, body: &[Token]) {
        const KEYWORDS: [&str; 10] = ["if", "else", "while", "for", "match", "return", "in", "as", "let", "mut"];
        let Some(body_open) = body.iter().position(|t| t.is("{")) else { return };
        let body_close = close_of(body, body_open);
        let fn_body = &body[body_open + 1..body_close];
        let mut call_depth: Vec<bool> = Vec::new();
        for (i, t) in fn_body.iter().enumerate() {
            if t.is("(") {
                let is_call = i > 0
                    && fn_body[i - 1].is_ident()
                    && !KEYWORDS.contains(&fn_body[i - 1].text.as_str())
                    && i.checked_sub(2).is_none_or(|p| !fn_body[p].is("!"));
                let is_macro = i >= 2 && fn_body[i - 1].is("!");
                call_depth.push(is_call && !is_macro);
                continue;
            }
            if t.is(")") {
                call_depth.pop();
                continue;
            }
            let Some(val) = literal(t) else { continue };
            let like = self.like(val);
            if like.is_empty() {
                continue;
            }
            let after_arg = |idx: usize| -> bool {
                let mut next = idx + 1;
                if fn_body.get(next).is_some_and(|n| n.is("as")) {
                    next += 2;
                }
                fn_body.get(next).is_some_and(|n| n.is(",") || n.is(")"))
            };
            let in_call_arg = call_depth.last() == Some(&true)
                && i > 0
                && (fn_body[i - 1].is("(") || fn_body[i - 1].is(","))
                && after_arg(i);
            let stored_in_slot = i >= 2
                && fn_body[i - 1].is("=")
                && fn_body[i - 2].is("]")
                && {
                    let mut next = i + 1;
                    if fn_body.get(next).is_some_and(|n| n.is("as")) {
                        next += 2;
                    }
                    fn_body.get(next).is_some_and(|n| n.is(";"))
                };
            if in_call_arg || stored_in_slot {
                self.report(
                    t.line,
                    "literal-handle",
                    format!(
                        "literal `{}` used as a value matches the model's shape: {}. At production sizes this literal collides with a valid handle or slot; use a named constant or sentinel outside the shape range",
                        t.text,
                        like.join(" or ")
                    ),
                );
            }
        }
    }

    /// `literal-bound`: ranges and comparisons with a literal, or a plain constant, at a shape's size.
    fn bounds(&mut self, body: &[Token], locals: &BTreeMap<String, String>) {
        let mut range_tied: BTreeMap<usize, Vec<Shape>> = BTreeMap::new();
        for (f, t) in body.iter().enumerate() {
            if !t.is("for") {
                continue;
            }
            let Some(var) = body.get(f + 1).filter(|v| v.is_ident()) else { continue };
            let Some(open) = (f..body.len()).find(|&j| body[j].is("{")) else { continue };
            let close = close_of(body, open);
            let tied = self.indexed_shapes(&body[open..=close], &var.text, locals);
            if tied.is_empty() {
                continue;
            }
            for (k, tok) in body.iter().enumerate().take(open).skip(f + 2) {
                if tok.is("..") || tok.is("..=") {
                    range_tied.insert(k, tied.clone());
                }
            }
        }
        for (k, t) in body.iter().enumerate() {
            if t.is("..") || t.is("..=") {
                let inclusive = t.is("..=");
                let Some(end) = body.get(k + 1) else { continue };
                let start = k.checked_sub(1).and_then(|j| literal(&body[j])).filter(|_| k >= 2 && !body[k - 2].is(".")).unwrap_or(0);
                let start = if k >= 1 && literal(&body[k - 1]).is_none() { None } else { Some(start) };
                let value = literal(end).or_else(|| self.plain.get(&end.text).copied().filter(|_| end.is_ident()));
                let Some(value) = value.and_then(|v| v.checked_add(u64::from(inclusive))) else { continue };
                let count = start.and_then(|s| value.checked_sub(s));
                let what = if end.is_ident() { format!("the range's end `{}` ({value}), a constant that is no shape parameter,", end.text) } else { format!("the range's end {value}") };
                let end = end.clone();
                let tied = range_tied.get(&k).map(Vec::as_slice);
                self.bound_at(&end, &what, value, count, tied);
            }
            if !matches!(t.text.as_str(), "<" | "<=" | ">" | ">=") || t.kind != Kind::Punct {
                continue;
            }
            let const_val = |tok: &Token| literal(tok).or_else(|| self.plain.get(&tok.text).copied().filter(|_| tok.is_ident()));
            let Some((lit, op)) = compared(body, k, |tok| const_val(tok).is_some()) else { continue };
            let Some(raw) = const_val(&body[lit]) else { continue };
            let Some(value) = stops_at(op, raw) else { continue };
            let operand_idx = if lit > k { k.checked_sub(1) } else { Some(k + 1) };
            let tied = operand_idx
                .and_then(|oi| body.get(oi))
                .filter(|tok| tok.is_ident())
                .map(|tok| self.indexed_shapes(body, &tok.text, locals))
                .filter(|list| !list.is_empty());
            let lit = body[lit].clone();
            // The constant's own value, and the bound the comparison stops at when that differs (`s > C` stops at C + 1).
            let stops = if value != raw { format!(", so the comparison stops at {value}") } else { String::new() };
            let what = if lit.is_ident() {
                format!("the bound `{}` ({raw}{stops}), a constant that is no shape parameter,", lit.text)
            } else {
                format!("the bound {}{stops}", lit.text)
            };
            self.bound_at(&lit, &what, value, None, tied.as_deref());
        }
    }

    /// `literal-cap`: counters and indices of a loop over a shape parameter, capped or wrapped by a
    /// literal below its production bound.
    fn loops(&mut self, body: &[Token]) {
        for (k, t) in body.iter().enumerate() {
            if !t.is("for") {
                continue;
            }
            let Some(var) = body.get(k + 1).filter(|v| v.is_ident()) else { continue };
            let Some(open) = (k..body.len()).find(|&j| body[j].is("{")) else { continue };
            let Some(shape) = self.grows(&body[k..open]).cloned() else { continue };
            let close = close_of(body, open);
            let inner = &body[open..=close];
            let mut counters: BTreeSet<String> = BTreeSet::new();
            counters.insert(var.text.clone());
            for (j, c) in inner.iter().enumerate() {
                let next = |d: usize| inner.get(j + d);
                let increments = c.is_ident()
                    && (next(1).is_some_and(|n| n.is("+="))
                        || (next(1).is_some_and(|n| n.is("=")) && inner[j + 2..].iter().take_while(|n| !n.is(";")).any(|n| n.is("+"))
                            && inner[j + 2..].iter().take_while(|n| !n.is(";")).any(|n| n.text == c.text)));
                if increments {
                    counters.insert(c.text.clone());
                }
            }
            for (j, t) in inner.iter().enumerate() {
                // `k < 4`, `4 > k`, `k >= 4`, `k == 4`: a counter compared with a literal, either side.
                let compares = t.kind == Kind::Punct && matches!(t.text.as_str(), "<" | "<=" | ">" | ">=" | "==" | "!=");
                let wraps = t.kind == Kind::Punct && (t.is("&") || t.is("%"));
                if !compares && !wraps {
                    continue;
                }
                let (lit, c, at, how) = if compares {
                    let Some((lit, op)) = compared(inner, j, |tok| literal(tok).is_some()) else { continue };
                    let c = if lit > j { j - 1 } else { j + 1 };
                    let Some(at) = literal(&inner[lit]).and_then(|v| stops_at(op, v)) else { continue };
                    (lit, c, at, "is capped at")
                } else {
                    let (Some(c), Some(lit)) = (j.checked_sub(1), inner.get(j + 1)) else { continue };
                    let Some(value) = literal(lit) else { continue };
                    let at = if t.is("%") { Some(value) } else { value.checked_add(1).filter(|v| v.is_power_of_two()) };
                    let Some(at) = at else { continue };
                    (j + 1, c, at, "wraps at")
                };
                let (c, lit) = (&inner[c], &inner[lit]);
                if !c.is_ident() || !counters.contains(&c.text) {
                    continue;
                }
                // `n & 255` and `n < 256` hold every production size. The loop's own variable is
                // bounded by the loop: compared, it picks some of its steps, which caps nothing.
                if at >= 2 && at < shape.prod && !(c.text == var.text && compares) {
                    self.report(
                        lit.line,
                        "literal-cap",
                        format!(
                            "`{}`, which counts in a loop over `{}` ({} here, {} in production), {how} {at}: past {at} a production run loses or overwrites what the model keeps",
                            c.text, shape.name, shape.model, shape.prod
                        ),
                    );
                }
            }
        }
    }

    /// `sentinel`: a bound that starts at the maximum and is lowered only under a condition.
    fn sentinels(&mut self, body: &[Token]) {
        let mut depths = Vec::with_capacity(body.len());
        let mut d = 0i64;
        for t in body {
            depths.push(d);
            if t.is("{") {
                d += 1;
            } else if t.is("}") {
                d -= 1;
            }
        }
        let max_at = |j: usize| {
            let t = &body[j];
            (t.is_ident() && body.get(j + 1).is_some_and(|n| n.is("::")) && body.get(j + 2).is_some_and(|n| n.is("MAX")))
                || (t.is("!") && body.get(j + 1).is_some_and(|n| literal(n) == Some(0)))
        };
        for (k, t) in body.iter().enumerate() {
            // `let mut X: T = MAX;` or `X = MAX;`
            if !t.is("=") || !body.get(k + 1).is_some() || !max_at(k + 1) {
                continue;
            }
            // `let mut X: u64 = ..`, else `X = ..`
            let typed = (k >= 3 && body[k - 2].is(":")).then(|| &body[k - 3]).filter(|n| n.is_ident());
            let Some(name) = typed.or_else(|| k.checked_sub(1).map(|j| &body[j]).filter(|n| n.is_ident())) else {
                continue;
            };
            let here = depths[k];
            let later = &body[k + 1..];
            let assigned: Vec<usize> = (0..later.len()).filter(|&j| later[j].text == name.text && later.get(j + 1).is_some_and(|n| n.is("="))).map(|j| k + 1 + j).collect();
            let bounds = (0..later.len()).any(|j| later[j].text == name.text && j > 0 && (later[j - 1].is("<") || later[j - 1].is("<=")));
            let guarded = !assigned.is_empty() && assigned.iter().all(|&a| depths[a] > here && (k..a).any(|b| body[b].is("if")));
            if bounds && guarded {
                self.report(
                    name.line,
                    "sentinel",
                    format!(
                        "`{}` starts at the maximum and is lowered only under a condition, then bounds a comparison: where no read it waits for succeeds (an error, an empty listing), it stays the maximum and the bound admits everything. Start from the value that is safe when nothing is known",
                        name.text
                    ),
                );
            }
        }
    }
}

/// Every finding of the lint in a program, with the shapes it read. `marks` are the lines of a
/// `// not_shape` comment.
#[cfg(test)]
pub fn lint(program: &Program, tokens: &[Token], prod: Option<&[Token]>, marks: &BTreeSet<u32>) -> Result<Report> {
    lint_with_scope(program, tokens, prod, marks, None)
}

fn array_shape_in_ty(
    ty: &[Token],
    growing: &BTreeSet<&str>,
    aliases: &BTreeMap<String, String>,
) -> Option<String> {
    let mut i = 0;
    while i < ty.len() {
        let t = &ty[i];
        if t.is("&") || t.is("mut") {
            i += 1;
            continue;
        }
        if t.is("'") && ty.get(i + 1).is_some_and(Token::is_ident) {
            i += 2;
            continue;
        }
        break;
    }
    let rest = ty.get(i..)?;
    if rest.first().is_some_and(|t| t.is("[")) {
        let close = close_of(rest, 0);
        let mut depth = 0i32;
        let mut semi = None;
        for (k, tok) in rest.iter().enumerate().take(close).skip(1) {
            match tok.text.as_str() {
                "[" | "(" | "{" => depth += 1,
                "]" | ")" | "}" => depth -= 1,
                ";" if depth == 0 => semi = Some(k),
                _ => {}
            }
        }
        if let Some(s) = semi {
            let len_toks = &rest[s + 1..close];
            if let [len] = len_toks {
                if len.is_ident() && growing.contains(len.text.as_str()) {
                    return Some(len.text.clone());
                }
            }
        }
        return None;
    }
    if let [ident] = rest {
        if ident.is_ident() {
            return aliases.get(&ident.text).cloned();
        }
    }
    None
}

fn collect_array_shapes(
    program: &Program,
    tokens: &[Token],
    shapes: &[Shape],
) -> (BTreeMap<String, String>, BTreeMap<String, String>, BTreeMap<String, String>) {
    let growing: BTreeSet<&str> = shapes.iter().filter(|s| s.prod > s.model).map(|s| s.name.as_str()).collect();
    let mut aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut fields: BTreeMap<String, String> = BTreeMap::new();
    let mut globals: BTreeMap<String, String> = BTreeMap::new();
    if growing.is_empty() {
        return (aliases, fields, globals);
    }
    // Pass 1: `type Alias = [T; SHAPE];` (fixed point for chained aliases).
    loop {
        let before = aliases.len();
        for item in &program.rust_items {
            if item.keyword != "type" {
                continue;
            }
            let Some(name) = item.name.as_deref() else { continue };
            if aliases.contains_key(name) {
                continue;
            }
            let Some(eq) = item.body.iter().position(|t| t.is("=")) else { continue };
            let end = item.body.iter().rposition(|t| t.is(";")).unwrap_or(item.body.len());
            if let Some(shape) = array_shape_in_ty(&item.body[eq + 1..end], &growing, &aliases) {
                aliases.insert(name.to_owned(), shape);
            }
        }
        if aliases.len() == before {
            break;
        }
    }
    // Pass 2: `struct S { field: [T; SHAPE], ... }`
    for item in &program.rust_items {
        if item.keyword != "struct" {
            continue;
        }
        let Some(open) = item.body.iter().position(|t| t.is("{")) else { continue };
        let close = close_of(&item.body, open);
        for field in crate::sugar::split_top(&item.body[open + 1..close], ",") {
            if let Some(colon) = field.iter().position(|t| t.is(":")) {
                if let Some(name) = field[..colon].iter().rfind(|t| t.is_ident()) {
                    if let Some(shape) = array_shape_in_ty(&field[colon + 1..], &growing, &aliases) {
                        fields.insert(name.text.clone(), shape);
                    }
                }
            }
        }
    }
    // Pass 3: top-level `static` / `const`, spec `var`, and `shared` / `aux`.
    for item in &program.rust_items {
        if !matches!(item.keyword.as_str(), "const" | "static") {
            continue;
        }
        let Some(name) = item.name.as_deref() else { continue };
        let Some(colon) = item.body.iter().position(|t| t.is(":")) else { continue };
        let end = (colon + 1..item.body.len()).find(|&j| item.body[j].is("=") || item.body[j].is(";")).unwrap_or(item.body.len());
        if let Some(shape) = array_shape_in_ty(&item.body[colon + 1..end], &growing, &aliases) {
            globals.insert(name.to_owned(), shape);
        }
    }
    for spec in &program.specs {
        for var in &spec.vars {
            if let Some(shape) = array_shape_in_ty(&var.ty, &growing, &aliases) {
                globals.insert(var.name.clone(), shape);
            }
        }
    }
    let mut depth = 0i32;
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "{" | "(" | "[" if t.kind == Kind::Punct => depth += 1,
            "}" | ")" | "]" if t.kind == Kind::Punct => depth -= 1,
            _ => {}
        }
        if depth == 0 && (t.is("shared") || t.is("aux")) && tokens.get(i + 1).is_some_and(Token::is_ident) && tokens.get(i + 2).is_some_and(|n| n.is(":")) {
            let end = (i + 3..tokens.len()).find(|&j| tokens[j].is("=") || tokens[j].is(";")).unwrap_or(tokens.len());
            if let Some(shape) = array_shape_in_ty(&tokens[i + 3..end], &growing, &aliases) {
                globals.insert(tokens[i + 1].text.clone(), shape);
            }
        }
    }
    (aliases, fields, globals)
}

pub fn lint_with_scope(
    program: &Program,
    tokens: &[Token],
    prod: Option<&[Token]>,
    marks: &BTreeSet<u32>,
    only_fns: Option<&BTreeSet<String>>,
) -> Result<Report> {
    let shapes = shapes(program, tokens, prod)?;
    let has_codes = !program.codes.is_empty() && !program.records.is_empty();
    if shapes.is_empty() && !has_codes {
        return Ok(Report { shapes, ..Report::default() });
    }
    let values = values(&consts(tokens), &BTreeMap::new());
    let shape_names: BTreeSet<&String> = shapes.iter().map(|s| &s.name).collect();
    let marked = not_shape_consts(tokens);
    let model_only = model_only_fns(tokens);
    if let Some((name, line)) = marked.iter().find(|(n, _)| shape_names.contains(n)) {
        let s = shapes.iter().find(|s| &s.name == name).unwrap();
        return Err(Error::at(*line, format!("`{name}` is `#[not_shape]`, and production makes it {} where the model has {}: it is a shape. Remove the attribute", s.prod, s.model)));
    }
    let (type_array_shapes, field_shapes, global_array_shapes) = collect_array_shapes(program, tokens, &shapes);
    let plain = values.into_iter().filter(|(name, _)| !shape_names.contains(name)).collect();
    let mut linter = Linter {
        shapes: &shapes,
        codes: &program.codes,
        records: &program.records,
        type_array_shapes,
        field_shapes,
        global_array_shapes,
        plain,
        function: String::new(),
        found: Vec::new(),
        not_shape: marked.iter().map(|(n, _)| n.clone()).collect(),
        marks,
        via: None,
        suppressed: Vec::new(),
        used_consts: BTreeSet::new(),
        used_lines: BTreeSet::new(),
    };
    // What a `record` writes: its fit checks compare with the field's largest value, which is the
    // field's width, not the model's shape.
    let generated: BTreeSet<String> = program
        .records
        .iter()
        .flat_map(|r| {
            let p = r.prefix();
            let fields = r.fields.iter().flat_map(|f| [format!("{p}_{}", f.name), format!("{p}_set_{}", f.name)]).collect::<Vec<_>>();
            [format!("{p}_pack"), format!("{p}_fits"), format!("{p}_unpack")].into_iter().chain(fields)
        })
        .collect();
    for item in &program.rust_items {
        if item.keyword != "fn"
            || item.only == Some(Only::Model)
            || item.name.as_ref().is_some_and(|n| generated.contains(n) || model_only.contains(n))
        {
            continue;
        }
        if let Some(allowed) = only_fns {
            if !item.name.as_ref().is_some_and(|n| allowed.contains(n)) {
                continue;
            }
        }
        linter.function = item.name.clone().unwrap_or_default();
        linter.function(&item.body);
    }
    let mut warnings: Vec<(u32, String)> = Vec::new();
    if only_fns.is_none() {
        for (name, line) in &marked {
            if !linter.used_consts.contains(name) {
                warnings.push((*line, format!("`#[not_shape]` on `{name}` suppresses nothing: no bound the lint reads is `{name}`. Remove the attribute")));
            }
        }
        for &line in marks {
            if !linter.used_lines.contains(&line) {
                warnings.push((line, "`// not_shape` suppresses nothing: the lint finds no bound on this line. Remove the comment".into()));
            }
        }
        warnings.extend(const_family_warnings(program, tokens, &shape_names, &linter.not_shape));
    }
    warnings.sort();
    let Linter { mut found, mut suppressed, .. } = linter;
    found.sort_by_key(|f| f.line);
    suppressed.sort_by_key(|(f, _)| f.line);
    Ok(Report { shapes, found, suppressed, warnings })
}

fn const_family_warnings(
    program: &Program,
    tokens: &[Token],
    shape_names: &BTreeSet<&String>,
    not_shape: &BTreeSet<String>,
) -> Vec<(u32, String)> {
    let mut skip: BTreeSet<String> = program
        .codes
        .iter()
        .flat_map(|c| {
            let p = c.prefix().to_uppercase();
            c.entries.iter().map(move |(n, _)| format!("{p}_{n}"))
        })
        .collect();
    for n in &program.names {
        for (_, suf) in &n.entries {
            skip.insert(format!("{}_{suf}", n.prefix));
        }
        skip.insert(format!("{}_COUNT", n.prefix));
    }
    for r in &program.records {
        let p = r.prefix().to_uppercase();
        for f in &r.fields {
            let fn_up = f.name.to_uppercase();
            skip.insert(format!("{p}_{fn_up}_SHIFT"));
            skip.insert(format!("{p}_{fn_up}_BITS"));
            skip.insert(format!("{p}_{fn_up}_MAX"));
            skip.insert(format!("{p}_{fn_up}_MASK"));
        }
    }
    let items = consts(tokens);
    let vals = values(&items, &BTreeMap::new());
    let mut groups: BTreeMap<String, Vec<(u32, String, u64)>> = BTreeMap::new();
    for (name, _, line) in &items {
        if name.starts_with("__") || skip.contains(name) || shape_names.contains(name) || not_shape.contains(name) {
            continue;
        }
        let Some(&val) = vals.get(name) else { continue };
        if val > 255 {
            continue;
        }
        let Some((prefix, suffix)) = name.split_once('_') else { continue };
        if prefix.is_empty()
            || suffix.is_empty()
            || !prefix.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit())
        {
            continue;
        }
        groups.entry(prefix.to_owned()).or_default().push((*line, name.clone(), val));
    }
    let mut out = Vec::new();
    for (prefix, entries) in groups {
        if entries.len() < 3 {
            continue;
        }
        let unique: BTreeSet<u64> = entries.iter().map(|(_, _, v)| *v).collect();
        if unique.len() != entries.len() {
            continue;
        }
        let line = entries[0].0;
        let names: Vec<&str> = entries.iter().map(|(_, n, _)| n.as_str()).collect();
        let lower = prefix.to_ascii_lowercase();
        let mut chars = lower.chars();
        let camel = chars.next().map(|c| c.to_ascii_uppercase().to_string() + chars.as_str()).unwrap_or_default();
        out.push((
            line,
            format!(
                "const-family: `{}` share prefix `{prefix}_` with distinct values; consider `codes {camel}: u64 {{ .. }}` or `danger emit --abi cpp --enum {prefix}`",
                names.join("`, `")
            ),
        ));
    }
    out
}

fn scope_fn_names(main_path: &Path, only_files: &[String]) -> std::result::Result<BTreeSet<String>, String> {
    let mut allowed = BTreeSet::new();
    let base = main_path.parent().unwrap_or_else(|| Path::new("."));
    for raw in only_files {
        let direct = Path::new(raw);
        let path = if direct.exists() { direct.to_path_buf() } else { base.join(raw) };
        let text = std::fs::read_to_string(&path).map_err(|e| format!("cannot read {raw}: {e}"))?;
        let tokens = crate::lexer::lex(&text).map_err(|e| crate::located(&path.display().to_string(), &text, e))?;
        let program = crate::parser::parse(tokens).map_err(|e| crate::located(&path.display().to_string(), &text, e))?;
        crate::deprecations::record(&path.display().to_string(), &program.deprecations);
        let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or_default();
        for item in &program.rust_items {
            if item.keyword == "fn" {
                if let Some(name) = &item.name {
                    allowed.insert(name.clone());
                    if !stem.is_empty() {
                        allowed.insert(format!("{stem}__{name}"));
                    }
                }
            }
        }
    }
    Ok(allowed)
}

pub(crate) fn run(options: &[std::ffi::OsString]) -> std::result::Result<ExitCode, String> {
    let args: Vec<String> = options.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    let mut file = None;
    let mut prod = None;
    let mut only_files = Vec::new();
    let mut json = false;
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--prod" => prod = Some(it.next().ok_or("--prod takes a file of the production values of the shape's constants")?.clone()),
            "--only" => only_files.push(it.next().ok_or("--only takes a .dg file whose functions to lint")?.clone()),
            "--json" | "--brief" => json = true,
            a if a.starts_with('-') => return Err(format!("unknown option `{a}`. See `danger help lint`.")),
            a => {
                if file.replace(a.to_owned()).is_some() {
                    return Err("danger lint takes one .dg file".into());
                }
            }
        }
    }
    let file = file.ok_or("usage: danger lint FILE.dg [--prod SHAPE.dg] [--only FILE.dg].. [--json]")?;
    let path = Path::new(&file);
    let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {file}: {e}"))?;
    let at = |e: Error| crate::located(&file, &text, e);
    let tokens = crate::imports::resolve(crate::lexer::lex(&text).map_err(at)?, path).map_err(at)?;
    let program = crate::parser::parse(tokens.clone()).map_err(at)?;
    crate::deprecations::record(&file, &program.deprecations);
    let (tokens, _) = crate::fresh::expand(tokens).map_err(at)?;
    let (tokens, codes) = crate::codes::expand(tokens).map_err(at)?;
    let (tokens, _) = crate::names::expand(tokens).map_err(at)?;
    let (tokens, _) = expand(crate::records::expand(tokens, &codes).map_err(at)?.0).map_err(at)?;
    let prod_tokens = match &prod {
        Some(p) => Some(crate::lexer::lex(&std::fs::read_to_string(p).map_err(|e| format!("cannot read {p}: {e}"))?).map_err(|e| format!("{p}: {e}"))?),
        None => None,
    };
    let only_fns = if only_files.is_empty() { None } else { Some(scope_fn_names(path, &only_files)?) };
    let marks = marked_lines(&text);
    let Report { shapes, found, suppressed, warnings } = lint_with_scope(&program, &tokens, prod_tokens.as_deref(), &marks, only_fns.as_ref()).map_err(at)?;
    if shapes.is_empty() && program.codes.is_empty() {
        return Err(format!("{file} declares no shape parameter: write `shape NAME: u64 = MODEL prod PROD;`, or give the production values with --prod FILE"));
    }
    let q = crate::cli::quoted;
    if json {
        let shapes_json: Vec<String> = shapes.iter().map(|s| format!("{{\"name\":{},\"model\":{},\"prod\":{},\"declared\":{}}}", q(&s.name), s.model, s.prod, s.declared)).collect();
        let found_json: Vec<String> = found
            .iter()
            .map(|f| format!("{{\"line\":{},\"function\":{},\"rule\":{},\"message\":{}}}", f.line, q(&f.function), q(f.rule), q(&f.message)))
            .collect();
        let warnings_json: Vec<String> = warnings.iter().map(|(l, m)| format!("{{\"at\":{l},\"warning\":{}}}", q(m))).collect();
        crate::cli::brief::emit(&format!(
            "{{\"version\":1,\"command\":\"lint\",\"input\":{},\"exit_code\":{},\"shapes\":[{}],\"findings\":[{}],\"suppressed\":{},\"warnings\":[{}]}}",
            q(&file),
            u8::from(!found.is_empty()),
            shapes_json.join(","),
            found_json.join(","),
            suppressed.len(),
            warnings_json.join(",")
        ));
    } else {
        let declared: Vec<String> = shapes.iter().filter(|s| s.declared).map(|s| format!("{} {} (prod {})", s.name, s.model, s.prod)).collect();
        println!("shape: {}; {} constants follow from it", declared.join(", "), shapes.iter().filter(|s| !s.declared).count());
        for f in &found {
            println!("{file}:{}: {} in `{}`: {}", f.line, f.rule, f.function, f.message);
        }
        for (line, message) in &warnings {
            eprintln!("{file}:{line}: warning: {message}");
        }
        let by_const = suppressed.iter().filter(|(_, c)| c.is_some()).count();
        let marked = if suppressed.is_empty() && warnings.is_empty() {
            String::new()
        } else {
            format!("; {} suppressed as not_shape ({} by `#[not_shape]` constants, {} by `// not_shape` lines)", suppressed.len(), by_const, suppressed.len() - by_const)
        };
        println!("{} finding{}{marked}", found.len(), if found.len() == 1 { "" } else { "s" });
    }
    Ok(if found.is_empty() { ExitCode::SUCCESS } else { ExitCode::from(1) })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literals_read_as_rust_reads_them() {
        assert_eq!(int_value("4usize"), Some(4));
        assert_eq!(int_value("0x1f_u64"), Some(31));
        assert_eq!(int_value("1_000"), Some(1000));
        assert_eq!(int_value("3.5"), None);
    }

    #[test]
    fn constants_computed_from_a_shape_are_shapes_too() {
        let source = "const SL: usize = 6;\nconst NX: u64 = 8;\nconst OW: usize = 1 + 16 + 4 * SL;\nconst K: u64 = 3;\nfn f() {}";
        let prod = crate::lexer::lex("const SL: usize = 95;\nconst NX: u64 = 64;").unwrap();
        let tokens = crate::lexer::lex(source).unwrap();
        let program = crate::parser::parse(tokens.clone()).unwrap();
        let shapes = shapes(&program, &tokens, Some(&prod)).unwrap();
        let ow = shapes.iter().find(|s| s.name == "OW").unwrap();
        assert_eq!((ow.model, ow.prod, ow.declared), (41, 397, false));
        assert!(shapes.iter().all(|s| s.name != "K"));
    }

    #[test]
    fn a_records_fit_checks_are_its_widths_not_a_shape() {
        // `a: u1` checks `a <= 1`, a bound that stops at 2, the model's NH; it is the field's width.
        let source = "pub const NH: u64 = 2;\nrecord R packs u64 { a: u1, b: u8 }\npub fn f(x: u64) -> u64 { r_pack(x & 1, 0) }\npub fn g(h: u64) -> bool { h <= 1 }\n";
        let prod = crate::lexer::lex("pub const NH: u64 = 64;").unwrap();
        let tokens = crate::lexer::lex(source).unwrap();
        let program = crate::parser::parse(tokens.clone()).unwrap();
        let (tokens, codes) = crate::codes::expand(tokens).unwrap();
        let (tokens, _) = expand(crate::records::expand(tokens, &codes).unwrap().0).unwrap();
        let report = lint(&program, &tokens, Some(&prod), &BTreeSet::new()).unwrap();
        let functions: Vec<&str> = report.found.iter().map(|f| f.function.as_str()).collect();
        // The same bound written by hand is still found.
        assert_eq!(functions, vec!["g"], "{:?}", report.found.iter().map(|f| &f.message).collect::<Vec<_>>());
    }
}
