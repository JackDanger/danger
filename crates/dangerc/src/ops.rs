use crate::ast::*;
use crate::diag::{Error, Result};
use crate::lexer::{pretty, Kind, Token};
use crate::rename::{group_end, leaves};
use crate::sugar::{split_top, toks};

const OP_WORDS: &[&str] = &["load", "store", "swap", "fetch", "cas", "cas_weak"];

const V2_RMW_WORDS: &[&str] = &["fetch_add", "fetch_sub", "fetch_or", "fetch_and"];

/// Whether an operation starts at `tokens[i]`: one of the words, then an identifier, `self` or `@`,
/// and not a method call or a path segment.
pub fn starts_op(tokens: &[Token], i: usize) -> bool {
    let t = &tokens[i];
    t.is_ident()
        && OP_WORDS.contains(&t.text.as_str())
        && tokens.get(i + 1).is_some_and(|n| {
            (n.is_ident() && !matches!(n.text.as_str(), "as" | "if" | "else" | "in")) || n.is("@")
        })
        && !(i > 0 && (tokens[i - 1].is(".") || tokens[i - 1].is("::")))
}

fn opens(t: &Token) -> bool {
    t.kind == Kind::Punct && matches!(t.text.as_str(), "(" | "[" | "{")
}

fn closes(t: &Token) -> bool {
    t.kind == Kind::Punct && matches!(t.text.as_str(), ")" | "]" | "}")
}

fn ends_operand(t: &Token) -> bool {
    t.kind == Kind::Punct && matches!(t.text.as_str(), ";" | "," | ")" | "]" | "}" | "{")
}

/// The operand that starts at `tokens[*at]`: everything up to a terminator at depth 0, or up to
/// `stop` when given.
fn operand(
    tokens: &[Token],
    at: &mut usize,
    stop: Option<&str>,
    line: u32,
    what: &str,
) -> Result<Tokens> {
    let start = *at;
    let mut depth = 0i32;
    while let Some(t) = tokens.get(*at) {
        if depth == 0 && (stop.is_some_and(|s| t.is(s)) || (stop.is_none() && ends_operand(t))) {
            break;
        }
        if depth == 0 && stop.is_some() && ends_operand(t) && !t.is("{") {
            break;
        }
        if depth == 0 && starts_block_expression(tokens, *at) {
            if let Some(end) = block_expression_end(tokens, *at) {
                *at = end;
                continue;
            }
        }
        if opens(t) {
            depth += 1;
        } else if closes(t) {
            depth -= 1;
        }
        *at += 1;
    }
    if *at == start {
        return Err(Error::at(line, format!("{what} needs an expression")));
    }
    Ok(tokens[start..*at].to_vec())
}

fn ordering(tokens: &[Token], at: &mut usize, line: u32) -> Result<Ordering> {
    let word = tokens.get(*at).map(|t| t.text.clone()).unwrap_or_default();
    let order = Ordering::parse(&word).ok_or_else(|| {
        Error::at(
            line,
            format!(
                "`@{word}` is not an ordering: write relaxed, acquire, release, acqrel or seqcst"
            ),
        )
    })?;
    *at += 1;
    Ok(order)
}

fn place(tokens: &[Token], at: &mut usize, line: u32) -> Result<Place> {
    let Some(name) = tokens.get(*at).filter(|t| t.is_ident()) else {
        return Err(Error::at(
            line,
            "an operation needs a place: a `shared` item, or an element of a `shared` array",
        ));
    };
    let name = name.text.clone();
    *at += 1;
    let mut index = None;
    if tokens.get(*at).is_some_and(|t| t.is("[")) {
        let open = *at;
        let mut depth = 0;
        loop {
            let Some(t) = tokens.get(*at) else {
                return Err(Error::at(line, "unclosed `[` in a place"));
            };
            if opens(t) {
                depth += 1;
            } else if closes(t) {
                depth -= 1;
            }
            *at += 1;
            if depth == 0 {
                break;
            }
        }
        index = Some(tokens[open + 1..*at - 1].to_vec());
    }
    let deeper = tokens.get(*at).is_some_and(|t| {
        t.is("[") || (t.is(".") && !tokens.get(*at + 2).is_some_and(|n| n.is("(")))
    });
    if deeper {
        return Err(Error::at(
            line,
            format!("`{name}`: in the prototype a place is a `shared` item or one element of a `shared` array"),
        ));
    }
    Ok(Place { name, index })
}

fn expect(tokens: &[Token], at: &mut usize, text: &str, line: u32, hint: &str) -> Result<()> {
    if tokens.get(*at).is_some_and(|t| t.is(text)) {
        *at += 1;
        Ok(())
    } else {
        let found = tokens
            .get(*at)
            .map_or("the end of the statement".to_string(), |t| {
                format!("`{}`", t.text)
            });
        Err(Error::at(
            line,
            format!("expected `{text}`, found {found}: {hint}"),
        ))
    }
}

/// Parses the operation at `tokens[start]`, and returns it with the index just past it.
pub fn parse_op(tokens: &[Token], start: usize, line: u32) -> Result<(Op, usize)> {
    let word = tokens[start].text.clone();
    let mut at = start + 1;
    let mut orders = Vec::new();
    if tokens.get(at).is_some_and(|t| t.is("@")) {
        at += 1;
        orders.push(ordering(tokens, &mut at, line)?);
        if tokens.get(at).is_some_and(|t| t.is("/")) {
            at += 1;
            orders.push(ordering(tokens, &mut at, line)?);
        }
    }
    if orders.len() == 2 && !word.starts_with("cas") {
        return Err(Error::at(
            line,
            format!("only `cas` takes two orderings (success/failure), not `{word}`"),
        ));
    }
    let order = orders.first().copied().unwrap_or(Ordering::SeqCst);
    let place = place(tokens, &mut at, line)?;
    let op = match word.as_str() {
        "load" => {
            if matches!(order, Ordering::Release | Ordering::AcqRel) {
                return Err(Error::at(
                    line,
                    format!(
                        "a load cannot be `@{}`: it has no store to release",
                        order.word()
                    ),
                ));
            }
            let until = if tokens.get(at).is_some_and(|t| t.is("until")) {
                at += 1;
                expect(
                    tokens,
                    &mut at,
                    "|",
                    line,
                    "`load S until |v| COND` names the loaded value",
                )?;
                let Some(name) = tokens.get(at).filter(|t| t.is_ident()) else {
                    return Err(Error::at(
                        line,
                        "`load S until |v| COND` names the loaded value",
                    ));
                };
                let name = name.text.clone();
                at += 1;
                expect(
                    tokens,
                    &mut at,
                    "|",
                    line,
                    "`load S until |v| COND` names the loaded value",
                )?;
                let cond = operand(tokens, &mut at, None, line, "`until`")?;
                Some((name, cond))
            } else {
                None
            };
            Op::Load {
                place,
                order,
                until,
            }
        }
        "store" | "swap" => {
            if word == "store" && matches!(order, Ordering::Acquire | Ordering::AcqRel) {
                return Err(Error::at(
                    line,
                    format!(
                        "a store cannot be `@{}`: it has no load to acquire",
                        order.word()
                    ),
                ));
            }
            expect(
                tokens,
                &mut at,
                "=",
                line,
                &format!("v3 writes `{word} S = VALUE`"),
            )?;
            let value = operand(tokens, &mut at, None, line, &format!("`{word}`"))?;
            if word == "store" {
                Op::Store {
                    place,
                    order,
                    value,
                }
            } else {
                Op::Swap {
                    place,
                    order,
                    value,
                }
            }
        }
        "fetch" => {
            let kind = tokens
                .get(at)
                .and_then(|t| FetchOp::parse(&t.text))
                .ok_or_else(|| {
                    Error::at(
                        line,
                        "`fetch` takes one of `+=`, `-=`, `&=`, `|=`, `^=`: `fetch S += VALUE`",
                    )
                })?;
            at += 1;
            let value = operand(tokens, &mut at, None, line, "`fetch`")?;
            Op::Fetch {
                place,
                order,
                kind,
                value,
            }
        }
        _ => {
            expect(tokens, &mut at, ":", line, "v3 writes `cas S: OLD => NEW`")?;
            let old = operand(tokens, &mut at, Some("=>"), line, "`cas`'s expected value")?;
            expect(tokens, &mut at, "=>", line, "v3 writes `cas S: OLD => NEW`")?;
            let new = operand(tokens, &mut at, None, line, "`cas`'s new value")?;
            let failure = orders.get(1).copied().unwrap_or(order.implied_failure());
            if matches!(failure, Ordering::Release | Ordering::AcqRel) {
                return Err(Error::at(
                    line,
                    format!(
                        "a `cas` cannot fail with `@{}`: a failed cas only loads",
                        failure.word()
                    ),
                ));
            }
            Op::Cas {
                place,
                success: order,
                failure,
                weak: word == "cas_weak",
                old,
                new,
            }
        }
    };
    Ok((op, at))
}

const KEYWORDS_BEFORE_OPERANDS: &[&str] = &[
    "return", "break", "move", "in", "if", "else", "match", "while", "mut", "ref", "let", "as",
];

const SEPARATORS: &[&str] = &[
    ",", ";", "=>", "..", "..=", "=", "+=", "-=", "*=", "/=", "%=", "^=", "&=", "|=", "<<=", ">>=",
];

/// The index past `if .. { } else { }`, `match .. { }` or another block expression that starts at
/// `tokens[start]`, or `None` when no block follows.
pub fn block_expression_end(tokens: &[Token], start: usize) -> Option<usize> {
    let mut at = start + 1;
    loop {
        while !tokens.get(at)?.is("{") {
            at = if opens(&tokens[at]) {
                group_end(tokens, at)
            } else {
                at + 1
            };
        }
        at = group_end(tokens, at);
        if !(tokens[start].is("if") && tokens.get(at).is_some_and(|t| t.is("else"))) {
            return Some(at);
        }
        at += 1;
    }
}

fn starts_block_expression(tokens: &[Token], i: usize) -> bool {
    matches!(
        tokens[i].text.as_str(),
        "if" | "match" | "loop" | "while" | "for" | "unsafe"
    ) && tokens[i].is_ident()
        && !(i > 0 && tokens[i - 1].is("."))
}

/// A piece of an expression at bracket depth 0.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Piece {
    Op,
    Call,
    Group,
    Closure,
    Block,
    Token,
}

/// Hoists every operation out of an expression, in evaluation order, into `let __dg_op_N = OP;`
/// statements that run first, and returns them with the expression rewritten to use the
/// temporaries. Hoisting is sound because nothing a thread computes locally is visible to another
/// thread. An operation on the right of `&&` or `||` is hoisted into an `if` on the left side, so
/// it runs exactly when Rust would run it; one that a block or a closure might skip is refused.
pub struct Hoister<'a> {
    pub host: &'a mut dyn Host,
    pub line: u32,
}

/// What hoisting needs from the parser: fresh names, and calls to functions that contain
/// operations.
pub trait Host {
    fn fresh(&mut self) -> usize;
    /// Whether `tokens[i]` starts a call to a function that contains an operation.
    fn call_at(&self, tokens: &[Token], i: usize) -> bool;
    /// Inlines a call, appending its statements to `temps`, and returns the tokens of its value; or
    /// `None` when the call must stay as it is.
    fn call(
        &mut self,
        name: &Token,
        arguments: Vec<Tokens>,
        line: u32,
        temps: &mut Vec<Stmt>,
    ) -> Result<Option<Tokens>>;
    /// Whether code being parsed is inside a function that `?` may return from.
    fn returns_early(&self) -> bool;
    /// Inlines `value?`, as `call` does.
    fn question(&mut self, value: Tokens, line: u32, temps: &mut Vec<Stmt>) -> Result<Tokens>;
}

impl Hoister<'_> {
    pub fn hoist(&mut self, tokens: &[Token]) -> Result<(Vec<Stmt>, Tokens)> {
        let mut temps = Vec::new();
        let out = self.expression(tokens, &mut temps)?;
        Ok((temps, out))
    }

    fn operation<'t>(&self, tokens: &'t [Token]) -> Option<&'t Token> {
        let question = || {
            leaves(tokens)
                .filter(|(_, t)| t.is("?") && self.host.returns_early())
                .map(|(_, t)| t)
        };
        (0..tokens.len())
            .find(|i| starts_op(tokens, *i) || self.host.call_at(tokens, *i))
            .map(|i| &tokens[i])
            .or_else(question)
    }

    fn unconditional(&self, tokens: &[Token], place: &str) -> Result<Tokens> {
        match self.operation(tokens) {
            Some(t) => Err(Error::at(
                t.line,
                format!("`{}` sits inside {place} in an expression, so it might not run: make it its own statement, in an arm of an `if` or `match` statement", t.text),
            )),
            None => Ok(pure(tokens)),
        }
    }

    fn temporary(&mut self, prefix: &str) -> Token {
        Token {
            kind: Kind::Ident,
            text: format!("{prefix}_{}", self.host.fresh()),
            line: self.line,
        }
    }

    fn bind(
        &self,
        name: &Token,
        ty: Option<&str>,
        mutable: bool,
        source: String,
        rhs: Rhs,
    ) -> Stmt {
        let ty = ty.map(|t| toks(t, self.line));
        Stmt {
            line: self.line,
            source,
            kind: StmtKind::Let {
                name: name.text.clone(),
                ty,
                mutable,
                aux: false,
                rhs,
            },
        }
    }

    /// The pieces of `tokens` at depth 0. `|` and `||` open a closure only where an operand is
    /// expected; elsewhere they are operators.
    fn pieces(&self, tokens: &[Token]) -> Result<Vec<(Piece, usize, usize)>> {
        let mut out = Vec::new();
        let mut i = 0;
        let mut after_operand = false;
        while i < tokens.len() {
            let t = &tokens[i];
            let (piece, end) = if starts_op(tokens, i) {
                (Piece::Op, parse_op(tokens, i, self.line)?.1)
            } else if self.host.call_at(tokens, i) {
                (Piece::Call, group_end(tokens, i + 1))
            } else if opens(t) {
                (Piece::Group, group_end(tokens, i))
            } else if !after_operand && (t.is("|") || t.is("||")) {
                let mut end = i + 1;
                while end < tokens.len() && !tokens[end].is(",") && !tokens[end].is(";") {
                    end = if tokens[end].is("|")
                        && t.is("|")
                        && !tokens[i + 1..end].iter().any(|x| x.is("|"))
                    {
                        end + 1
                    } else if opens(&tokens[end]) {
                        group_end(tokens, end)
                    } else {
                        end + 1
                    };
                }
                (Piece::Closure, end)
            } else if let Some(end) = starts_block_expression(tokens, i)
                .then(|| block_expression_end(tokens, i))
                .flatten()
            {
                (Piece::Block, end)
            } else {
                (Piece::Token, i + 1)
            };
            after_operand = piece != Piece::Token
                || t.kind == Kind::Literal
                || (t.is_ident() && !KEYWORDS_BEFORE_OPERANDS.contains(&t.text.as_str()))
                || t.is("?")
                || t.is(">");
            let binary = matches!(t.text.as_str(), "&&" | "||");
            if piece == Piece::Token && binary && out.is_empty() {
                out.push((Piece::Group, i, i + 1));
            } else {
                out.push((piece, i, end));
            }
            i = end;
        }
        Ok(out)
    }

    /// Splits `tokens` where `separates` holds for a token at depth 0. A part and the separator
    /// before it alternate in the result.
    fn split<'t>(
        &self,
        tokens: &'t [Token],
        separates: impl Fn(Option<&Token>, &Token) -> bool,
    ) -> Result<Vec<&'t [Token]>> {
        let mut parts = Vec::new();
        let mut start = 0;
        for (piece, i, end) in self.pieces(tokens)? {
            if piece == Piece::Token && separates(i.checked_sub(1).map(|j| &tokens[j]), &tokens[i])
            {
                parts.push(&tokens[start..i]);
                parts.push(&tokens[i..end]);
                start = end;
            }
        }
        parts.push(&tokens[start..]);
        Ok(parts)
    }

    fn expression(&mut self, tokens: &[Token], temps: &mut Vec<Stmt>) -> Result<Tokens> {
        for (t, next) in tokens.iter().zip(tokens.iter().skip(1)) {
            if t.is_ident() && V2_RMW_WORDS.contains(&t.text.as_str()) && next.is_ident() {
                return Err(Error::at(
                    t.line,
                    format!(
                        "v2's `{} S, V` is `fetch S {}= V` in v3",
                        t.text,
                        rmw_symbol(&t.text)
                    ),
                ));
            }
        }
        if self.operation(tokens).is_none() {
            return Ok(pure(tokens));
        }
        let mut out = Vec::new();
        for (k, part) in self
            .split(tokens, |_, t| SEPARATORS.contains(&t.text.as_str()))?
            .into_iter()
            .enumerate()
        {
            if k % 2 == 1 {
                out.extend(part.iter().cloned());
            } else {
                out.extend(self.short_circuit(part, temps)?);
            }
        }
        Ok(out)
    }

    /// `A && B`, where `B` contains an operation, becomes `let mut s = A; if s { s = B; }`, with
    /// `B`'s operations inside the `if`; `||` tests `!s`.
    fn short_circuit(&mut self, tokens: &[Token], temps: &mut Vec<Stmt>) -> Result<Tokens> {
        if self.operation(tokens).is_none() {
            return Ok(pure(tokens));
        }
        for operator in ["||", "&&"] {
            let binary = |before: Option<&Token>, t: &Token| {
                let unary = before.is_none_or(|b| {
                    b.kind == Kind::Punct && !matches!(b.text.as_str(), ")" | "]" | "}" | "?" | ">")
                });
                t.is(operator) && !unary
            };
            let parts: Vec<&[Token]> = self.split(tokens, binary)?.into_iter().step_by(2).collect();
            let Some(first) = (1..parts.len()).find(|k| self.operation(parts[*k]).is_some()) else {
                if parts.len() == 1 {
                    continue;
                }
                let mut out = self.short_circuit(parts[0], temps)?;
                out.extend(pure(&tokens[parts[0].len()..]));
                return Ok(out);
            };
            let joined = |parts: &[&[Token]]| -> Tokens {
                let mut out: Tokens = Vec::new();
                for (k, part) in parts.iter().enumerate() {
                    if k > 0 {
                        out.extend(toks(operator, self.line));
                    }
                    out.extend(part.iter().cloned());
                }
                out
            };
            let mut groups = vec![joined(&parts[..first])];
            let mut start = first;
            for k in first + 1..=parts.len() {
                if k == parts.len() || self.operation(parts[k]).is_some() {
                    groups.push(joined(&parts[start..k]));
                    start = k;
                }
            }
            let source = pretty(tokens);
            let left = self.short_circuit(&groups[0], temps)?;
            let so_far = self.temporary("__dg_sc");
            let assign = |value: Tokens, line: u32| {
                let mut code = vec![so_far.clone()];
                code.extend(toks("=", line));
                code.extend(value);
                code.extend(toks(";", line));
                Stmt {
                    line,
                    source: source.clone(),
                    kind: StmtKind::Rust(code),
                }
            };
            temps.push(self.bind(&so_far, Some("bool"), true, source.clone(), Rhs::Expr(left)));
            for group in &groups[1..] {
                let mut then = Vec::new();
                let value = self.short_circuit(group, &mut then)?;
                then.push(assign(value, self.line));
                let mut cond = if operator == "||" {
                    toks("!", self.line)
                } else {
                    Vec::new()
                };
                cond.push(so_far.clone());
                temps.push(Stmt {
                    line: self.line,
                    source: source.clone(),
                    kind: StmtKind::If {
                        cond,
                        then,
                        otherwise: None,
                    },
                });
            }
            let result = self.temporary("__dg_op");
            temps.push(self.bind(
                &result,
                Some("bool"),
                false,
                source.clone(),
                Rhs::Expr(vec![so_far.clone()]),
            ));
            temps.push(assign(toks("false", self.line), self.line));
            return Ok(vec![result]);
        }
        self.operands(tokens, temps)
    }

    /// An expression with no operator that short-circuits at depth 0.
    fn operands(&mut self, tokens: &[Token], temps: &mut Vec<Stmt>) -> Result<Tokens> {
        let mut out = Vec::new();
        for (piece, i, end) in self.pieces(tokens)? {
            let part = &tokens[i..end];
            match piece {
                Piece::Op => {
                    let (op, _) = parse_op(tokens, i, self.line)?;
                    let op = self.hoist_operands(op, temps)?;
                    let name = self.temporary("__dg_op");
                    temps.push(self.bind(&name, None, false, pretty(part), Rhs::Op(op)));
                    out.push(name);
                }
                Piece::Call => {
                    let arguments = split_top(&part[2..part.len() - 1], ",")
                        .into_iter()
                        .filter(|a| !a.is_empty())
                        .collect();
                    match self.host.call(&part[0], arguments, self.line, temps)? {
                        Some(value) => out.extend(value),
                        None => {
                            out.extend(part[..2].iter().cloned());
                            out.extend(self.expression(&part[2..part.len() - 1], temps)?);
                            out.push(part[part.len() - 1].clone());
                        }
                    }
                }
                Piece::Token if part[0].is("?") && self.host.returns_early() => {
                    let value = out.split_off(postfix_start(&out));
                    out.extend(self.host.question(value, self.line, temps)?);
                }
                Piece::Group if part[0].is("{") => out.extend(self.unconditional(part, "braces")?),
                Piece::Group if part.len() > 1 => {
                    out.push(part[0].clone());
                    out.extend(self.expression(&part[1..part.len() - 1], temps)?);
                    out.push(part[part.len() - 1].clone());
                }
                Piece::Closure => out.extend(self.unconditional(part, "a closure")?),
                Piece::Block => {
                    let open = (1..part.len())
                        .find(|k| part[*k].is("{"))
                        .unwrap_or(part.len());
                    let once = part[0].is("if") || part[0].is("match");
                    let chained = part[1..open].first().is_some_and(|t| t.is("let"))
                        && split_top(&part[1..open], "&&").len() > 1;
                    if once && !chained {
                        out.push(part[0].clone());
                        out.extend(self.expression(&part[1..open], temps)?);
                        out.extend(self.unconditional(&part[open..], "braces")?);
                    } else {
                        out.extend(self.unconditional(part, "a condition or a block")?);
                    }
                }
                Piece::Token
                    if part[0].is("choose") && tokens.get(end).is_some_and(|n| n.is("(")) =>
                {
                    out.extend(pure(&tokens[i..end + 1]).drain(..1))
                }
                Piece::Group | Piece::Token => out.extend(part.iter().cloned()),
            }
        }
        Ok(out)
    }

    fn hoist_operands(&mut self, op: Op, temps: &mut Vec<Stmt>) -> Result<Op> {
        let mut place_of = |place: Place, temps: &mut Vec<Stmt>| -> Result<Place> {
            let index = place
                .index
                .map(|index| self.expression(&index, temps))
                .transpose()?;
            Ok(Place {
                name: place.name,
                index,
            })
        };
        Ok(match op {
            Op::Load {
                place,
                order,
                until,
            } => {
                if let Some((_, cond)) = &until {
                    if (0..cond.len()).any(|i| starts_op(cond, i)) {
                        return Err(Error::at(
                            self.line,
                            "a `load .. until` condition may not contain an operation",
                        ));
                    }
                }
                Op::Load {
                    place: place_of(place, temps)?,
                    order,
                    until,
                }
            }
            Op::Store {
                place,
                order,
                value,
            } => {
                let place = place_of(place, temps)?;
                Op::Store {
                    place,
                    order,
                    value: self.expression(&value, temps)?,
                }
            }
            Op::Swap {
                place,
                order,
                value,
            } => {
                let place = place_of(place, temps)?;
                Op::Swap {
                    place,
                    order,
                    value: self.expression(&value, temps)?,
                }
            }
            Op::Fetch {
                place,
                order,
                kind,
                value,
            } => {
                let place = place_of(place, temps)?;
                Op::Fetch {
                    place,
                    order,
                    kind,
                    value: self.expression(&value, temps)?,
                }
            }
            Op::Cas {
                place,
                success,
                failure,
                weak,
                old,
                new,
            } => {
                let place = place_of(place, temps)?;
                let old = self.expression(&old, temps)?;
                let new = self.expression(&new, temps)?;
                Op::Cas {
                    place,
                    success,
                    failure,
                    weak,
                    old,
                    new,
                }
            }
            other => other,
        })
    }

    /// An expression that must not contain an operation, such as a guard.
    pub fn forbid(&mut self, tokens: &[Token], what: &str) -> Result<Tokens> {
        match self.operation(tokens) {
            Some(t) => Err(Error::at(
                t.line,
                format!("{what} may not contain an operation: it must not interleave"),
            )),
            None => self.expression(tokens, &mut Vec::new()),
        }
    }
}

/// Where the operand of a postfix `?` at the end of `tokens` starts.
fn postfix_start(tokens: &[Token]) -> usize {
    let mut at = tokens.len();
    loop {
        while at > 0 && closes(&tokens[at - 1]) {
            let mut depth = 0;
            while at > 0 {
                at -= 1;
                if closes(&tokens[at]) {
                    depth += 1;
                } else if opens(&tokens[at]) {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
            }
        }
        if at > 0 && tokens[at - 1].is("!") {
            at -= 1;
        }
        if at > 0
            && tokens[at - 1].kind != Kind::Punct
            && !KEYWORDS_BEFORE_OPERANDS.contains(&tokens[at - 1].text.as_str())
        {
            at -= 1;
        }
        if at > 0 && matches!(tokens[at - 1].text.as_str(), "." | "::") {
            at -= 1;
            continue;
        }
        return at;
    }
}

/// An expression with no operation in it, whose `choose(..)` calls the checker or the runtime.
fn pure(tokens: &[Token]) -> Tokens {
    let calls_choose = |i: usize| {
        tokens[i].is("choose")
            && tokens.get(i + 1).is_some_and(|n| n.is("("))
            && !(i > 0 && tokens[i - 1].is("."))
    };
    tokens
        .iter()
        .enumerate()
        .map(|(i, t)| {
            if calls_choose(i) {
                Token {
                    text: "__dg_choose".into(),
                    ..t.clone()
                }
            } else {
                t.clone()
            }
        })
        .collect()
}

fn rmw_symbol(word: &str) -> &'static str {
    match word {
        "fetch_add" => "+",
        "fetch_sub" => "-",
        "fetch_or" => "|",
        _ => "&",
    }
}

/// Whether `tokens` is exactly the temporary that the last of `temps` binds.
pub fn is_just_last_temp(temps: &[Stmt], tokens: &[Token]) -> bool {
    let Some(StmtKind::Let {
        name,
        rhs: Rhs::Op(_),
        ..
    }) = temps.last().map(|s| &s.kind)
    else {
        return false;
    };
    tokens.len() == 1 && tokens[0].text == *name
}
