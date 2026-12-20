use crate::ast::*;
use crate::diag::{Error, Result};
use crate::lexer::{pretty, Kind, Token};

const OP_WORDS: &[&str] = &["load", "store", "swap", "fetch", "cas", "cas_weak"];

const V2_RMW_WORDS: &[&str] = &["fetch_add", "fetch_sub", "fetch_or", "fetch_and"];

/// Whether an operation starts at `tokens[i]`: one of the words, then an identifier, `self` or `@`,
/// and not a method call or a path segment.
pub fn starts_op(tokens: &[Token], i: usize) -> bool {
    let t = &tokens[i];
    t.is_ident()
        && OP_WORDS.contains(&t.text.as_str())
        && tokens.get(i + 1).is_some_and(|n| n.is_ident() || n.is("@"))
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
fn operand(tokens: &[Token], at: &mut usize, stop: Option<&str>, line: u32, what: &str) -> Result<Tokens> {
    let start = *at;
    let mut depth = 0i32;
    while let Some(t) = tokens.get(*at) {
        if depth == 0 && (stop.is_some_and(|s| t.is(s)) || (stop.is_none() && ends_operand(t))) {
            break;
        }
        if depth == 0 && stop.is_some() && ends_operand(t) && !t.is("{") {
            break;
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
        Error::at(line, format!("`@{word}` is not an ordering: write relaxed, acquire, release, acqrel or seqcst"))
    })?;
    *at += 1;
    Ok(order)
}

fn place(tokens: &[Token], at: &mut usize, line: u32) -> Result<Place> {
    let Some(name) = tokens.get(*at).filter(|t| t.is_ident()) else {
        return Err(Error::at(line, "an operation needs a place: a `shared` item, or an element of a `shared` array"));
    };
    let name = name.text.clone();
    *at += 1;
    let mut index = None;
    if tokens.get(*at).is_some_and(|t| t.is("[")) {
        let open = *at;
        let mut depth = 0;
        loop {
            let Some(t) = tokens.get(*at) else { return Err(Error::at(line, "unclosed `[` in a place")) };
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
    let deeper = tokens.get(*at).is_some_and(|t| t.is("[") || (t.is(".") && !tokens.get(*at + 2).is_some_and(|n| n.is("("))));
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
        let found = tokens.get(*at).map_or("the end of the statement".to_string(), |t| format!("`{}`", t.text));
        Err(Error::at(line, format!("expected `{text}`, found {found}: {hint}")))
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
        return Err(Error::at(line, format!("only `cas` takes two orderings (success/failure), not `{word}`")));
    }
    let order = orders.first().copied().unwrap_or(Ordering::SeqCst);
    let place = place(tokens, &mut at, line)?;
    let op = match word.as_str() {
        "load" => {
            if matches!(order, Ordering::Release | Ordering::AcqRel) {
                return Err(Error::at(line, format!("a load cannot be `@{}`: it has no store to release", order.word())));
            }
            let until = if tokens.get(at).is_some_and(|t| t.is("until")) {
                at += 1;
                expect(tokens, &mut at, "|", line, "`load S until |v| COND` names the loaded value")?;
                let Some(name) = tokens.get(at).filter(|t| t.is_ident()) else {
                    return Err(Error::at(line, "`load S until |v| COND` names the loaded value"));
                };
                let name = name.text.clone();
                at += 1;
                expect(tokens, &mut at, "|", line, "`load S until |v| COND` names the loaded value")?;
                let cond = operand(tokens, &mut at, None, line, "`until`")?;
                Some((name, cond))
            } else {
                None
            };
            Op::Load { place, order, until }
        }
        "store" | "swap" => {
            if word == "store" && matches!(order, Ordering::Acquire | Ordering::AcqRel) {
                return Err(Error::at(line, format!("a store cannot be `@{}`: it has no load to acquire", order.word())));
            }
            expect(tokens, &mut at, "=", line, &format!("v3 writes `{word} S = VALUE`"))?;
            let value = operand(tokens, &mut at, None, line, &format!("`{word}`"))?;
            if word == "store" {
                Op::Store { place, order, value }
            } else {
                Op::Swap { place, order, value }
            }
        }
        "fetch" => {
            let kind = tokens.get(at).and_then(|t| FetchOp::parse(&t.text)).ok_or_else(|| {
                Error::at(line, "`fetch` takes one of `+=`, `-=`, `&=`, `|=`, `^=`: `fetch S += VALUE`")
            })?;
            at += 1;
            let value = operand(tokens, &mut at, None, line, "`fetch`")?;
            Op::Fetch { place, order, kind, value }
        }
        _ => {
            expect(tokens, &mut at, ":", line, "v3 writes `cas S: OLD => NEW`")?;
            let old = operand(tokens, &mut at, Some("=>"), line, "`cas`'s expected value")?;
            expect(tokens, &mut at, "=>", line, "v3 writes `cas S: OLD => NEW`")?;
            let new = operand(tokens, &mut at, None, line, "`cas`'s new value")?;
            let failure = orders.get(1).copied().unwrap_or(order.implied_failure());
            if matches!(failure, Ordering::Release | Ordering::AcqRel) {
                return Err(Error::at(line, format!("a `cas` cannot fail with `@{}`: a failed cas only loads", failure.word())));
            }
            Op::Cas { place, success: order, failure, weak: word == "cas_weak", old, new }
        }
    };
    Ok((op, at))
}

/// Hoists every operation out of an expression, in evaluation order, into `let __dg_op_N = OP;`
/// statements that run first, and returns them with the expression rewritten to use the
/// temporaries. Hoisting is sound because nothing a thread computes locally is visible to another
/// thread; it is refused where it would run an operation that the expression might skip.
pub struct Hoister<'a> {
    pub fresh: &'a mut usize,
    pub line: u32,
}

impl Hoister<'_> {
    pub fn hoist(&mut self, tokens: &[Token]) -> Result<(Vec<Stmt>, Tokens)> {
        let mut temps = Vec::new();
        let mut out = Vec::new();
        let mut frames: Vec<(String, bool)> = vec![(String::new(), false)];
        let mut i = 0;
        while i < tokens.len() {
            let t = &tokens[i];
            if t.is_ident() && V2_RMW_WORDS.contains(&t.text.as_str()) && tokens.get(i + 1).is_some_and(Token::is_ident) {
                return Err(Error::at(self.line, format!("v2's `{} S, V` is `fetch S {}= V` in v3", t.text, rmw_symbol(&t.text))));
            }
            if starts_op(tokens, i) {
                if let Some(reason) = Self::conditional(&frames) {
                    return Err(Error::at(
                        self.line,
                        format!("`{}` {reason}, so it might not run; make it its own statement (prototype limit)", t.text),
                    ));
                }
                let (op, end) = parse_op(tokens, i, self.line)?;
                let source = pretty(&tokens[i..end]);
                let op = self.hoist_operands(op, &mut temps)?;
                *self.fresh += 1;
                let name = format!("__dg_op_{}", self.fresh);
                temps.push(Stmt {
                    line: self.line,
                    source,
                    kind: StmtKind::Let { name: name.clone(), ty: None, mutable: false, aux: false, rhs: Rhs::Op(op) },
                });
                out.push(Token { kind: Kind::Ident, text: name, line: t.line });
                i = end;
                continue;
            }
            if opens(t) {
                frames.push((t.text.clone(), false));
            } else if closes(t) && frames.len() > 1 {
                frames.pop();
            } else if t.kind == Kind::Punct && matches!(t.text.as_str(), "&&" | "||" | "|" | "?") {
                frames.last_mut().unwrap().1 = true;
            }
            if t.is("choose") && tokens.get(i + 1).is_some_and(|n| n.is("(")) && !(i > 0 && tokens[i - 1].is(".")) {
                out.push(Token { kind: Kind::Ident, text: "__dg_choose".into(), line: t.line });
            } else {
                out.push(t.clone());
            }
            i += 1;
        }
        Ok((temps, out))
    }

    fn conditional(frames: &[(String, bool)]) -> Option<&'static str> {
        if frames.iter().any(|(opener, _)| opener == "{") {
            return Some("sits inside braces in an expression");
        }
        if frames.iter().any(|(_, short_circuit)| *short_circuit) {
            return Some("follows `&&`, `||`, `|`, `?` or a closure");
        }
        None
    }

    fn hoist_operands(&mut self, op: Op, temps: &mut Vec<Stmt>) -> Result<Op> {
        let mut sub = |tokens: Tokens, temps: &mut Vec<Stmt>| -> Result<Tokens> {
            let (more, rewritten) = self.hoist(&tokens)?;
            temps.extend(more);
            Ok(rewritten)
        };
        let mut place_of = |place: Place, temps: &mut Vec<Stmt>| -> Result<Place> {
            let index = match place.index {
                Some(index) => Some(sub(index, temps)?),
                None => None,
            };
            Ok(Place { name: place.name, index })
        };
        Ok(match op {
            Op::Load { place, order, until } => {
                if let Some((_, cond)) = &until {
                    if (0..cond.len()).any(|i| starts_op(cond, i)) {
                        return Err(Error::at(self.line, "a `load .. until` condition may not contain an operation"));
                    }
                }
                Op::Load { place: place_of(place, temps)?, order, until }
            }
            Op::Store { place, order, value } => {
                let place = place_of(place, temps)?;
                Op::Store { place, order, value: self.hoist_into(value, temps)? }
            }
            Op::Swap { place, order, value } => {
                let place = place_of(place, temps)?;
                Op::Swap { place, order, value: self.hoist_into(value, temps)? }
            }
            Op::Fetch { place, order, kind, value } => {
                let place = place_of(place, temps)?;
                Op::Fetch { place, order, kind, value: self.hoist_into(value, temps)? }
            }
            Op::Cas { place, success, failure, weak, old, new } => {
                let place = place_of(place, temps)?;
                let old = self.hoist_into(old, temps)?;
                let new = self.hoist_into(new, temps)?;
                Op::Cas { place, success, failure, weak, old, new }
            }
            other => other,
        })
    }

    fn hoist_into(&mut self, tokens: Tokens, temps: &mut Vec<Stmt>) -> Result<Tokens> {
        let (more, rewritten) = self.hoist(&tokens)?;
        temps.extend(more);
        Ok(rewritten)
    }

    /// Hoists the operations out of an expression that must not contain any, such as a guard.
    pub fn forbid(&mut self, tokens: &[Token], what: &str) -> Result<Tokens> {
        if (0..tokens.len()).any(|i| starts_op(tokens, i)) {
            return Err(Error::at(self.line, format!("{what} may not contain an operation: it must not interleave")));
        }
        let (_, rewritten) = self.hoist(tokens)?;
        Ok(rewritten)
    }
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
    let Some(StmtKind::Let { name, .. }) = temps.last().map(|s| &s.kind) else { return false };
    tokens.len() == 1 && tokens[0].text == *name
}
