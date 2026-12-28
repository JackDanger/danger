use std::collections::{BTreeMap, BTreeSet};

use crate::ast::Tokens;
use crate::lexer::Token;
use crate::ops::{block_expression_end, starts_op};
use crate::rename::{binders, group_end, leaves, Leaves};
use crate::sugar::{split_top, toks};

/// The statement that carries a function's value to its caller, until inlining names a place.
pub const TAIL: &str = "__dg_tail";

pub struct Param {
    pub name: String,
    pub mutable: bool,
    pub ty: Tokens,
}

/// A Rust function that contains an operation, itself or through another. Its body runs in the
/// steps of the process that calls it, so it is inlined at each call.
pub struct Function {
    pub params: Vec<Param>,
    pub returns: Option<Tokens>,
    pub body: Tokens,
    /// Why calls to it cannot be inlined.
    pub refusal: Option<String>,
}

#[derive(Default)]
pub struct Functions {
    effectful: BTreeMap<String, Function>,
}

/// Whether `tokens[i]` begins something that only a process may do.
fn acts(tokens: &[Token], i: usize) -> bool {
    let next = |text: &str| tokens.get(i + 1).is_some_and(|t| t.is(text));
    let names = tokens.get(i + 1).is_some_and(Token::is_ident);
    if starts_op(tokens, i) {
        return true;
    }
    if !tokens[i].is_ident() || (i > 0 && (tokens[i - 1].is(".") || tokens[i - 1].is("::"))) {
        return false;
    }
    match tokens[i].text.as_str() {
        "aux" => next("{") || next("let"),
        "lock" => names && tokens.get(i + 2).is_some_and(|t| t.is("=")),
        "send" => next("to"),
        "receive" => next("{"),
        "choose" => next("{") || next("("),
        "label" | "start" => names && tokens.get(i + 2).is_some_and(|t| t.is(";") || t.is("[")),
        "fence" => next(";"),
        _ => false,
    }
}

fn calls(tokens: &[Token], i: usize) -> Option<&str> {
    let called = tokens[i].is_ident()
        && tokens.get(i + 1).is_some_and(|t| t.is("("))
        && !(i > 0 && matches!(tokens[i - 1].text.as_str(), "." | "::" | "fn"));
    called.then_some(tokens[i].text.as_str())
}

fn function(tokens: &[Token], at: usize) -> Option<(Function, usize)> {
    let mut modifiers = at;
    while modifiers > 0 && !matches!(tokens[modifiers - 1].text.as_str(), ";" | "}") {
        modifiers -= 1;
    }
    let before = &tokens[modifiers..at];
    let mut refusal = None;
    let mut refuse = |why: &str| {
        refusal.get_or_insert(why.to_string());
    };
    if let Some(t) = before.iter().find(|t| {
        matches!(
            t.text.as_str(),
            "model" | "native" | "async" | "unsafe" | "extern"
        )
    }) {
        refuse(&format!("it is `{}`", t.text));
    }
    let mut open = at + 2;
    if tokens.get(open)?.is("<") {
        refuse("it is generic");
        while !tokens.get(open)?.is("(") {
            open += 1;
        }
    }
    let close = group_end(tokens, open);
    let mut body = close;
    while !tokens.get(body)?.is("{") {
        if tokens[body].is(";") {
            return None;
        }
        body += 1;
    }
    let signature = &tokens[close..body];
    if signature.iter().any(|t| t.is("where")) {
        refuse("it has a `where` clause");
    }
    let returns = signature
        .first()
        .is_some_and(|t| t.is("->"))
        .then(|| signature[1..].to_vec());
    let returns = returns.filter(|t| t.iter().map(|t| t.text.as_str()).collect::<String>() != "()");
    let borrows = |ty: &[Token]| {
        ty.iter()
            .any(|t| matches!(t.text.as_str(), "&" | "&&" | "impl" | "dyn" | "Self" | "!"))
    };
    if returns.as_ref().is_some_and(|t| borrows(t)) {
        refuse("it returns a reference or an unnamed type, which the model state cannot hold");
    }
    let mut params = Vec::new();
    for param in split_top(&tokens[open + 1..close - 1], ",")
        .into_iter()
        .filter(|p| !p.is_empty())
    {
        let mutable = param[0].is("mut");
        let rest = &param[usize::from(mutable)..];
        if rest.len() < 3 || !rest[0].is_ident() || !rest[1].is(":") {
            refuse("a parameter is a pattern: give it a name and a type");
            continue;
        }
        if borrows(&rest[2..]) {
            refuse(&format!("its parameter `{}` is a reference or an unnamed type, which the model state cannot hold", rest[0].text));
        }
        params.push(Param {
            name: rest[0].text.clone(),
            mutable,
            ty: rest[2..].to_vec(),
        });
    }
    let end = group_end(tokens, body);
    let body = tokens[body + 1..end - 1].to_vec();
    if body.windows(2).any(|w| w[0].is("fn") && w[1].is_ident()) {
        refuse("it declares a function inside it");
    }
    Some((
        Function {
            params,
            returns,
            body,
            refusal,
        },
        end,
    ))
}

impl Functions {
    /// Every function of the file that acts on shared state.
    pub fn of(tokens: &[Token]) -> Functions {
        let mut all = BTreeMap::new();
        let mut i = 0;
        while i < tokens.len() {
            if tokens[i].is("fn") && tokens.get(i + 1).is_some_and(Token::is_ident) {
                if let Some((mut f, end)) = function(tokens, i) {
                    if let Some(other) = all.remove(&tokens[i + 1].text) {
                        let other: Function = other;
                        f.body.extend(other.body);
                        f.refusal = Some("it is declared once per build".into());
                    }
                    all.insert(tokens[i + 1].text.clone(), f);
                    i = end;
                    continue;
                }
            }
            let group = matches!(tokens[i].text.as_str(), "(" | "[" | "{")
                && tokens[i].kind == crate::lexer::Kind::Punct;
            i = if group { group_end(tokens, i) } else { i + 1 };
        }
        let called = |f: &Function| -> BTreeSet<String> {
            (0..f.body.len())
                .filter_map(|i| calls(&f.body, i))
                .map(str::to_string)
                .collect()
        };
        let edges: BTreeMap<String, BTreeSet<String>> =
            all.iter().map(|(n, f)| (n.clone(), called(f))).collect();
        let mut effectful: BTreeSet<String> = all
            .iter()
            .filter(|(_, f)| (0..f.body.len()).any(|i| acts(&f.body, i)))
            .map(|(n, _)| n.clone())
            .collect();
        loop {
            let more: Vec<String> = edges
                .iter()
                .filter(|(n, to)| !effectful.contains(*n) && !to.is_disjoint(&effectful))
                .map(|(n, _)| n.clone())
                .collect();
            if more.is_empty() {
                break;
            }
            effectful.extend(more);
        }
        all.retain(|n, _| effectful.contains(n));
        for (name, f) in &mut all {
            let mut reached = BTreeSet::new();
            let mut next: Vec<&String> = edges[name].iter().collect();
            while let Some(n) = next.pop() {
                if reached.insert(n) {
                    next.extend(edges.get(n).into_iter().flatten());
                }
            }
            if reached.contains(name) {
                f.refusal = Some("it is recursive".into());
            }
        }
        Functions { effectful: all }
    }

    pub fn get(&self, name: &str) -> Option<&Function> {
        self.effectful.get(name)
    }

    pub fn call_at(&self, tokens: &[Token], i: usize) -> bool {
        !self.effectful.is_empty()
            && calls(tokens, i).is_some_and(|name| self.effectful.contains_key(name))
    }
}

impl Function {
    /// The names the function binds, which inlining keeps apart from its caller's.
    pub fn locals(&self) -> Vec<String> {
        let mut names: Vec<String> = self.params.iter().map(|p| p.name.clone()).collect();
        for (i, t) in self.body.iter().enumerate() {
            let rest = &self.body[i + 1..];
            let pattern = if t.is("let") {
                let end = rest
                    .iter()
                    .position(|t| matches!(t.text.as_str(), "=" | ":" | ";"))
                    .unwrap_or(rest.len());
                &rest[..end]
            } else if t.is("for") {
                &rest[..rest.iter().position(|t| t.is("in")).unwrap_or(0)]
            } else if t.is("lock") && acts(&self.body, i) {
                &rest[..1]
            } else {
                continue;
            };
            names.extend(binders(pattern));
        }
        names.sort();
        names.dedup();
        names
    }
}

/// The index past the statement that starts at `tokens[at]`, and whether it is a block, which
/// needs no `;`.
fn statement_end(tokens: &[Token], at: usize) -> (usize, bool) {
    let next = |text: &str| tokens.get(at + 1).is_some_and(|t| t.is(text));
    if tokens[at].is("{") {
        return (group_end(tokens, at), true);
    }
    let block = match tokens[at].text.as_str() {
        "if" | "match" | "loop" | "while" | "for" | "unsafe" => true,
        "aux" | "choose" | "receive" => next("{"),
        "lock" => acts(tokens, at),
        _ => false,
    };
    if block {
        if let Some(end) = block_expression_end(tokens, at) {
            return (end, true);
        }
    }
    let mut i = at;
    while i < tokens.len() {
        if tokens[i].is(";") {
            return (i + 1, false);
        }
        i = if matches!(tokens[i].text.as_str(), "(" | "[" | "{")
            && tokens[i].kind == crate::lexer::Kind::Punct
        {
            group_end(tokens, i)
        } else {
            i + 1
        };
    }
    (i, false)
}

/// Marks the value of a function's body, wherever an `if`, a `match`, a `lock` or a block ends in
/// one, as a `__dg_tail VALUE;` statement. A unit function's last expression becomes a statement.
pub fn mark_tail(tokens: &[Token], value: bool) -> Result<Tokens, String> {
    let mut last = 0;
    let mut at = 0;
    let mut block = false;
    while at < tokens.len() {
        last = at;
        (at, block) = statement_end(tokens, at);
    }
    let Some(first) = tokens.get(last) else {
        return if value {
            Err("a branch of it ends without a value".into())
        } else {
            Ok(Vec::new())
        };
    };
    let line = first.line;
    let mut out = tokens[..last].to_vec();
    let tail = &tokens[last..];
    if !block {
        if tail.last().is_some_and(|t| t.is(";")) {
            let diverges = matches!(
                first.text.as_str(),
                "return"
                    | "break"
                    | "continue"
                    | "panic"
                    | "unreachable"
                    | "todo"
                    | "unimplemented"
            );
            if value && !diverges {
                return Err("a branch of it ends without a value".into());
            }
            out.extend_from_slice(tail);
            return Ok(out);
        }
        if value && !matches!(first.text.as_str(), "return" | "break" | "continue") {
            out.extend(toks(TAIL, line));
        }
        out.extend_from_slice(tail);
        out.extend(toks(";", line));
        return Ok(out);
    }
    let nested = |out: &mut Tokens, open: usize| -> Result<usize, String> {
        let end = group_end(tail, open);
        out.push(tail[open].clone());
        out.extend(mark_tail(&tail[open + 1..end - 1], value)?);
        out.push(tail[end - 1].clone());
        Ok(end)
    };
    let body_open = |mut i: usize| {
        while !tail[i].is("{") {
            i = if matches!(tail[i].text.as_str(), "(" | "[") {
                group_end(tail, i)
            } else {
                i + 1
            };
        }
        i
    };
    match first.text.as_str() {
        "{" | "lock" => {
            let open = body_open(0);
            out.extend_from_slice(&tail[..open]);
            nested(&mut out, open)?;
        }
        "if" => {
            let mut i = 0;
            let mut otherwise = false;
            while i < tail.len() {
                let open = body_open(i);
                otherwise = tail[i..open].len() == 1 && tail[i].is("else");
                out.extend_from_slice(&tail[i..open]);
                i = nested(&mut out, open)?;
            }
            if value && !otherwise {
                return Err("a branch of it ends without a value".into());
            }
        }
        "match" => {
            let open = body_open(0);
            out.extend_from_slice(&tail[..=open]);
            let arms = &tail[open + 1..tail.len() - 1];
            let mut i = 0;
            while i < arms.len() {
                let start = i;
                while i < arms.len() && !arms[i].is("=>") {
                    i = if matches!(arms[i].text.as_str(), "(" | "[" | "{") {
                        group_end(arms, i)
                    } else {
                        i + 1
                    };
                }
                let body = (i + 1).min(arms.len());
                out.extend_from_slice(&arms[start..body]);
                let mut end = body;
                if arms.get(body).is_some_and(|t| t.is("{")) {
                    end = group_end(arms, body);
                    out.push(arms[body].clone());
                    out.extend(mark_tail(&arms[body + 1..end - 1], value)?);
                } else {
                    while end < arms.len() && !arms[end].is(",") {
                        end = if matches!(arms[end].text.as_str(), "(" | "[" | "{") {
                            group_end(arms, end)
                        } else {
                            end + 1
                        };
                    }
                    out.extend(toks("{", line));
                    out.extend(mark_tail(&arms[body..end], value)?);
                }
                out.extend(toks("}", line));
                i = end + usize::from(arms.get(end).is_some_and(|t| t.is(",")));
            }
            out.extend(toks("}", line));
        }
        "loop" => {
            if leaves(&tail[2..tail.len() - 1]).is_some_and(|(how, _)| how == Leaves::Loop) && value
            {
                return Err(
                    "it ends in a `loop` with a `break`: `return` the value instead".into(),
                );
            }
            out.extend_from_slice(tail);
        }
        _ if value => {
            return Err(format!(
                "it ends in `{}`, which has no value here",
                first.text
            ))
        }
        _ => out.extend_from_slice(tail),
    }
    Ok(out)
}
