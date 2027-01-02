pub(crate) mod schedule;

use crate::ast::{Program, Tokens};
use crate::diag::{Error, Result};
use crate::lexer::{lex, Kind, Token};

/// Tokens for text the compiler writes itself, placed at `line` for error messages.
pub fn toks(text: &str, line: u32) -> Tokens {
    let mut tokens = lex(text).expect("generated code lexes");
    for t in &mut tokens {
        t.line = line;
    }
    tokens
}

fn opens(t: &Token) -> bool {
    t.kind == Kind::Punct && matches!(t.text.as_str(), "(" | "[" | "{")
}

fn closes(t: &Token) -> bool {
    t.kind == Kind::Punct && matches!(t.text.as_str(), ")" | "]" | "}")
}

/// Rewrites a predicate's sugar: `forall x in D { BODY }` to `(D).into_iter().all(|x| { BODY })`,
/// `exists` likewise to `any`, `p.at(LABEL)` to `p.at_LABEL()`, so that a misspelled label is a
/// compile error, and `panicked(P)` to `(P).panicked()`.
pub fn quantify(tokens: &[Token]) -> Result<Tokens> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if let Some((rewritten, next)) = crate::messages::sugar(tokens, i)? {
            out.extend(rewritten);
            i = next;
            continue;
        }
        let panicked = t.is_ident()
            && t.text == "panicked"
            && tokens.get(i + 1).is_some_and(|n| n.is("("))
            && (i == 0 || !(tokens[i - 1].is(".") || tokens[i - 1].is("fn")));
        if panicked {
            let close = matching_close(tokens, i + 1)
                .ok_or_else(|| Error::at(t.line, "`panicked(` needs its `)`".to_string()))?;
            out.extend(toks("(", t.line));
            out.extend(quantify(&tokens[i + 2..close])?);
            out.extend(toks(").panicked()", t.line));
            i = close + 1;
            continue;
        }
        let label = t.is(".")
            && tokens.get(i + 1).is_some_and(|n| n.is("at") || n.is("after"))
            && tokens.get(i + 2).is_some_and(|n| n.is("("))
            && tokens.get(i + 3).is_some_and(Token::is_ident)
            && tokens.get(i + 4).is_some_and(|n| n.is(")"));
        if label {
            out.extend(toks(&format!(".{}_{}()", tokens[i + 1].text, tokens[i + 3].text), t.line));
            i += 5;
            continue;
        }
        let quantifier = t.is_ident()
            && (t.text == "forall" || t.text == "exists")
            && tokens.get(i + 1).is_some_and(Token::is_ident)
            && tokens.get(i + 2).is_some_and(|n| n.is("in"));
        if !quantifier {
            out.push(t.clone());
            i += 1;
            continue;
        }
        let var = &tokens[i + 1].text;
        let domain_start = i + 3;
        let mut j = domain_start;
        let mut depth = 0;
        loop {
            let Some(x) = tokens.get(j) else {
                return Err(Error::at(t.line, format!("`{} {var} in ..` needs a body in braces", t.text)));
            };
            if depth == 0 && x.is("{") {
                break;
            }
            if opens(x) {
                depth += 1;
            } else if closes(x) {
                if depth == 0 {
                    return Err(Error::at(x.line, format!("`{} {var} in ..` needs a body in braces", t.text)));
                }
                depth -= 1;
            }
            j += 1;
        }
        let body_start = j + 1;
        let mut k = body_start;
        depth = 0;
        loop {
            let Some(x) = tokens.get(k) else {
                return Err(Error::at(t.line, format!("unclosed body of `{} {var}`", t.text)));
            };
            if opens(x) {
                depth += 1;
            } else if closes(x) {
                if depth == 0 {
                    break;
                }
                depth -= 1;
            }
            k += 1;
        }
        let method = if t.text == "forall" { "all" } else { "any" };
        out.extend(toks("(", t.line));
        out.extend(quantify(&tokens[domain_start..j])?);
        out.extend(toks(&format!(").into_iter().{method}(|{var}| {{"), t.line));
        out.extend(quantify(&tokens[body_start..k])?);
        out.extend(toks("})", t.line));
        i = k + 1;
    }
    schedule::lower(out)
}

/// Rewrites each `goto STATE;` in a monitor handler to `{ __goto = Some(ENUM::STATE); }`. A `goto`
/// must end its block, so nothing after it runs in the handler.
pub fn monitor_gotos(tokens: &[Token], states: &[String], state_enum: &str) -> Result<Tokens> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if !(t.is("goto") && tokens.get(i + 1).is_some_and(Token::is_ident)) {
            out.push(t.clone());
            i += 1;
            continue;
        }
        let target = &tokens[i + 1].text;
        if !states.contains(target) {
            return Err(Error::at(t.line, format!("`goto {target}`: this monitor has no state `{target}`")));
        }
        if !tokens.get(i + 2).is_some_and(|n| n.is(";")) {
            return Err(Error::at(t.line, format!("expected `;` after `goto {target}`")));
        }
        if tokens.get(i + 3).is_some_and(|n| !n.is("}")) {
            return Err(Error::at(t.line, format!("`goto {target};` must be the last statement of its block")));
        }
        out.extend(toks(&format!("{{ __goto = Some({state_enum}::{target}); }}"), t.line));
        i += 3;
    }
    Ok(out)
}

/// Splits `tokens` at each `sep` at bracket depth 0.
pub fn split_top(tokens: &[Token], sep: &str) -> Vec<Tokens> {
    let mut parts = vec![Vec::new()];
    let mut depth = 0i32;
    for t in tokens {
        if opens(t) {
            depth += 1;
        } else if closes(t) {
            depth -= 1;
        }
        if depth == 0 && t.is(sep) {
            parts.push(Vec::new());
        } else {
            parts.last_mut().unwrap().push(t.clone());
        }
    }
    parts
}

/// Translates a clause's body (`requires`, `ensures`, a machine law, a loop clause) to a Rust
/// expression the model can evaluate: `≤ ≥ ≠ ∧ ∨ ¬` become Rust operators, `A ⇒ B` becomes
/// `!(A) || (B)`, and `x.old` and `x.new` become `__old_x` and `x`. Each `x` read as `x.old` is
/// added to `olds`. A symbol with no Rust meaning is an error rather than a clause left unchecked.
pub fn clause_expr(tokens: &[Token], olds: &mut Vec<String>) -> Result<Tokens> {
    let implication = split_top(tokens, "⇒");
    if implication.len() > 2 {
        let line = tokens.first().map_or(0, |t| t.line);
        return Err(Error::at(line, "a clause with two `⇒` needs parentheses"));
    }
    if implication.len() == 2 {
        let line = tokens.first().map_or(0, |t| t.line);
        let mut out = toks("! (", line);
        out.extend(clause_expr(&implication[0], olds)?);
        out.extend(toks(") || (", line));
        out.extend(clause_expr(&implication[1], olds)?);
        out.extend(toks(")", line));
        return Ok(out);
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let suffix = tokens.get(i + 1).filter(|n| n.is(".")).and(tokens.get(i + 2)).map(|n| n.text.as_str());
        let free = i == 0 || !tokens[i - 1].is(".");
        if t.is_ident() && free && suffix == Some("old") {
            if !olds.contains(&t.text) {
                olds.push(t.text.clone());
            }
            out.extend(toks(&format!("__old_{}", t.text), t.line));
            i += 3;
            continue;
        }
        if t.is_ident() && free && suffix == Some("new") {
            out.push(t.clone());
            i += 3;
            continue;
        }
        let rust = match t.text.as_str() {
            "≤" => "<=",
            "≥" => ">=",
            "≠" => "!=",
            "∧" => "&&",
            "∨" => "||",
            "¬" => "!",
            text if t.kind == Kind::Punct && !text.is_ascii() => {
                return Err(Error::at(t.line, format!("Danger cannot check a clause that uses `{text}`")));
            }
            _ => {
                out.push(t.clone());
                i += 1;
                continue;
            }
        };
        out.extend(toks(rust, t.line));
        i += 1;
    }
    Ok(out)
}

pub fn matching_close(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (at, t) in tokens.iter().enumerate().skip(open) {
        if opens(t) {
            depth += 1;
        } else if closes(t) {
            depth -= 1;
            if depth == 0 {
                return Some(at);
            }
        }
    }
    None
}

/// Reads `P.LOCAL` as `P[0].LOCAL` in every predicate, where `P` has no index and so is one process.
pub fn members(program: &mut Program) {
    let single: Vec<String> = program.procs.iter().filter(|p| p.index.is_none()).map(|p| p.name.clone()).collect();
    if single.is_empty() {
        return;
    }
    let claims = program.invariants.iter_mut().chain(&mut program.lemmas).chain(&mut program.covers).map(|c| &mut c.expr);
    let fields = program.refinements.iter_mut().flat_map(|r| &mut r.fields).map(|(_, e)| e);
    let formulas = program.properties.iter_mut().flat_map(|p| p.exprs_mut()).chain(program.overtakes.iter_mut().flat_map(|o| o.parts_mut()));
    for expr in claims.chain(fields).chain(formulas) {
        *expr = member(expr, &single);
    }
}

fn member(tokens: &Tokens, single: &[String]) -> Tokens {
    let is = |i: Option<usize>, any: &[&str]| i.and_then(|i| tokens.get(i)).is_some_and(|t| any.iter().any(|text| t.is(text)));
    let binds = |i: usize| is(i.checked_sub(1), &["|", ",", "(", "&", "let", "mut", ":"]) && is(Some(i + 1), &["|", ",", ")", "=", ":", "}"]);
    let named = |i: usize| tokens[i].is_ident() && single.contains(&tokens[i].text) && !is(i.checked_sub(1), &[".", "::"]);
    let hidden: Vec<&str> = (0..tokens.len()).filter(|&i| named(i) && binds(i)).map(|i| tokens[i].text.as_str()).collect();
    let mut out = Tokens::new();
    for (i, t) in tokens.iter().enumerate() {
        out.push(t.clone());
        let local = is(Some(i + 1), &["."]) && tokens.get(i + 2).is_some_and(Token::is_ident) && !is(Some(i + 3), &["("]);
        if local && named(i) && !hidden.contains(&t.text.as_str()) {
            out.extend(toks("[0]", t.line));
        }
    }
    out
}
