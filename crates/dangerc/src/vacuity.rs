//! The guard of a claim that is an implication. `invariant NAME: !A || B;` (also `A == false || B`,
//! and `!A || !C || B`, which is `A && C` implies `B`) holds in every state where `A` is false, so a
//! pass says something about `B` only if some explored state made `A` true. `danger check` asks
//! each guard of every explored state, and names each claim whose guard no state made true.
//!
//! A part of the guard that reads only variants, params and constants is fixed for a run: where it
//! is false, the claim is off in that run on purpose (as `invariant [v] NAME: ..` is), and is not
//! reported. Only the parts that read the state are asked.

use std::collections::BTreeSet;

use crate::ast::{Program, Tokens};
use crate::lexer::{pretty, Token};
use crate::sugar::{split_top, toks};

/// The names whose value a run fixes before its first step.
pub fn fixed_names(program: &Program) -> BTreeSet<String> {
    let mut names: BTreeSet<String> = program.variants.iter().map(|v| v.name.clone()).collect();
    names.extend(program.params.iter().map(|p| p.name.clone()));
    names.extend(program.rust_items.iter().filter(|i| i.keyword == "const" || i.keyword == "static").filter_map(|i| i.name.clone()));
    names
}

const NEUTRAL: &[&str] = &["true", "false", "as", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "bool"];

/// Whether `tokens` read nothing that a step can change.
fn is_fixed(tokens: &[Token], fixed: &BTreeSet<String>) -> bool {
    tokens.iter().enumerate().all(|(k, t)| {
        if !t.is_ident() {
            return true;
        }
        let called = tokens.get(k + 1).is_some_and(|n| n.is("(") || n.is("::") || n.is("!"));
        let path = k > 0 && tokens[k - 1].is("::");
        called || path || NEUTRAL.contains(&t.text.as_str()) || fixed.contains(&t.text)
    })
}

/// The left side of a `leads_to`, `A && B`, cut into the conjuncts that read only variants, params
/// and constants, and the rest (`true` when none). Where the fixed part is false in a run the
/// property is off on purpose there, as an invariant's fixed guard is. None when no part is fixed.
pub fn fixed_gate(expr: &[Token], fixed: &BTreeSet<String>) -> Option<(String, String)> {
    let mut whole = expr;
    while let Some(inner) = unwrapped(whole) {
        whole = inner;
    }
    let parts = split_top(whole, "&&");
    let (gate, rest): (Vec<&Tokens>, Vec<&Tokens>) = parts.iter().filter(|p| !p.is_empty()).partition(|p| is_fixed(p, fixed));
    if gate.is_empty() {
        return None;
    }
    let join = |ps: &[&Tokens]| ps.iter().map(|p| format!("({})", crate::lexer::render(p))).collect::<Vec<_>>().join(" && ");
    Some((join(&gate), if rest.is_empty() { "true".to_string() } else { join(&rest) }))
}

/// The tokens inside one pair of parentheses that encloses all of them, if they have one.
fn unwrapped(tokens: &[Token]) -> Option<&[Token]> {
    let (first, last) = (tokens.first()?, tokens.last()?);
    if !first.is("(") || !last.is(")") {
        return None;
    }
    let close = crate::sugar::matching_close(tokens, 0)?;
    (close == tokens.len() - 1).then(|| &tokens[1..tokens.len() - 1])
}

/// Whether `!` before these tokens applies to all of them: no operator stands outside brackets.
fn is_atom(tokens: &[Token]) -> bool {
    const BINARY: &[&str] = &["&&", "||", "==", "!=", "<", ">", "<=", ">=", "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "as"];
    let mut depth = 0i32;
    for t in tokens {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            text if depth == 0 && BINARY.contains(&text) => return false,
            _ => {}
        }
    }
    !tokens.is_empty()
}

/// The negation of a disjunct, as the reader of the claim would write the guard.
fn negated(part: &[Token]) -> String {
    let text = pretty(part);
    if part.first().is_some_and(|t| t.is("!")) && is_atom(&part[1..]) {
        return pretty(unwrapped(&part[1..]).unwrap_or(&part[1..]));
    }
    if let Some(stripped) = text.strip_suffix(" == false") {
        if !stripped.contains("||") && !stripped.contains("&&") {
            return stripped.to_owned();
        }
    }
    format!("!({text})")
}

/// Extracts `(domain, var, body)` from either `forall VAR in DOMAIN { BODY }` or the desugared
/// `(DOMAIN).into_iter().all(|VAR| { BODY })` form that `sugar::quantify` produces.
fn as_forall(tokens: &[Token]) -> Option<(Tokens, String, Tokens)> {
    let inner = unwrapped(tokens).unwrap_or(tokens);
    // Raw form: `forall VAR in DOMAIN { BODY }`
    if inner.first().is_some_and(|t| t.is("forall"))
        && inner.get(1).is_some_and(Token::is_ident)
        && inner.get(2).is_some_and(|t| t.is("in"))
    {
        let var = inner[1].text.clone();
        let mut depth = 0i32;
        let mut brace = None;
        for (i, t) in inner.iter().enumerate().skip(3) {
            match t.text.as_str() {
                "{" if depth == 0 => {
                    brace = Some(i);
                    break;
                }
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth -= 1,
                _ => {}
            }
        }
        let brace = brace?;
        let close = crate::sugar::matching_close(inner, brace)?;
        if close == inner.len() - 1 && brace > 3 {
            return Some((inner[3..brace].to_vec(), var, inner[brace + 1..close].to_vec()));
        }
        return None;
    }
    // Desugared form: `(DOMAIN).into_iter().all(|VAR| { BODY })`
    let mut depth = 0i32;
    let mut dot = None;
    for (i, t) in inner.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            "." if depth == 0 => {
                let tail = &inner[i..];
                if tail.len() >= 12
                    && tail[1].is("into_iter")
                    && tail[2].is("(")
                    && tail[3].is(")")
                    && tail[4].is(".")
                    && tail[5].is("all")
                    && tail[6].is("(")
                    && tail[7].is("|")
                    && tail[8].is_ident()
                    && tail[9].is("|")
                    && tail[10].is("{")
                {
                    dot = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let dot = dot?;
    let call_open = dot + 6;
    let call_close = crate::sugar::matching_close(inner, call_open)?;
    if call_close != inner.len() - 1 {
        return None;
    }
    let body_open = dot + 10;
    let body_close = crate::sugar::matching_close(inner, body_open)?;
    if body_close + 1 != call_close {
        return None;
    }
    let raw_domain = &inner[..dot];
    let domain = unwrapped(raw_domain).unwrap_or(raw_domain).to_vec();
    if domain.is_empty() {
        return None;
    }
    let var = inner[dot + 8].text.clone();
    let body = inner[body_open + 1..body_close].to_vec();
    Some((domain, var, body))
}

/// The guard of a claim, as Rust that is true where the claim is put to the test (and wherever a
/// fixed part of the guard turns the claim off), and as the text to report. None when the claim
/// is not an implication over the state.
pub fn antecedent(expr: &[Token], fixed: &BTreeSet<String>) -> Option<(Tokens, String)> {
    let line = expr.first().map_or(0, |t| t.line);
    let mut off: Vec<Tokens> = Vec::new();
    let mut guards: Vec<Tokens> = Vec::new();
    let mut rest: Tokens = expr.to_vec();
    loop {
        let parts = split_top(&rest, "||");
        if parts.len() < 2 {
            match unwrapped(&rest) {
                Some(inner) if !guards.is_empty() || !off.is_empty() => {
                    let inner = inner.to_vec();
                    if split_top(&inner, "||").len() < 2 {
                        break;
                    }
                    rest = inner;
                    continue;
                }
                _ => break,
            }
        }
        let (last, before) = parts.split_last()?;
        for part in before {
            if part.is_empty() {
                return None;
            }
            if is_fixed(part, fixed) { off.push(part.clone()) } else { guards.push(part.clone()) }
        }
        rest = last.clone();
    }
    if guards.is_empty() {
        if let Some((domain, var, body)) = as_forall(&rest) {
            let mut inner_fixed = fixed.clone();
            inner_fixed.remove(&var);
            let (inner_rust, inner_text) = antecedent(&body, &inner_fixed)?;
            let mut quant = toks("(", line);
            quant.extend(domain.iter().cloned());
            quant.extend(toks(&format!(").into_iter().any(|{var}| {{"), line));
            quant.extend(inner_rust);
            quant.extend(toks("})", line));
            let text = format!("exists {var} in {} {{ {inner_text} }}", pretty(&domain));
            if off.is_empty() {
                return Some((quant, text));
            }
            let mut out = toks("(", line);
            for (k, g) in off.iter().enumerate() {
                if k > 0 {
                    out.extend(toks("||", line));
                }
                out.extend(toks("(", line));
                out.extend(g.iter().cloned());
                out.extend(toks(")", line));
            }
            out.extend(toks("|| (", line));
            out.extend(quant);
            out.extend(toks("))", line));
            return Some((out, text));
        }
        return None;
    }
    let text = guards.iter().map(|g| negated(g)).collect::<Vec<_>>().join(" && ");
    // True where every guard is false (the claim is put to the test), or where a fixed part holds.
    let mut out = toks("(", line);
    for (k, g) in off.iter().chain(&guards).enumerate() {
        if k > 0 {
            out.extend(toks(if k < off.len() { "||" } else if k == off.len() { "|| !(" } else { "|| " }, line));
        } else if off.is_empty() {
            out.extend(toks("!(", line));
        }
        out.extend(toks("(", line));
        out.extend(g.iter().cloned());
        out.extend(toks(")", line));
    }
    out.extend(toks("))", line));
    Some((out, text))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn guard(expr: &str) -> Option<(String, String)> {
        let fixed: BTreeSet<String> = ["probe", "SCEN", "N"].into_iter().map(str::to_owned).collect();
        antecedent(&crate::lexer::lex(expr).unwrap(), &fixed).map(|(rust, text)| (pretty(&rust), text))
    }

    #[test]
    fn the_guard_is_every_disjunct_but_the_last() {
        let (rust, text) = guard("bit(w[3], 0) == false || old(w) == 0").unwrap();
        assert_eq!(text, "bit(w[3], 0)");
        assert_eq!(rust, "(!((bit(w[3], 0) == false)))");
        assert_eq!(guard("!a || !b || c").unwrap().1, "a && b");
        assert_eq!(guard("x < 3 || y").unwrap().1, "!(x < 3)");
        // A variant's brackets wrap the claim in `!v || (..)`.
        assert_eq!(guard("!probe || (w[1] == 0 || w[2] == 5)").unwrap().1, "!(w[1] == 0)");
    }

    #[test]
    fn a_guard_that_reads_no_state_turns_the_claim_off_and_is_not_asked() {
        assert!(guard("probe == false || w[1] == 0").is_none());
        assert!(guard("SCEN != 6 || ok(w)").is_none());
        assert!(guard("w[1] == 0").is_none());
        assert!(guard("(a || b) && c").is_none());
        let (rust, text) = guard("SCEN != 6 || !ready(w) || ok(w)").unwrap();
        assert_eq!(text, "ready(w)");
        assert_eq!(rust, "((SCEN != 6) || !((! ready(w))))");
    }

    #[test]
    fn forall_unwraps_to_exists_in_raw_and_desugared_forms() {
        let raw = guard("forall p in w { !p.done() || p.x == 1 }").unwrap();
        assert_eq!(raw.1, "exists p in w { p.done() }");
        assert_eq!(raw.0, "(w).into_iter().any(| p | { (!((! p.done()))) })");

        let desugared_tokens = crate::sugar::quantify(&crate::lexer::lex("forall p in w { !p.done() || p.x == 1 }").unwrap()).unwrap();
        let fixed: BTreeSet<String> = ["probe", "SCEN", "N"].into_iter().map(str::to_owned).collect();
        let (des_rust, des_text) = antecedent(&desugared_tokens, &fixed).unwrap();
        assert_eq!(des_text, "exists p in w { p.done() }");
        assert_eq!(pretty(&des_rust), raw.0);

        let nested = guard("forall a in 0..N { forall b in w { !a_ok(a, b) || done(a) } }").unwrap();
        assert_eq!(nested.1, "exists a in 0 .. N { exists b in w { a_ok(a, b) } }");

        let gated = guard("!probe || forall p in w { !p.done() || p.x == 1 }").unwrap();
        assert_eq!(gated.1, "exists p in w { p.done() }");
        assert!(gated.0.starts_with("((! probe) || (("), "{}", gated.0);

        assert!(guard("forall p in w { p.x == 1 }").is_none());
    }
}
