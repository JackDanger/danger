use crate::ast::Tokens;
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
/// `exists` likewise to `any`, and `p.at(LABEL)` to `p.at_LABEL()`, so that a misspelled label is a
/// compile error.
pub fn quantify(tokens: &[Token]) -> Result<Tokens> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let label = t.is(".")
            && tokens.get(i + 1).is_some_and(|n| n.is("at"))
            && tokens.get(i + 2).is_some_and(|n| n.is("("))
            && tokens.get(i + 3).is_some_and(Token::is_ident)
            && tokens.get(i + 4).is_some_and(|n| n.is(")"));
        if label {
            out.extend(toks(&format!(".at_{}()", tokens[i + 3].text), t.line));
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
    Ok(out)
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
