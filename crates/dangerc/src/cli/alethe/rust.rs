//! Translate total, side-effect-free Boolean functions and their postconditions.
//! Only a closed grammar is accepted. No identities or simplifications are
//! assumed of the function, even if a solver supplies them in its proof.
use crate::lexer::Token;
use std::collections::BTreeMap;

type Env<'a> = BTreeMap<&'a str, String>;

fn expression(tokens: &[Token], env: &Env<'_>, depth: u8) -> Option<String> {
    if depth > 40 || tokens.is_empty() {
        return None;
    }
    // Split only outside parentheses, in order of increasing Rust precedence.
    let mut level = 0usize;
    let mut split = None;
    let mut rank = 4;
    for (i, t) in tokens.iter().enumerate() {
        let precedence = match t.text.as_str() {
            "(" => {
                level += 1;
                continue;
            }
            ")" => {
                level = level.checked_sub(1)?;
                continue;
            }
            "||" => 1,
            "&&" => 2,
            "==" | "!=" => 3,
            _ => continue,
        };
        if level == 0 && precedence <= rank {
            if rank == 3 && precedence == 3 {
                return None;
            }
            rank = precedence;
            split = Some(i);
        }
    }
    if level != 0 {
        return None;
    }
    let sub = |ts: &[Token]| expression(ts, env, depth + 1);
    if let Some(i) = split {
        let a = sub(&tokens[..i])?;
        let b = sub(&tokens[i + 1..])?;
        return Some(match tokens[i].text.as_str() {
            "||" => format!("(or {a} {b})"),
            "&&" => format!("(and {a} {b})"),
            "==" => format!("(= {a} {b})"),
            "!=" => format!("(not (= {a} {b}))"),
            _ => return None,
        });
    }
    match tokens {
        [a] if a.is("true") || a.is("false") => Some(a.text.clone()),
        [a] if a.is_ident() => env.get(a.text.as_str()).cloned(),
        [a, inner @ .., b] if a.is("(") && b.is(")") => sub(inner),
        [a, inner @ ..] if a.is("!") => Some(format!("(not {})", sub(inner)?)),
        _ => None,
    }
}

fn lower(tokens: &[Token]) -> Option<super::Obligation> {
    let close = tokens.iter().position(|t| t.is("]"))?;
    let [hash, open, ensures, left, bar, ret, bar2, post @ .., right] = &tokens[..close] else {
        return None;
    };
    if !(hash.is("#")
        && open.is("[")
        && ensures.is("ensures")
        && left.is("(")
        && bar.is("|")
        && ret.is_ident()
        && bar2.is("|")
        && right.is(")"))
    {
        return None;
    }
    let mut rest = &tokens[close + 1..];
    if rest.first()?.is("pub") {
        rest = &rest[1..];
    }
    let [keyword, name, lparen, args @ ..] = rest else {
        return None;
    };
    if !keyword.is("fn") || !name.is_ident() || !lparen.is("(") {
        return None;
    }
    let mut env = Env::new();
    let mut query = String::from("(set-logic QF_UF)\n");
    let mut args = args;
    while !args.first()?.is(")") {
        let [id, colon, ty, tail @ ..] = args else {
            return None;
        };
        if !id.is_ident()
            || matches!(id.text.as_str(), "_" | "true" | "false" | "self")
            || !colon.is(":")
            || !ty.is("bool")
            || env.len() == 6
        {
            return None;
        }
        let key = format!("v{}", env.len());
        query += &format!("(declare-const {key} Bool)\n");
        if env.insert(&id.text, key).is_some() {
            return None;
        }
        args = if tail.first()?.is(",") {
            &tail[1..]
        } else if tail.first()?.is(")") {
            tail
        } else {
            return None;
        };
    }
    let [_, arrow, ty, brace, body @ .., end] = args else {
        return None;
    };
    if !arrow.is("->")
        || !ty.is("bool")
        || !brace.is("{")
        || !end.is("}")
        || matches!(ret.text.as_str(), "_" | "true" | "false" | "self")
    {
        return None;
    }
    let result = expression(body, &env, 0)?;
    if env.insert(&ret.text, result).is_some() {
        return None;
    }
    let ensures = expression(post, &env, 0)?;
    query += &format!("(assert (not {ensures}))\n(check-sat)");
    Some(super::Obligation {
        name: Some(name.text.clone()),
        query,
    })
}

pub(super) fn queries(text: &str) -> Result<Vec<super::Obligation>, String> {
    if text.len() > 65536 || !text.is_ascii() {
        return Err("expected a small ASCII Boolean contract".into());
    }
    let tokens = crate::lexer::lex(text).map_err(|e| e.to_string())?;
    if tokens.len() > 512 {
        return Err("Boolean contract exceeds 512 tokens".into());
    }
    // The closed expression grammar has no nested braces. Consume all
    // tokens, including anything trailing the last function.
    let mut names = std::collections::BTreeSet::new();
    let mut result = Vec::new();
    for item in tokens.split_inclusive(|t| t.is("}")) {
        let obligation = lower(item)
            .ok_or("expected #[ensures(|r| ...)] Boolean functions with pure expression bodies")?;
        if !names.insert(obligation.name.clone()) {
            return Err("duplicate certified function".into());
        }
        result.push(obligation);
    }
    if result.is_empty() {
        return Err("expected at least one certified function".into());
    }
    Ok(result)
}

#[test]
fn pure_expression_scope_and_precedence() {
    let f = "#[ensures(|r| r == (b && a))] pub fn both(a: bool,b: bool)->bool{ a && b }";
    assert!(queries(f).unwrap()[0]
        .query
        .contains("(not (= (and v0 v1) (and v1 v0)))"));
    assert!(
        queries(&f.replace("{ a && b }", "{ !a || a && b }")).unwrap()[0]
            .query
            .contains("(or (not v0) (and v0 v1))")
    );
    for bad in [
        String::new(),
        format!("{f} {f}"),
        format!("{f} fn unchecked() {{}}"),
        format!("{f} trailing"),
        format!(
            "{f} {}",
            f.replace("both", "other").replace("a && b", "panic!()")
        ),
        f.replace("a && b", "a && foo()"),
        f.replace("a && b", "a && c"),
        f.replace("a: bool", "a: u8"),
        f.replace("|r|", "|a|"),
        f.replace("pub fn", "unsafe fn"),
    ] {
        assert!(queries(&bad).is_err(), "{bad}");
    }
}
