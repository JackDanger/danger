use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{Error, Result};
use crate::lexer::{Kind, Token};

#[derive(Clone)]
struct Predicate {
    name: String,
    params: Vec<String>,
    body: Vec<Token>,
    line: u32,
}

const CLAIM_WORDS: &[&str] = &["invariant", "lemma", "transition", "cover", "property"];
const BRACED_ITEMS: &[&str] = &[
    "fn", "struct", "enum", "union", "trait", "impl", "mod", "spec", "record", "codes", "names",
    "proc", "machine", "monitor", "refines", "model", "recovery", "action",
];

pub fn expand(tokens: Vec<Token>) -> Result<Vec<Token>> {
    if !tokens.iter().any(|t| t.is("predicate")) {
        return Ok(tokens);
    }
    let (stripped, raw) = extract_predicates(&tokens, true)?;
    let expanded = resolve_all(raw)?;
    expand_scope(&stripped, &expanded)
}

fn close_delim(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(open) {
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "{" | "(" | "[" => depth += 1,
                "}" | ")" | "]" => depth -= 1,
                _ => {}
            }
            if depth == 0 {
                return Some(k);
            }
        }
    }
    None
}

fn skip_attrs_and_vis(tokens: &[Token], mut at: usize) -> (usize, usize) {
    while tokens.get(at).is_some_and(|t| t.is("#")) {
        let open = if tokens.get(at + 1).is_some_and(|t| t.is("!")) { at + 2 } else { at + 1 };
        at = close_delim(tokens, open).map_or(tokens.len(), |c| c + 1);
    }
    let vis_start = at;
    if tokens.get(at).is_some_and(|t| t.is("pub")) {
        at += 1;
        if tokens.get(at).is_some_and(|t| t.is("(")) {
            at = close_delim(tokens, at).map_or(tokens.len(), |c| c + 1);
        }
    }
    (vis_start, at)
}

fn item_end(tokens: &[Token], start: usize, kw_at: usize) -> usize {
    let kw = tokens.get(kw_at).map(|t| t.text.as_str()).unwrap_or("");
    let braced = BRACED_ITEMS.contains(&kw)
        || (kw == "fair" && tokens.get(kw_at + 1).is_some_and(|t| t.is("action")));
    let mut end = start;
    let mut depth = 0i32;
    while end < tokens.len() {
        let t = &tokens[end];
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "{" | "(" | "[" => depth += 1,
                "}" | ")" | "]" => depth -= 1,
                _ => {}
            }
        }
        end += 1;
        if depth == 0 && t.is(";") {
            break;
        }
        if depth == 0 && t.is("}") && braced {
            if tokens.get(end).is_some_and(|t| t.is(";")) {
                end += 1;
            }
            break;
        }
    }
    end.max(start + 1)
}

fn extract_predicates(tokens: &[Token], allow_pub: bool) -> Result<(Vec<Token>, Vec<Predicate>)> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut defs = Vec::new();
    let mut seen = BTreeSet::new();
    let mut at = 0;
    while at < tokens.len() {
        let (vis_start, kw_at) = skip_attrs_and_vis(tokens, at);
        let is_pred = tokens.get(kw_at).is_some_and(|t| t.is("predicate"))
            && tokens.get(kw_at + 1).is_some_and(Token::is_ident);
        let end = item_end(tokens, at, kw_at);
        if !is_pred {
            out.extend_from_slice(&tokens[at..end]);
            at = end;
            continue;
        }
        if !allow_pub && vis_start != kw_at {
            let line = tokens[vis_start].line;
            return Err(Error::at(line, "a `predicate` inside a `spec` takes no `pub`"));
        }
        let pred = parse_predicate(&tokens[kw_at..end])?;
        if !seen.insert(pred.name.clone()) {
            return Err(Error::at(pred.line, format!("duplicate predicate `{}`", pred.name)));
        }
        defs.push(pred);
        at = end;
    }
    Ok((out, defs))
}

fn parse_predicate(tokens: &[Token]) -> Result<Predicate> {
    let line = tokens[0].line;
    let name = tokens[1].text.clone();
    if !tokens.last().is_some_and(|t| t.is(";")) {
        return Err(Error::at(line, format!("predicate `{name}` must end with `;`")));
    }
    let mut pos = 2;
    let mut params = Vec::new();
    if tokens.get(pos).is_some_and(|t| t.is("(")) {
        let close = close_delim(tokens, pos)
            .ok_or_else(|| Error::at(line, format!("unclosed `(` in predicate `{name}`")))?;
        let mut seen = BTreeSet::new();
        for part in tokens[pos + 1..close].split(|t| t.is(",")) {
            if part.is_empty() {
                continue;
            }
            let [p] = part else {
                return Err(Error::at(
                    line,
                    format!("predicate `{name}` takes simple parameter names, like `predicate {name}(p): ...;`"),
                ));
            };
            if !p.is_ident() {
                return Err(Error::at(
                    p.line,
                    format!("predicate `{name}` parameter `{}` must be an identifier", p.text),
                ));
            }
            if !seen.insert(p.text.clone()) {
                return Err(Error::at(
                    p.line,
                    format!("parameter `{}` appears twice in predicate `{name}`", p.text),
                ));
            }
            params.push(p.text.clone());
        }
        pos = close + 1;
    }
    if !tokens.get(pos).is_some_and(|t| t.is(":")) {
        return Err(Error::at(
            line,
            format!("predicate `{name}` needs `:` before its body: `predicate {name}: ...;`"),
        ));
    }
    let body = tokens[pos + 1..tokens.len() - 1].to_vec();
    if body.is_empty() {
        return Err(Error::at(line, format!("predicate `{name}` has an empty body")));
    }
    Ok(Predicate { name, params, body, line })
}

fn resolve_all(raw: Vec<Predicate>) -> Result<BTreeMap<String, Predicate>> {
    let by_name: BTreeMap<String, Predicate> =
        raw.into_iter().map(|p| (p.name.clone(), p)).collect();
    let mut resolved: BTreeMap<String, Predicate> = BTreeMap::new();
    let mut visiting: Vec<String> = Vec::new();
    for name in by_name.keys() {
        resolve_one(name, &by_name, &mut resolved, &mut visiting)?;
    }
    Ok(resolved)
}

fn resolve_one(
    name: &str,
    by_name: &BTreeMap<String, Predicate>,
    resolved: &mut BTreeMap<String, Predicate>,
    visiting: &mut Vec<String>,
) -> Result<Predicate> {
    if let Some(done) = resolved.get(name) {
        return Ok(done.clone());
    }
    let pred = by_name[name].clone();
    if let Some(pos) = visiting.iter().position(|n| n == name) {
        let mut chain: Vec<&str> = visiting[pos..].iter().map(String::as_str).collect();
        chain.push(name);
        return Err(Error::at(pred.line, format!("cyclic predicate definition: {}", chain.join(" -> "))));
    }
    visiting.push(name.to_owned());
    let expanded_body = expand_expr(&pred.body, by_name, resolved, visiting)?;
    visiting.pop();
    let out = Predicate { body: expanded_body, ..pred };
    resolved.insert(name.to_owned(), out.clone());
    Ok(out)
}

fn expand_scope(tokens: &[Token], preds: &BTreeMap<String, Predicate>) -> Result<Vec<Token>> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut at = 0;
    while at < tokens.len() {
        let (_, kw_at) = skip_attrs_and_vis(tokens, at);
        let kw = tokens.get(kw_at).map(|t| t.text.as_str()).unwrap_or("");
        let end = item_end(tokens, at, kw_at);
        if kw == "spec" {
            let Some(open) = (kw_at..end).find(|&k| tokens[k].is("{")) else {
                out.extend_from_slice(&tokens[at..end]);
                at = end;
                continue;
            };
            let Some(close) = close_delim(tokens, open) else {
                out.extend_from_slice(&tokens[at..end]);
                at = end;
                continue;
            };
            let inner = &tokens[open + 1..close];
            let (stripped_inner, spec_raw) = extract_predicates(inner, false)?;
            let mut spec_preds = preds.clone();
            if !spec_raw.is_empty() {
                let mut merged: BTreeMap<String, Predicate> = preds.clone();
                for p in spec_raw {
                    if merged.contains_key(&p.name) {
                        return Err(Error::at(p.line, format!("duplicate predicate `{}`", p.name)));
                    }
                    merged.insert(p.name.clone(), p);
                }
                spec_preds = resolve_all(merged.into_values().collect())?;
            }
            out.extend_from_slice(&tokens[at..open + 1]);
            out.extend(expand_scope(&stripped_inner, &spec_preds)?);
            out.extend_from_slice(&tokens[close..end]);
            at = end;
            continue;
        }
        if preds.is_empty() {
            out.extend_from_slice(&tokens[at..end]);
            at = end;
            continue;
        }
        let claim_kw = if matches!(kw, "local" | "assumed")
            && tokens.get(kw_at + 1).is_some_and(|t| t.is("invariant"))
        {
            "invariant"
        } else {
            kw
        };
        if CLAIM_WORDS.contains(&claim_kw) {
            if let Some(colon) = find_top_punct(&tokens[kw_at..end], ":").map(|n| kw_at + n) {
                let semi = end - 1;
                out.extend_from_slice(&tokens[at..colon + 1]);
                out.extend(expand_expr_ready(&tokens[colon + 1..semi], preds)?);
                out.push(tokens[semi].clone());
                at = end;
                continue;
            }
        } else if kw == "refines" {
            if let Some(open) = (kw_at..end).find(|&k| tokens[k].is("{")) {
                if let Some(close) = close_delim(tokens, open) {
                    out.extend_from_slice(&tokens[at..open + 1]);
                    out.extend(expand_refines(&tokens[open + 1..close], preds)?);
                    out.extend_from_slice(&tokens[close..end]);
                    at = end;
                    continue;
                }
            }
        }
        out.extend_from_slice(&tokens[at..end]);
        at = end;
    }
    Ok(out)
}

fn find_top_punct(tokens: &[Token], needle: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate() {
        if t.kind == Kind::Punct {
            if depth == 0 && t.text == needle {
                return Some(k);
            }
            match t.text.as_str() {
                "{" | "(" | "[" => depth += 1,
                "}" | ")" | "]" => depth -= 1,
                _ => {}
            }
        }
    }
    None
}

fn expand_refines(tokens: &[Token], preds: &BTreeMap<String, Predicate>) -> Result<Vec<Token>> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut at = 0;
    while at < tokens.len() {
        let Some(rel_colon) = find_top_punct(&tokens[at..], ":") else {
            out.extend_from_slice(&tokens[at..]);
            break;
        };
        let colon = at + rel_colon;
        out.extend_from_slice(&tokens[at..colon + 1]);
        let val_start = colon + 1;
        let val_end = find_top_punct(&tokens[val_start..], ",")
            .map_or(tokens.len(), |n| val_start + n);
        out.extend(expand_expr_ready(&tokens[val_start..val_end], preds)?);
        if val_end < tokens.len() {
            out.push(tokens[val_end].clone());
            at = val_end + 1;
        } else {
            break;
        }
    }
    Ok(out)
}

fn is_path_or_member(tokens: &[Token], i: usize) -> bool {
    let prev = i.checked_sub(1).and_then(|k| tokens.get(k));
    if prev.is_some_and(|t| t.is(".") || t.is("::")) {
        return true;
    }
    let next = tokens.get(i + 1);
    if next.is_some_and(|t| t.is("::")) {
        return true;
    }
    false
}

fn is_binder_name(tokens: &[Token], i: usize) -> bool {
    let prev = i.checked_sub(1).and_then(|k| tokens.get(k));
    if prev.is_some_and(|t| matches!(t.text.as_str(), "forall" | "exists" | "for" | "let" | "mut")) {
        return true;
    }
    let next = tokens.get(i + 1);
    if prev.is_some_and(|t| t.is("{") || t.is(",")) && next.is_some_and(|t| t.is(":")) {
        return true;
    }
    false
}

fn split_args(tokens: &[Token]) -> Vec<&[Token]> {
    if tokens.is_empty() {
        return Vec::new();
    }
    let mut args = Vec::new();
    let mut start = 0;
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate() {
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "{" | "(" | "[" => depth += 1,
                "}" | ")" | "]" => depth -= 1,
                "," if depth == 0 => {
                    args.push(&tokens[start..k]);
                    start = k + 1;
                }
                _ => {}
            }
        }
    }
    if start < tokens.len() {
        args.push(&tokens[start..]);
    }
    args
}

fn substitute(body: &[Token], params: &[String], args: &[Vec<Token>], call_line: u32) -> Vec<Token> {
    let map: BTreeMap<&str, &[Token]> = params
        .iter()
        .zip(args.iter())
        .map(|(p, a)| (p.as_str(), a.as_slice()))
        .collect();
    let mut out = Vec::with_capacity(body.len() + 2);
    out.push(Token { kind: Kind::Punct, text: "(".to_owned(), line: call_line });
    for t in body {
        if t.kind == Kind::Ident {
            if let Some(arg) = map.get(t.text.as_str()) {
                if arg.len() == 1 {
                    out.push(arg[0].clone());
                } else {
                    out.push(Token { kind: Kind::Punct, text: "(".to_owned(), line: call_line });
                    out.extend(arg.iter().cloned());
                    out.push(Token { kind: Kind::Punct, text: ")".to_owned(), line: call_line });
                }
                continue;
            }
        }
        out.push(Token { line: call_line, ..t.clone() });
    }
    out.push(Token { kind: Kind::Punct, text: ")".to_owned(), line: call_line });
    out
}

fn expand_expr(
    tokens: &[Token],
    by_name: &BTreeMap<String, Predicate>,
    resolved: &mut BTreeMap<String, Predicate>,
    visiting: &mut Vec<String>,
) -> Result<Vec<Token>> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if t.kind == Kind::Ident && !is_path_or_member(tokens, i) && !is_binder_name(tokens, i) {
            if let Some(target_name) = by_name.get(&t.text).map(|p| p.name.clone()) {
                let target = resolve_one(&target_name, by_name, resolved, visiting)?;
                let (expanded, next) = apply_call(tokens, i, &target)?;
                out.extend(expanded);
                i = next;
                continue;
            }
        }
        out.push(t.clone());
        i += 1;
    }
    Ok(out)
}

fn expand_expr_ready(tokens: &[Token], preds: &BTreeMap<String, Predicate>) -> Result<Vec<Token>> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if t.kind == Kind::Ident && !is_path_or_member(tokens, i) && !is_binder_name(tokens, i) {
            if let Some(target) = preds.get(&t.text) {
                let (expanded, next) = apply_call(tokens, i, target)?;
                out.extend(expanded);
                i = next;
                continue;
            }
        }
        out.push(t.clone());
        i += 1;
    }
    Ok(out)
}

fn apply_call(tokens: &[Token], i: usize, target: &Predicate) -> Result<(Vec<Token>, usize)> {
    let call_line = tokens[i].line;
    if target.params.is_empty() {
        if tokens.get(i + 1).is_some_and(|n| n.is("(")) {
            return Err(Error::at(
                call_line,
                format!("predicate `{}` takes 0 arguments", target.name),
            ));
        }
        return Ok((substitute(&target.body, &[], &[], call_line), i + 1));
    }
    if !tokens.get(i + 1).is_some_and(|n| n.is("(")) {
        return Err(Error::at(
            call_line,
            format!(
                "predicate `{}` expects {} argument(s)",
                target.name,
                target.params.len()
            ),
        ));
    }
    let close = close_delim(tokens, i + 1)
        .ok_or_else(|| Error::at(call_line, format!("unclosed `(` in call to predicate `{}`", target.name)))?;
    let raw_args = split_args(&tokens[i + 2..close]);
    if raw_args.len() != target.params.len() {
        return Err(Error::at(
            call_line,
            format!(
                "predicate `{}` expects {} argument(s), got {}",
                target.name,
                target.params.len(),
                raw_args.len()
            ),
        ));
    }
    let args: Vec<Vec<Token>> = raw_args.into_iter().map(|a| a.to_vec()).collect();
    Ok((substitute(&target.body, &target.params, &args, call_line), close + 1))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::{lex, render};

    fn run(src: &str) -> Result<String> {
        Ok(render(&expand(lex(src)?)?))
    }

    #[test]
    fn expands_predicates_in_claims_only_with_precedence_parens() {
        let src = r#"
pub predicate waiting(p): proposer[p].at("ask") || proposer[p].at("wait");
predicate zero_arg: x == 0 && y == 1;
proc p { let waiting = 1; let z = waiting; }
lemma l by (): forall p in 0..2 { !waiting(p) || zero_arg };
invariant i: waiting(idx + 1) && !zero_arg;
"#;
        let out = run(src).unwrap();
        assert!(!out.contains("predicate waiting"), "{out}");
        assert!(out.contains("let waiting = 1 ; let z = waiting ;"), "{out}");
        assert!(out.contains("! ( proposer [ p ] . at ( \"ask\" ) || proposer [ p ] . at ( \"wait\" ) )"), "{out}");
        assert!(out.contains("|| ( x == 0 && y == 1 )"), "{out}");
        assert!(out.contains("proposer [ ( idx + 1 ) ]"), "{out}");
    }

    #[test]
    fn expands_transitively_and_detects_cycles_and_arity_errors() {
        let ok = run(
            r#"
predicate a(p): p > 0;
predicate b(q): a(q) && q < 5;
invariant ok: b(x);
"#,
        )
        .unwrap();
        assert!(ok.contains("invariant ok : ( ( x > 0 ) && x < 5 ) ;"), "{ok}");

        let cycle = run("predicate a(p): b(p);\npredicate b(p): a(p);\ninvariant bad: a(1);");
        assert!(cycle.unwrap_err().message.contains("cyclic predicate definition"));

        let arity = run("predicate a(p, q): p == q;\ninvariant bad: a(1);");
        assert!(arity.unwrap_err().message.contains("expects 2 argument(s), got 1"));

        let zero_arity = run("predicate a: x == 0;\ninvariant bad: a(1);");
        assert!(zero_arity.unwrap_err().message.contains("takes 0 arguments"));

        let missing_parens = run("predicate a(p): p == 0;\ninvariant bad: a;");
        assert!(missing_parens.unwrap_err().message.contains("expects 1 argument(s)"));
    }

    #[test]
    fn expands_inside_spec_and_refines_and_skips_member_names() {
        let src = r#"
predicate ready(v): v == 1 || v == 2;
spec S {
    predicate local_p(v): ready(v) && v < 3;
    var x: u64 = 0;
    action go() { x = 1; }
    invariant ok: local_p(x);
    cover c: ready(x);
    property live: eventually local_p(x);
}
refines S { x: s.ready(1) }
"#;
        let out = run(src).unwrap();
        assert!(out.contains("invariant ok : ( ( x == 1 || x == 2 ) && x < 3 ) ;"), "{out}");
        assert!(out.contains("cover c : ( x == 1 || x == 2 ) ;"), "{out}");
        assert!(out.contains("property live : eventually ( ( x == 1 || x == 2 ) && x < 3 ) ;"), "{out}");
        assert!(out.contains("refines S { x : s . ready ( 1 ) }"), "{out}");
    }

    #[test]
    fn simultaneous_substitution_does_not_clobber_swapped_params() {
        let out = run("predicate pair(a, b): a < b;\ninvariant ok: pair(b, a);").unwrap();
        assert!(out.contains("invariant ok : ( b < a ) ;"), "{out}");
    }
}
