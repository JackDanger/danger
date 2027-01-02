//! Components: a set of processes with its shared state, proved once with `assume` and `guarantee` at
//! its boundary, and used by a larger model in place of its steps (docs/formal-induction.md#components).
//!
//! In the component's own file:
//!
//! ```text
//! component gate {
//!     owns holders in 0..3, open;          // the words only its processes write, and their domains
//!     reads epoch in 0..EPOCHS;            // the words only the rest of the system writes
//!     assume epoch_grows: epoch >= old(epoch);
//!     guarantee bounded: holders <= 2;
//! }
//! ```
//!
//! Every `shared` word of the file is one it owns or reads, and no process of it writes a word it
//! reads. The file gets, for each word it reads, an `unfair` process that may at any step change the
//! word to any value of its domain that every `assume` about it allows (the most general environment),
//! each `guarantee` as a `transition` judged on the steps that change what it owns, and
//! `NAME_domain_WORD`, a transition that every change of an owned word lands in its domain.
//!
//! A larger model writes `component gate from "gate.dg";`. It gets the owned words as the component
//! declares them, and for each an `unfair` process that may change it to any value of its domain that
//! every `guarantee` allows (the component's steps, summarized), and each `assume` as a `transition`,
//! `gate_assume_NAME`, judged on the steps that change the word it reads, with `gate_domain_WORD` for
//! each word it reads. A component file uses no other component. No process of the larger
//! model may write an owned word. The words it reads are the larger model's, with the component's type
//! and initial value.
//!
//! An `invariant` or `transition` proved of the larger model holds of every run of the real system,
//! once the component's own claims are proved and `gate_assume_*` are proved here
//! (proofs/src/Components.antt, `every_run_keeps_both`). The summary is `unfair` and may stop, so only
//! a `guarantee NAME: P leads_to Q;` carries liveness over: a `property` in its own file, and
//! `__dgc_rely_gate_NAME` where it is used, which the search takes of every run rather than checks
//! (danger_rt::check::RELIED; docs/formal-induction.md#liveness-through-a-component).

use std::path::{Path, PathBuf};

use crate::ast::Tokens;
use crate::diag::{Error, Result};
use crate::cargo::json::Json;
use crate::imports::{top_items, Item};
use crate::lexer::{lex, Kind, Token};

/// The prefix of every name that a component's expansion writes: reserved, as `__` names are, but
/// let through the parser.
pub const GENERATED: &str = "__dgc_";

/// A word of a component's boundary: its name and the domain its summary or environment draws from.
#[derive(Debug, Clone)]
struct Word {
    name: String,
    domain: Option<(Tokens, Tokens)>,
}

/// A named predicate of a component's boundary.
#[derive(Debug, Clone)]
struct Rule {
    name: String,
    expr: Tokens,
}

impl Rule {
    /// `guarantee NAME: P leads_to Q;`: a promise about whole runs, not about one step.
    fn leads(&self) -> bool {
        self.expr.iter().any(|t| t.is("leads_to"))
    }
}

/// The name of a component's `leads_to` guarantee where a larger model uses it, which its search
/// takes of every run and does not check (danger_rt::check::RELIED).
pub const RELIED: &str = "__dgc_rely_";

#[derive(Debug, Clone, Default)]
struct Component {
    name: String,
    owns: Vec<Word>,
    reads: Vec<Word>,
    assumes: Vec<Rule>,
    guarantees: Vec<Rule>,
    line: u32,
}

/// A top-level `shared NAME: T = INIT;`.
#[derive(Debug, Clone)]
struct Declared {
    ty: Tokens,
    init: Tokens,
    tokens: Tokens,
}

fn starts_item(tokens: &[Token], at: usize) -> bool {
    at == 0 || matches!(tokens[at - 1].text.as_str(), ";" | "}") || tokens[at - 1].is("]")
}

/// The index after the bracket that closes the one at `open`.
fn closed(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(open) {
        if t.kind != Kind::Punct {
            continue;
        }
        match t.text.as_str() {
            "{" | "(" | "[" => depth += 1,
            "}" | ")" | "]" => {
                depth -= 1;
                if depth == 0 {
                    return Some(k + 1);
                }
            }
            _ => {}
        }
    }
    None
}

/// The top-level `shared` declarations of a file, by name.
fn declared(tokens: &[Token]) -> Vec<(String, Declared)> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut k = 0;
    while k < tokens.len() {
        let t = &tokens[k];
        if depth == 0 && t.is("shared") && tokens.get(k + 1).is_some_and(Token::is_ident) && tokens.get(k + 2).is_some_and(|c| c.is(":")) {
            let end = (k..tokens.len()).find(|&j| tokens[j].is(";")).unwrap_or(tokens.len());
            let eq = (k..end).find(|&j| tokens[j].is("=")).unwrap_or(end);
            out.push((
                tokens[k + 1].text.clone(),
                Declared { ty: tokens[k + 3..eq].to_vec(), init: tokens[(eq + 1).min(end)..end].to_vec(), tokens: tokens[k..(end + 1).min(tokens.len())].to_vec() },
            ));
            k = end + 1;
            continue;
        }
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "{" | "(" | "[" => depth += 1,
                "}" | ")" | "]" => depth -= 1,
                _ => {}
            }
        }
        k += 1;
    }
    out
}

fn words(tokens: &[Token], line: u32, what: &str) -> Result<Vec<Word>> {
    let mut out = Vec::new();
    for part in crate::sugar::split_top(tokens, ",") {
        let Some(name) = part.first().filter(|t| t.is_ident()) else {
            return Err(Error::at(line, format!("`{what}` lists the names of `shared` words: `{what} a in 0..4, b;`")));
        };
        let domain = match &part[1..] {
            [] => None,
            [word, rest @ ..] if word.is("in") => {
                let range = crate::sugar::split_top(rest, "..");
                match range.as_slice() {
                    [lo, hi] if !lo.is_empty() && !hi.is_empty() => Some((lo.clone(), hi.clone())),
                    _ => return Err(Error::at(line, format!("`{what} {} in A..B`: the domain is a range", name.text))),
                }
            }
            _ => return Err(Error::at(line, format!("`{what} {}`: write `{} in A..B` for its domain", name.text, name.text))),
        };
        out.push(Word { name: name.text.clone(), domain });
    }
    Ok(out)
}

/// `component NAME { .. }` from its `{`.
fn block(tokens: &[Token], name: &str, open: usize, line: u32) -> Result<(Component, usize)> {
    let end = closed(tokens, open).ok_or_else(|| Error::at(line, format!("`component {name}` is not closed")))?;
    let mut c = Component { name: name.to_owned(), line, ..Component::default() };
    let body = &tokens[open + 1..end - 1];
    let mut k = 0;
    while k < body.len() {
        let stop = (k..body.len()).find(|&j| body[j].is(";")).ok_or_else(|| Error::at(line, format!("`component {name}`: end each line with `;`")))?;
        let part = &body[k..stop];
        let at = part.first().map_or(line, |t| t.line);
        match part.first().map(|t| t.text.as_str()) {
            Some("owns") => c.owns.extend(words(&part[1..], at, "owns")?),
            Some("reads") => c.reads.extend(words(&part[1..], at, "reads")?),
            Some(word @ ("assume" | "guarantee")) => {
                let (Some(rule), Some(colon)) = (part.get(1).filter(|t| t.is_ident()), part.get(2)) else {
                    return Err(Error::at(at, format!("write `{word} NAME: EXPR;`")));
                };
                if !colon.is(":") || part.len() < 4 {
                    return Err(Error::at(at, format!("write `{word} {}: EXPR;`", rule.text)));
                }
                let rule = Rule { name: rule.text.clone(), expr: part[3..].to_vec() };
                if rule.leads() {
                    if word == "assume" {
                        return Err(Error::at(at, format!("`assume {}` is about whole runs: an `assume` of component `{name}` says what one step of the rest keeps", rule.name)));
                    }
                    if let Some(t) = rule.expr.iter().find(|t| t.is("old") || t.is("within")) {
                        return Err(Error::at(at, format!("`guarantee {}` is a `leads_to`, which says no `{}`: write `P leads_to Q` of the words at the boundary", rule.name, t.text)));
                    }
                }
                if word == "assume" { c.assumes.push(rule) } else { c.guarantees.push(rule) }
            }
            _ => return Err(Error::at(at, format!("`component {name}` holds `owns`, `reads`, `assume` and `guarantee` lines"))),
        }
        k = stop + 1;
    }
    if c.owns.is_empty() {
        return Err(Error::at(line, format!("`component {name}` owns no word: name what its processes write with `owns`")));
    }
    let all: Vec<&str> = c.owns.iter().chain(&c.reads).map(|w| w.name.as_str()).collect();
    if let Some(twice) = all.iter().enumerate().find(|(k, n)| all[..*k].contains(n)).map(|(_, n)| n) {
        return Err(Error::at(line, format!("`component {name}` names `{twice}` twice")));
    }
    Ok((c, end))
}

/// A `component NAME { .. }` of a file, and the tokens it spans.
type Own = (Component, std::ops::Range<usize>);
/// A `component NAME from "FILE";` of a file: the name, the file, its line, and the tokens it spans.
type Use = (String, String, u32, std::ops::Range<usize>);

/// Each `component NAME { .. }` and `component NAME from "FILE";` of a file, and what it declares.
fn found(tokens: &[Token]) -> Result<(Vec<Own>, Vec<Use>)> {
    let (mut own, mut used) = (Vec::new(), Vec::new());
    let mut depth = 0i32;
    let mut k = 0;
    while k < tokens.len() {
        let t = &tokens[k];
        if depth == 0 && t.is("component") && starts_item(tokens, k) && tokens.get(k + 1).is_some_and(Token::is_ident) {
            let name = tokens[k + 1].text.clone();
            let line = t.line;
            match tokens.get(k + 2) {
                Some(open) if open.is("{") => {
                    let (c, end) = block(tokens, &name, k + 2, line)?;
                    own.push((c, k..end));
                    k = end;
                    continue;
                }
                Some(from) if from.is("from") => {
                    let path = tokens.get(k + 3).filter(|p| p.kind == Kind::Literal && p.text.starts_with('"'));
                    let Some(path) = path.map(|p| p.text.trim_matches('"').to_owned()) else {
                        return Err(Error::at(line, format!("write `component {name} from \"FILE.dg\";`")));
                    };
                    if !tokens.get(k + 4).is_some_and(|s| s.is(";")) {
                        return Err(Error::at(line, format!("write `component {name} from \"{path}\";`")));
                    }
                    used.push((name, path, line, k..k + 5));
                    k += 5;
                    continue;
                }
                _ => {}
            }
        }
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "{" | "(" | "[" => depth += 1,
                "}" | ")" | "]" => depth -= 1,
                _ => {}
            }
        }
        k += 1;
    }
    Ok((own, used))
}

/// The shared words that `expr` names.
fn named<'a>(expr: &[Token], shared: &'a [(String, Declared)]) -> Vec<&'a str> {
    let mut out: Vec<&str> = Vec::new();
    for (k, t) in expr.iter().enumerate() {
        if !t.is_ident() || (k > 0 && (expr[k - 1].is(".") || expr[k - 1].is("::"))) {
            continue;
        }
        if let Some((name, _)) = shared.iter().find(|(n, _)| *n == t.text) {
            if !out.contains(&name.as_str()) {
                out.push(name);
            }
        }
    }
    out
}

/// `expr` with `old(x)` and `old.x` written `before(x)`, and a bare `x` written `after(x)`.
fn substituted(expr: &[Token], before: &dyn Fn(&str) -> Option<String>, after: &dyn Fn(&str) -> Option<String>) -> String {
    let mut out = String::new();
    let mut k = 0;
    while k < expr.len() {
        let t = &expr[k];
        let qualified = k > 0 && (expr[k - 1].is(".") || expr[k - 1].is("::"));
        if t.is("old") && !qualified {
            let inner = match (expr.get(k + 1), expr.get(k + 2), expr.get(k + 3)) {
                (Some(open), Some(name), Some(close)) if open.is("(") && close.is(")") && name.is_ident() => Some((name.text.as_str(), 4)),
                (Some(dot), Some(name), _) if dot.is(".") && name.is_ident() => Some((name.text.as_str(), 3)),
                _ => None,
            };
            if let Some(value) = inner.and_then(|(name, _)| before(name)) {
                out.push_str(&format!("({value}) "));
                k += inner.map_or(1, |(_, n)| n);
                continue;
            }
        }
        if t.is_ident() && !qualified {
            if let Some(value) = after(&t.text) {
                out.push_str(&format!("({value}) "));
                k += 1;
                continue;
            }
        }
        out.push_str(&t.text);
        out.push(' ');
        k += 1;
    }
    out
}

fn text(tokens: &[Token]) -> String {
    crate::lexer::render(tokens)
}

fn is_bool(ty: &[Token]) -> bool {
    matches!(ty, [t] if t.is("bool"))
}

/// `let NAME: T = ..;` drawing a value of the word's domain, and the condition under which the domain
/// has a value: a range of params may be empty, and `choose` of an empty range panics.
fn draw(local: &str, word: &Word, ty: &[Token], component: &str, line: u32) -> Result<(String, String)> {
    let ty_text = text(ty);
    if !matches!(ty, [t] if crate::parser::ATOMIC_PRIMS.contains(&t.text.as_str())) {
        return Err(Error::at(line, format!("component `{component}`: `{}` is a `{ty_text}`; a boundary word is a scalar `shared` word", word.name)));
    }
    let nonempty = |lo: &Tokens, hi: &Tokens, t: &str| format!("(({}) as {t}) < (({}) as {t})", text(lo), text(hi));
    Ok(match (&word.domain, is_bool(ty)) {
        (_, true) => (format!("let {local}: bool = choose(0..2usize) == 1;"), "true".to_owned()),
        (Some((lo, hi)), false) => (format!("let {local}: {ty_text} = choose((({}) as {ty_text})..(({}) as {ty_text}));", text(lo), text(hi)), nonempty(lo, hi, &ty_text)),
        (None, false) => {
            return Err(Error::at(line, format!("component `{component}`: give `{}` a domain, `{} in A..B`, for the values its other side may write", word.name, word.name)))
        }
    })
}

/// Refuses a domain on a `bool`: no claim would hold the other side to it.
fn fits(word: &Word, ty: &[Token], component: &str, line: u32) -> Result<()> {
    if is_bool(ty) && word.domain.is_some() {
        return Err(Error::at(line, format!("component `{component}`: `{}` is a `bool`, which takes no domain: name it alone", word.name)));
    }
    Ok(())
}

/// The items of a file that say what `name` means: those that declare it, and those of a kind that may
/// declare it inside. A param stands for every value, so its own value is left out.
fn meanings(items: &[Item], name: &str) -> Vec<(String, Tokens)> {
    const HOLDS_NAMES: [&str; 9] = ["codes", "names", "record", "impl", "mod", "trait", "use", "unsafe", "macro_rules"];
    let declares = |i: &&Item| {
        let after = matches!(i.keyword.as_str(), "const" | "static" | "extern" | "async") && matches!(i.name.as_str(), "fn" | "mut" | "");
        let inside = after || HOLDS_NAMES.contains(&i.keyword.as_str());
        i.name == name || (inside && i.tokens.iter().any(|t| t.is(name)))
    };
    let mut out: Vec<(String, Tokens)> = items
        .iter()
        .filter(declares)
        .filter(|i| !matches!(i.keyword.as_str(), "model" | "expect" | "accept" | "component"))
        .map(|i| {
            let end = if i.keyword == "param" { i.tokens.iter().position(|t| t.is("=")) } else { None };
            (i.keyword.clone(), i.tokens[..end.unwrap_or(i.tokens.len())].to_vec())
        })
        .collect();
    out.sort_by_key(|(_, tokens)| text(tokens));
    out
}

/// Holds the larger model to the component's meaning of each name on its boundary. The rules are
/// written again in the larger model, where a constant, a function or a process of the same name could
/// say something else than what the component's proof is about.
fn same_meanings(c: &Component, boundary: &[(String, Declared)], theirs: &[Token], ours: &[Token], line: u32) -> Result<()> {
    const FIXED: [&str; 16] =
        ["const", "static", "param", "shape", "fn", "struct", "enum", "type", "codes", "names", "record", "predicate", "impl", "mod", "trait", "macro_rules"];
    let (theirs, ours) = (top_items(theirs), top_items(ours));
    let rules = c.assumes.iter().chain(&c.guarantees).map(|r| &r.expr);
    let domains = c.owns.iter().chain(&c.reads).filter_map(|w| w.domain.as_ref()).flat_map(|(lo, hi)| [lo, hi]);
    let declared = boundary.iter().flat_map(|(_, d)| [&d.ty, &d.init]);
    let names = |tokens: &[Token]| tokens.iter().filter(|t| t.is_ident()).map(|t| t.text.clone()).collect::<Vec<_>>();
    let mut open: Vec<String> = rules.chain(domains).chain(declared).flat_map(|t| names(t)).collect();
    let mut seen: Vec<String> = boundary.iter().map(|(n, _)| n.clone()).collect();
    while let Some(name) = open.pop() {
        if seen.contains(&name) {
            continue;
        }
        let (there, here) = (meanings(&theirs, &name), meanings(&ours, &name));
        seen.push(name.clone());
        let same = there.len() == here.len() && there.iter().zip(&here).all(|(a, b)| text(&a.1) == text(&b.1));
        if !same || there.iter().any(|(keyword, _)| !FIXED.contains(&keyword.as_str())) {
            return Err(Error::at(
                line,
                format!("component `{}` speaks of `{name}` at its boundary, so this file and the component's must declare `{name}` alike, as a constant, a param, a type or a function", c.name),
            ));
        }
        open.extend(there.iter().flat_map(|(_, tokens)| names(tokens)));
    }
    Ok(())
}

/// Each `constraint` that holds of every model of a file, as text.
fn constraints(tokens: &[Token]) -> Vec<String> {
    let mut out = Vec::new();
    for item in top_items(tokens).iter().filter(|i| i.keyword == "model" && i.name.is_empty()) {
        for (k, _) in item.tokens.iter().enumerate().filter(|(_, t)| t.is("constraint")) {
            let end = (k..item.tokens.len()).find(|&j| item.tokens[j].is(";")).unwrap_or(item.tokens.len());
            out.push(text(&item.tokens[k + 1..end]));
        }
    }
    out
}

/// What the proof of a component takes for granted that the file using it, with the constraints
/// `stated`, does not state.
fn unstated(answer: &Json, stated: &[String]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for limit in answer.get("limits").array() {
        for taken in limit.get("bounds").array().iter().chain(limit.get("assumptions").array()) {
            let taken = lex(taken.text()).map_or_else(|_| taken.text().to_owned(), |t| text(&t));
            if !stated.contains(&taken) {
                out.push(format!("where `{taken}`, which this file does not state as a `constraint` of its `model`"));
            }
        }
        if limit.get("arithmetic").text() != "wrapping" {
            out.push("up to the first overflow".to_owned());
        }
        if !matches!(limit.get("outlives_panics"), Json::Bool(true)) {
            out.push("up to the first panic".to_owned());
        }
    }
    out.sort();
    out.dedup();
    out
}

/// Whether a file's code writes the word `name`.
fn writes(tokens: &[Token], name: &str) -> Option<u32> {
    for (k, t) in tokens.iter().enumerate() {
        if !t.is(name) || (k > 0 && (tokens[k - 1].is(".") || tokens[k - 1].is("::"))) {
            continue;
        }
        // `store x`, `store @seqcst x`, `fetch x += ..`, `swap x = ..`, `cas x: ..`
        let mut j = k;
        while j > 0 && (tokens[j - 1].is("@") || matches!(tokens[j - 1].text.as_str(), "relaxed" | "acquire" | "release" | "acqrel" | "seqcst" | "/")) {
            j -= 1;
        }
        if j > 0 && matches!(tokens[j - 1].text.as_str(), "store" | "fetch" | "swap" | "cas" | "cas_weak") {
            return Some(t.line);
        }
        // `x.store(..)` and the other atomic methods.
        if tokens.get(k + 1).is_some_and(|d| d.is("."))
            && tokens.get(k + 2).is_some_and(|m| matches!(m.text.as_str(), "store" | "swap" | "fetch_add" | "fetch_sub" | "fetch_and" | "fetch_or" | "fetch_xor" | "fetch_max" | "fetch_min" | "compare_exchange" | "compare_exchange_weak"))
        {
            return Some(t.line);
        }
    }
    None
}

/// The code of a file, by the name of the item it stands in.
fn code(tokens: &[Token]) -> Vec<(String, Tokens)> {
    top_items(tokens).into_iter().filter(|i| i.keyword != "spec").map(|i| (i.name, i.tokens)).collect()
}

/// `fn __dgc_same_T(a: T, b: T) -> bool { a == b }` for each type: an unchanged word, said without a
/// comparison in the claim's own text, which `audit` would turn.
fn same(ty: &[Token]) -> String {
    format!("__dgc_same_{}", text(ty))
}

fn same_fns(types: &[Tokens]) -> String {
    let mut seen: Vec<String> = Vec::new();
    let mut out = String::new();
    for ty in types {
        let t = text(ty);
        if !seen.contains(&t) {
            out.push_str(&format!("#[model] fn __dgc_same_{t}(a: {t}, b: {t}) -> bool {{ a == b }}\n"));
            if t != "bool" {
                out.push_str(&format!("#[model] fn __dgc_within_{t}(x: {t}, lo: {t}, hi: {t}) -> bool {{ lo <= x && x < hi }}\n"));
            }
            seen.push(t);
        }
    }
    out
}

/// `transition NAME: every change of WORD lands in its domain;`: the other side changes the word only
/// to a value of the domain, so a change to any other value is a step that the other side's proof did
/// not cover. The initial value is the declared one on both sides, in or out of the domain.
fn domain_claim(claim: &str, w: &Word, ty: &[Token]) -> Option<String> {
    let (lo, hi) = w.domain.as_ref().filter(|_| !is_bool(ty))?;
    let t = text(ty);
    Some(format!(
        "transition {claim}: __dgc_same_{t}(old({n}), {n}) || __dgc_within_{t}({n}, ({}) as {t}, ({}) as {t});\n",
        text(lo),
        text(hi),
        n = w.name
    ))
}

/// The one word that an `assume` speaks of.
fn assumed<'a>(c: &'a Component, rule: &Rule, shared: &[(String, Declared)]) -> Result<&'a Word> {
    let names = named(&rule.expr, shared);
    let reads: Vec<&Word> = c.reads.iter().filter(|w| names.contains(&w.name.as_str())).collect();
    match (reads.as_slice(), names.len()) {
        ([one], 1) => Ok(one),
        _ => Err(Error::at(
            rule.expr.first().map_or(c.line, |t| t.line),
            format!("`assume {}` of component `{}` speaks of one word that it `reads`, and of no other shared word", rule.name, c.name),
        )),
    }
}

fn lexed(source: &str, line: u32) -> Result<Tokens> {
    let mut tokens = lex(source)?;
    tokens.iter_mut().for_each(|t| t.line = line);
    Ok(tokens)
}

/// The component in its own file: its most general environment and its guarantees as claims.
fn own(c: &Component, tokens: &[Token]) -> Result<String> {
    let shared = declared(tokens);
    let ty = |w: &Word| -> Result<&Declared> {
        shared.iter().find(|(n, _)| *n == w.name).map(|(_, d)| d).ok_or_else(|| Error::at(c.line, format!("component `{}` names `{}`, which is no `shared` word of this file", c.name, w.name)))
    };
    for (name, _) in &shared {
        if !c.owns.iter().chain(&c.reads).any(|w| w.name == *name) {
            return Err(Error::at(c.line, format!("`shared {name}` is neither owned nor read by component `{}`: every shared word of its file is on its boundary", c.name)));
        }
    }
    for w in c.owns.iter().chain(&c.reads) {
        fits(w, &ty(w)?.ty, &c.name, c.line)?;
    }
    for (proc, code) in code(tokens) {
        for w in &c.reads {
            if let Some(line) = writes(&code, &w.name) {
                return Err(Error::at(line, format!("`{proc}` writes `{}`, which component `{}` reads: only its other side writes it", w.name, c.name)));
            }
        }
    }
    let mut out = String::new();
    let mut types = Vec::new();
    for w in &c.reads {
        let d = ty(w)?;
        types.push(d.ty.clone());
        let (draw, nonempty) = draw("__dgc_n", w, &d.ty, &c.name, c.line)?;
        let mut guards = Vec::new();
        for rule in &c.assumes {
            if assumed(c, rule, &shared)?.name == w.name {
                let here = |n: &str| (n == w.name).then(|| "__dgc_c".to_owned());
                let next = |n: &str| (n == w.name).then(|| "__dgc_n".to_owned());
                guards.push(format!("({})", substituted(&rule.expr, &here, &next)));
            }
        }
        let guard = if guards.is_empty() { "true".to_owned() } else { guards.join(" && ") };
        out.push_str(&format!(
            "#[model] proc __dgc_env_{}_{} unfair {{ loop {{ choose {{ step => {{ let __dgc_c: {} = load {}; if {nonempty} {{ {draw} let _ = cas {}: __dgc_c => (if {guard} {{ __dgc_n }} else {{ __dgc_c }}); }} }} stop => {{ break; }} }} }} }}\n",
            c.name,
            w.name,
            text(&d.ty),
            w.name,
            w.name
        ));
    }
    for w in &c.owns {
        types.push(ty(w)?.ty.clone());
    }
    for w in &c.owns {
        out.push_str(&domain_claim(&format!("{}_domain_{}", c.name, w.name), w, &ty(w)?.ty).unwrap_or_default());
    }
    let unchanged: Vec<String> = c.owns.iter().map(|w| Ok(format!("{}(old({}), {})", same(&ty(w)?.ty), w.name, w.name))).collect::<Result<_>>()?;
    let names: Vec<String> = top_items(tokens).into_iter().filter(|i| matches!(i.keyword.as_str(), "proc" | "machine")).map(|i| i.name).collect();
    for rule in &c.guarantees {
        if rule.leads() {
            if let Some(t) = rule.expr.iter().find(|t| t.is_ident() && names.contains(&t.text)) {
                return Err(Error::at(t.line, format!("`guarantee {}` names `{}`: a guarantee says only what the words at the boundary show", rule.name, t.text)));
            }
            // Proved as any property here: for every run of the most general environment, which is unfair.
            out.push_str(&format!("property {}: {};\n", rule.name, text(&rule.expr)));
        } else {
            out.push_str(&format!("transition {}: ({}) || ({});\n", rule.name, unchanged.join(" && "), text(&rule.expr)));
        }
    }
    out.push_str(&same_fns(&types));
    Ok(out)
}

/// A component where a larger model uses it: its words, its steps summarized by its guarantees, and
/// its assumptions as claims of the larger model.
fn used(name: &str, path: &str, line: u32, tokens: &[Token], file: &Path) -> Result<String> {
    let at = |message: String| Error::at(line, message);
    let source: PathBuf = file.parent().unwrap_or(Path::new(".")).join(path);
    let whole = std::fs::read_to_string(&source).map_err(|e| at(format!("component `{name}`: cannot read {}: {e}", source.display())))?;
    let theirs = lex(&whole).map_err(|e| at(format!("{}:{}: {}", source.display(), e.line, e.message)))?;
    let (own, _) = found(&theirs).map_err(|e| at(format!("{}:{}: {}", source.display(), e.line, e.message)))?;
    let Some((c, _)) = own.into_iter().find(|(c, _)| c.name == name) else {
        return Err(at(format!("{} declares no `component {name} {{ .. }}`", source.display())));
    };
    let their_shared = declared(&theirs);
    let ours = declared(tokens);
    let word = |w: &Word| -> Result<&Declared> {
        their_shared.iter().find(|(n, _)| *n == w.name).map(|(_, d)| d).ok_or_else(|| at(format!("component `{name}` names `{}`, which {} does not declare `shared`", w.name, source.display())))
    };
    for w in &c.owns {
        if ours.iter().any(|(n, _)| *n == w.name) {
            return Err(at(format!("`shared {}` is owned by component `{name}`, which declares it: take this declaration out", w.name)));
        }
    }
    for w in &c.reads {
        let theirs = word(w)?;
        let Some((_, mine)) = ours.iter().find(|(n, _)| *n == w.name) else {
            return Err(at(format!("component `{name}` reads `{}`: declare `shared {}: {} = {};` here, as {} does", w.name, w.name, text(&theirs.ty), text(&theirs.init), source.display())));
        };
        if text(&mine.ty) != text(&theirs.ty) || text(&mine.init) != text(&theirs.init) {
            return Err(at(format!(
                "component `{name}` was proved with `shared {}: {} = {};`, and this file declares `{}` = `{}`",
                w.name,
                text(&theirs.ty),
                text(&theirs.init),
                text(&mine.ty),
                text(&mine.init)
            )));
        }
    }
    for (proc, code) in code(tokens) {
        for w in &c.owns {
            if let Some(l) = writes(&code, &w.name) {
                return Err(Error::at(l, format!("`{proc}` writes `{}`, which component `{name}` owns: only its summary writes it here", w.name)));
            }
        }
    }
    let boundary: Vec<(String, Declared)> =
        c.owns.iter().chain(&c.reads).map(|w| Ok((w.name.clone(), word(w)?.clone()))).collect::<Result<_>>()?;
    for w in c.owns.iter().chain(&c.reads) {
        fits(w, &word(w)?.ty, name, line)?;
    }
    same_meanings(&c, &boundary, &theirs, tokens, line)?;
    let mut out = String::new();
    let mut types = Vec::new();
    for w in &c.owns {
        let d = word(w)?;
        out.push_str(&text(&d.tokens));
        out.push('\n');
        types.push(d.ty.clone());
    }
    for w in &c.owns {
        let d = word(w)?;
        let (draw, nonempty) = draw("__dgc_n", w, &d.ty, name, line)?;
        // What the guarantees read beside this word, loaded before the step: a value another process
        // writes in between makes the summary take more steps than the component, never fewer. The
        // guard is judged in the step that writes, so a proof needs no fact about where it stands.
        let mut others: Vec<&str> = Vec::new();
        for rule in c.guarantees.iter().filter(|r| !r.leads()) {
            for n in named(&rule.expr, &boundary) {
                if n != w.name && !others.contains(&n) {
                    others.push(n);
                }
            }
        }
        let mut loads = String::new();
        for o in &others {
            let od = &boundary.iter().find(|(n, _)| n == o).expect("a boundary word").1;
            loads.push_str(&format!("let __dgc_o_{o}: {} = load {o}; ", text(&od.ty)));
        }
        let here = |n: &str| if n == w.name { Some("__dgc_c".to_owned()) } else { others.contains(&n).then(|| format!("__dgc_o_{n}")) };
        let next = |n: &str| if n == w.name { Some("__dgc_n".to_owned()) } else { others.contains(&n).then(|| format!("__dgc_o_{n}")) };
        let guards: Vec<String> = c.guarantees.iter().filter(|r| !r.leads()).map(|rule| format!("({})", substituted(&rule.expr, &here, &next))).collect();
        let guard = if guards.is_empty() { "true".to_owned() } else { guards.join(" && ") };
        out.push_str(&format!(
            "#[model] proc __dgc_{name}_{} unfair {{ loop {{ choose {{ step => {{ let __dgc_c: {} = load {}; {loads}if {nonempty} {{ {draw} let _ = cas {}: __dgc_c => (if {guard} {{ __dgc_n }} else {{ __dgc_c }}); }} }} stop => {{ break; }} }} }} }}\n",
            w.name,
            text(&d.ty),
            w.name,
            w.name
        ));
    }
    // A guarantee about one state is an invariant of the summary, which this file proves again as a
    // lemma: the summary keeps it, and no other process here writes what the component owns.
    for rule in c.guarantees.iter().filter(|r| !r.leads() && !r.expr.iter().any(|t| t.is("old"))) {
        out.push_str(&format!("lemma {name}_{}: {};\n", rule.name, text(&rule.expr)));
    }
    // A promise about whole runs, proved in the component's own file: every run here is taken to keep
    // it, so a run in which the summary stops short of it is no run of the real system.
    for rule in c.guarantees.iter().filter(|r| r.leads()) {
        out.push_str(&format!("property {RELIED}{name}_{}: {};\n", rule.name, text(&rule.expr)));
    }
    for w in &c.reads {
        let d = word(w)?;
        types.push(d.ty.clone());
        out.push_str(&domain_claim(&format!("{name}_domain_{}", w.name), w, &d.ty).unwrap_or_default());
    }
    for rule in &c.assumes {
        let w = assumed(&c, rule, &boundary)?;
        let d = word(w)?;
        types.push(d.ty.clone());
        out.push_str(&format!("transition {name}_assume_{}: {}(old({}), {}) || ({});\n", rule.name, same(&d.ty), w.name, w.name, text(&rule.expr)));
    }
    out.push_str(&same_fns(&types));
    Ok(out)
}

/// The tokens of `file` with each component written out: in its own file, with its environment and
/// its guarantees as claims; where it is used, with its summary and its assumptions as claims.
pub fn resolve(tokens: Tokens, file: &Path) -> Result<Tokens> {
    // What the expansion writes is trusted as written: a `__dgc_rely_` property is taken, not checked.
    if let Some(t) = tokens.iter().find(|t| t.is_ident() && t.text.starts_with(GENERATED)) {
        return Err(Error::at(t.line, format!("`{}`: names starting with `__` are reserved for the compiler", t.text)));
    }
    if !tokens.iter().any(|t| t.is("component")) {
        return Ok(tokens);
    }
    let (own_found, used_found) = found(&tokens)?;
    if own_found.is_empty() && used_found.is_empty() {
        return Ok(tokens);
    }
    if own_found.len() > 1 {
        return Err(Error::at(own_found[1].0.line, "a file is one component: put each in a file of its own"));
    }
    let mut cut: Vec<(std::ops::Range<usize>, String, u32)> = Vec::new();
    let mut rest: Tokens = Vec::new();
    let spans: Vec<std::ops::Range<usize>> = own_found.iter().map(|(_, r)| r.clone()).chain(used_found.iter().map(|u| u.3.clone())).collect();
    for (k, t) in tokens.iter().enumerate() {
        if !spans.iter().any(|s| s.contains(&k)) {
            rest.push(t.clone());
        }
    }
    for (c, span) in &own_found {
        cut.push((span.clone(), own(c, &rest)?, c.line));
    }
    for (name, path, line, span) in &used_found {
        if own_found.iter().any(|(c, _)| c.name == *name) {
            return Err(Error::at(*line, format!("this file is component `{name}` itself")));
        }
        if let Some((c, _)) = own_found.first() {
            return Err(Error::at(*line, format!("component `{}` uses component `{name}`: a component file uses no other component yet", c.name)));
        }
        cut.push((span.clone(), used(name, path, *line, &rest, file)?, *line));
    }
    let mut out = rest;
    for (_, generated, line) in cut {
        out.extend(lexed(&generated, line)?);
    }
    Ok(out)
}

/// Set once the `leads_to` guarantees of the components a file uses are checked, for the runs of
/// danger that this one starts.
const HELD: &str = "DANGER_COMPONENTS_HELD";

/// Each `param NAME: T = VALUE;` of a file with the value its checks run at: the one its `model { .. }`
/// gives, or else its own. A `-D` setting reaches every file alike, so it is left to them.
fn values(tokens: &[Token]) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = Vec::new();
    let value = |from: usize| (from..tokens.len()).find(|&j| tokens[j].is(";") || tokens[j].is("}")).map(|end| text(&tokens[from..end]));
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate() {
        if depth == 0 && t.is("param") && tokens.get(k + 1).is_some_and(Token::is_ident) {
            if let Some(eq) = (k..tokens.len()).take_while(|&j| !tokens[j].is(";")).find(|&j| tokens[j].is("=")) {
                if let Some(v) = value(eq + 1) {
                    out.push((tokens[k + 1].text.clone(), v));
                }
            }
        }
        if depth == 0 && t.is("model") && tokens.get(k + 1).is_some_and(|o| o.is("{")) {
            let end = closed(tokens, k + 1).unwrap_or(tokens.len());
            let mut j = k + 2;
            while j + 2 < end {
                if tokens[j].is_ident() && tokens[j + 1].is("=") && (tokens[j - 1].is("{") || tokens[j - 1].is(";")) {
                    if let (Some(v), Some(slot)) = (value(j + 2), out.iter_mut().find(|(n, _)| *n == tokens[j].text)) {
                        slot.1 = v;
                    }
                }
                j += 1;
            }
        }
        match t.text.as_str() {
            "{" | "(" | "[" if t.kind == Kind::Punct => depth += 1,
            "}" | ")" | "]" if t.kind == Kind::Punct => depth -= 1,
            _ => {}
        }
    }
    out
}

/// Before `danger check FILE.dg`, `danger test FILE.dg` or `danger audit FILE.dg`: each component that the file uses with a
/// `leads_to` guarantee must pass `danger check` in its own file, since the search takes that guarantee
/// of every run. Gives the exit code of a refusal, or none.
pub(crate) fn refused_checks(args: &[String]) -> Option<std::process::ExitCode> {
    let command = args.first().map(String::as_str).filter(|c| matches!(*c, "check" | "test" | "audit"))?;
    if std::env::var_os(HELD).is_some() {
        return None;
    }
    if args.iter().take_while(|a| *a != "--").any(|a| matches!(a.as_str(), "-h" | "--help" | "--no-liveness")) {
        return None;
    }
    let json = args.iter().any(|a| a == "--json" || a == "--brief");
    let file = args.iter().skip(1).take_while(|a| *a != "--").find(|a| a.ends_with(".dg")).map(PathBuf::from)?;
    let text = std::fs::read_to_string(&file).ok()?;
    if !text.contains("component") {
        return None;
    }
    let tokens = lex(&text).ok()?;
    let (_, used) = found(&tokens).ok()?;
    let exe = std::env::current_exe().ok()?;
    for (name, path, line, _) in used {
        let source = file.parent().unwrap_or(Path::new(".")).join(&path);
        let Some(theirs) = std::fs::read_to_string(&source).ok().and_then(|t| lex(&t).ok()) else { continue };
        let Ok((own, _)) = found(&theirs) else { continue };
        let Some((c, _)) = own.iter().find(|(c, _)| c.name == name) else { continue };
        let Some(rule) = c.guarantees.iter().find(|r| r.leads()) else { continue };
        // The promise is checked at the values of the params this file runs with, where both declare one.
        let ours = values(&tokens);
        let mut run = std::process::Command::new(&exe);
        for (param, value) in values(&theirs) {
            if let Some((_, mine)) = ours.iter().find(|(n, v)| *n == param && *v != value) {
                run.arg(format!("-D{param}={mine}"));
            }
        }
        let out = run.arg("check").arg(&source).arg("--json").env(HELD, "1").output();
        let answer = out.ok().and_then(|o| crate::cargo::json::Json::parse(&String::from_utf8_lossy(&o.stdout)).ok());
        let outcome = answer.as_ref().map_or("none", |a| a.get("outcome").text()).to_owned();
        if outcome == "pass" {
            continue;
        }
        let why = format!(
            "{}:{line}: component `{name}` does not pass `danger check {}` (it says `{outcome}`), so no run here may be taken to keep its `guarantee {}`",
            file.display(),
            source.display(),
            rule.name
        );
        let next = format!("danger check {}", source.display());
        if json {
            let q = crate::cli::quoted;
            println!(
                r#"{{"version":1,"command":{},"outcome":"refused","exit_code":3,"message":{},"open":[{{"claim":{},"kind":"component","outcome":"refused","reason":{},"next":{}}}],"next":[{}],"full":{}}}"#,
                q(command),
                q(&why),
                q(&name),
                q(&why),
                q(&next),
                q(&next),
                q(&format!("danger check {} --json", file.display()))
            );
        } else {
            println!("REFUSED: {why}\n  next: {next}");
        }
        return Some(std::process::ExitCode::from(3));
    }
    std::env::set_var(HELD, "1");
    None
}

/// Before `danger prove FILE.dg`: each component that the file uses must be proved in its own file,
/// or the use is refused, since what the file proves rests on the component's guarantees. Gives the
/// exit code of a refusal, or none.
pub(crate) fn refused_uses(args: &[std::ffi::OsString]) -> Option<std::process::ExitCode> {
    let strings: Vec<String> = args.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    let json = strings.iter().any(|a| a == "--json" || a == "--brief");
    let file = strings.iter().take_while(|a| *a != "--").find(|a| a.ends_with(".dg")).map(PathBuf::from)?;
    let text = std::fs::read_to_string(&file).ok()?;
    let tokens = lex(&text).ok()?;
    let (_, used) = found(&tokens).ok()?;
    let exe = std::env::current_exe().ok()?;
    let stated = constraints(&tokens);
    for (name, path, line, _) in used {
        let source = file.parent().unwrap_or(Path::new(".")).join(&path);
        let out = std::process::Command::new(&exe).arg("prove").arg(&source).arg("--json").output();
        let answer = out.ok().and_then(|o| Json::parse(&String::from_utf8_lossy(&o.stdout)).ok());
        let outcome = answer.as_ref().map_or("none", |a| a.get("outcome").text()).to_owned();
        // A proof at the model's values of some params says nothing of the values this file runs with.
        let mut fixed: Vec<String> = answer
            .iter()
            .flat_map(|a| a.get("limits").array().iter())
            .flat_map(|l| match l.get("fixed") {
                Json::Object(entries) => entries.iter().map(|(k, _)| k.clone()).collect::<Vec<_>>(),
                _ => Vec::new(),
            })
            .collect();
        fixed.sort();
        fixed.dedup();
        let taken = answer.as_ref().map(|a| unstated(a, &stated)).unwrap_or_default();
        if outcome == "settled" && fixed.is_empty() && taken.is_empty() {
            continue;
        }
        let why = if outcome == "settled" && fixed.is_empty() {
            format!(
                "{}:{line}: component `{name}` is proved in {} only {}, so nothing this file proves may rest on its guarantees",
                file.display(),
                source.display(),
                taken.join(", and ")
            )
        } else if outcome == "settled" {
            format!(
                "{}:{line}: component `{name}` is proved in {} only at its model's values of {}, so nothing this file proves may rest on its guarantees",
                file.display(),
                source.display(),
                fixed.join(", ")
            )
        } else {
            format!(
                "{}:{line}: component `{name}` is not proved in {} (its prove says `{outcome}`), so nothing this file proves may rest on its guarantees",
                file.display(),
                source.display()
            )
        };
        let next = format!("danger prove {}", source.display());
        if json {
            let q = crate::cli::quoted;
            println!(
                r#"{{"version":1,"command":"prove","outcome":"refused","exit_code":3,"message":{},"open":[{{"claim":{},"kind":"component","outcome":"refused","reason":{},"next":{}}}],"next":[{}],"full":{}}}"#,
                q(&why),
                q(&name),
                q(&why),
                q(&next),
                q(&next),
                q(&format!("danger prove {} --json", file.display()))
            );
        } else {
            println!("REFUSED: {why}\n  next: {next}");
        }
        return Some(std::process::ExitCode::from(3));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expand(src: &str, file: &Path) -> std::result::Result<String, String> {
        let tokens = lex(src).map_err(|e| e.to_string())?;
        resolve(tokens, file).map(|t| text(&t)).map_err(|e| e.to_string())
    }

    const GATE: &str = "component gate { owns state in 0..8; reads epoch in 0..3; assume grows: epoch >= old(epoch); guarantee bounded: state <= 4; }\n\
        shared state: u64 = 0;\nshared epoch: u64 = 0;\nproc closer { let _ = cas state: 0 => 4; }\n";

    /// A directory of its own for each test, under the system's temporary directory.
    fn dir(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("dgc-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        std::fs::write(d.join("gate.dg"), GATE).unwrap();
        d
    }

    #[test]
    fn a_component_file_gets_an_environment_and_its_guarantees_as_transitions() {
        let out = expand(GATE, Path::new("gate.dg")).unwrap();
        assert!(out.contains("proc __dgc_env_gate_epoch unfair"), "{out}");
        assert!(out.contains("transition bounded"), "{out}");
        assert!(out.contains("transition gate_domain_state"), "{out}");
    }

    #[test]
    fn a_component_may_not_write_what_it_reads() {
        let src = GATE.replace("let _ = cas state: 0 => 4;", "store epoch = 1;");
        let err = expand(&src, Path::new("gate.dg")).unwrap_err();
        assert!(err.contains("epoch"), "{err}");
    }

    #[test]
    fn every_shared_word_of_a_component_is_on_its_boundary() {
        let src = format!("{GATE}shared other: u64 = 0;\n");
        let err = expand(&src, Path::new("gate.dg")).unwrap_err();
        assert!(err.contains("other"), "{err}");
    }

    #[test]
    fn a_use_gets_a_summary_and_the_assumptions_as_transitions() {
        let d = dir("use");
        let out = expand("component gate from \"gate.dg\";\nshared epoch: u64 = 0;\nproc bump { store epoch = 1; }\n", &d.join("system.dg")).unwrap();
        assert!(out.contains("proc __dgc_gate_state unfair"), "{out}");
        assert!(out.contains("transition gate_assume_grows"), "{out}");
        assert!(out.contains("lemma gate_bounded"), "{out}");
    }

    #[test]
    fn a_use_may_not_write_what_the_component_owns() {
        let d = dir("owns");
        let err = expand("component gate from \"gate.dg\";\nshared epoch: u64 = 0;\nproc p { store state = 1; }\n", &d.join("system.dg")).unwrap_err();
        assert!(err.contains("state"), "{err}");
    }

    #[test]
    fn a_use_declares_what_the_component_reads_as_the_component_does() {
        let d = dir("init");
        let err = expand("component gate from \"gate.dg\";\nshared epoch: u64 = 1;\n", &d.join("system.dg")).unwrap_err();
        assert!(err.contains("epoch"), "{err}");
    }

    #[test]
    fn a_leads_to_guarantee_is_a_property_there_and_taken_where_it_is_used() {
        let gate = GATE.replace("guarantee bounded: state <= 4;", "guarantee bounded: state <= 4; guarantee closes: epoch >= 1 leads_to state == 4;");
        let own = expand(&gate, Path::new("gate.dg")).unwrap();
        assert!(own.contains("property closes"), "{own}");
        let d = dir("leads");
        std::fs::write(d.join("gate.dg"), &gate).unwrap();
        let out = expand("component gate from \"gate.dg\";\nshared epoch: u64 = 0;\nproc bump { store epoch = 1; }\n", &d.join("system.dg")).unwrap();
        assert!(out.contains(&format!("property {RELIED}gate_closes")), "{out}");
        assert!(!out.contains("lemma gate_closes"), "{out}");
        let guard = out.split("proc __dgc_gate_state").nth(1).unwrap_or_default();
        assert!(!guard.split("lemma").next().unwrap_or_default().contains("leads_to"), "{out}");
    }

    #[test]
    fn a_leads_to_guarantee_says_no_old_no_within_and_no_process() {
        for (bad, says) in [("old(state) == 0 leads_to state == 4", "old"), ("epoch >= 1 leads_to state == 4 within 3", "within"), ("closer.done() leads_to state == 4", "closer")] {
            let gate = GATE.replace("guarantee bounded: state <= 4;", &format!("guarantee closes: {bad};"));
            let err = expand(&gate, Path::new("gate.dg")).unwrap_err();
            assert!(err.contains(says), "{err}");
        }
        let err = expand(&GATE.replace("assume grows: epoch >= old(epoch);", "assume grows: epoch >= 0 leads_to epoch >= 1;"), Path::new("gate.dg")).unwrap_err();
        assert!(err.contains("whole runs"), "{err}");
    }

    #[test]
    fn no_file_names_what_the_expansion_writes() {
        let err = expand("shared x: u64 = 0;\nproperty __dgc_rely_x: x == 0 leads_to x == 1;\n", Path::new("x.dg")).unwrap_err();
        assert!(err.contains("reserved"), "{err}");
    }

    #[test]
    fn a_components_check_runs_at_the_values_of_the_file_that_uses_it() {
        let tokens = lex("param N: u64 = 2;\nparam K: u64 = 1;\nmodel { N = 3; }\n").unwrap();
        assert_eq!(values(&tokens), vec![("N".to_owned(), "3".to_owned()), ("K".to_owned(), "1".to_owned())]);
    }

    #[test]
    fn a_component_uses_no_other_component() {
        let d = dir("nest");
        let err = expand(&format!("{GATE}component other from \"gate.dg\";\n"), &d.join("x.dg")).unwrap_err();
        assert!(err.contains("uses no other component") || err.contains("itself"), "{err}");
    }

    /// What the larger model would say in place of the component, and the component did not prove.
    #[test]
    fn a_use_means_what_the_component_proved() {
        let d = dir("means");
        let system = |gate: &str, ours: &str| {
            std::fs::write(d.join("gate.dg"), gate).unwrap();
            expand(&format!("component gate from \"gate.dg\";\nshared epoch: u64 = 0;\n{ours}"), &d.join("system.dg"))
        };
        let by_const = format!("const LIMIT: u64 = 4;\n{}", GATE.replace("state <= 4", "state <= LIMIT"));
        assert!(system(&by_const, "const LIMIT: u64 = 4;").is_ok());
        let by_fn = format!("const LIMIT: u64 = 4;\nfn ok(x: u64) -> bool {{ x <= LIMIT }}\n{}", GATE.replace("state <= 4", "ok(state)"));
        assert!(system(&by_fn, "const LIMIT: u64 = 4; fn ok(x: u64) -> bool { x <= LIMIT }").is_ok());
        let by_param = format!("param EPOCHS: u64 = 3;\n{}", GATE.replace("0..3", "0..EPOCHS"));
        assert!(system(&by_param, "param EPOCHS: u64 = 5; variant v; invariant [!v] few: epoch < EPOCHS;").is_ok(), "a proof for every value covers each");
        for (gate, ours, name) in [
            (&by_const, "const LIMIT: u64 = 2;", "LIMIT"),
            (&by_const, "", "LIMIT"),
            (&by_fn, "const LIMIT: u64 = 4; fn ok(x: u64) -> bool { x <= 2 }", "ok"),
            (&by_fn, "const LIMIT: u64 = 2; fn ok(x: u64) -> bool { x <= LIMIT }", "LIMIT"),
            (&by_param, "const EPOCHS: u64 = 3;", "EPOCHS"),
            (&GATE.replace("state <= 4", "closer.done() || state <= 4"), "proc closer { }", "closer"),
        ] {
            let refused = system(gate, ours).unwrap_err();
            assert!(refused.contains(&format!("speaks of `{name}`")), "{refused}");
        }
        let by_bool = "component gate { owns open in 0..1; } shared open: bool = false; proc c { store open = true; }";
        assert!(expand(by_bool, Path::new("gate.dg")).unwrap_err().contains("takes no domain"));
        assert!(system(by_bool, "").unwrap_err().contains("takes no domain"));
        assert!(expand(&by_bool.replace(" in 0..1", ""), Path::new("gate.dg")).is_ok());
    }

    #[test]
    fn a_limit_of_the_component_s_proof_is_stated_where_it_is_used() {
        let limit = |rest: &str| Json::parse(&format!(r#"{{"limits":[{{"claim":"c","fixed":{{}},{rest},"given":[]}}]}}"#)).unwrap();
        let bounded = limit(r#""arithmetic":"wrapping","outlives_panics":true,"assumptions":[],"bounds":["N <= 3"]"#);
        let stated = |source: &str| constraints(&lex(source).unwrap());
        assert!(unstated(&bounded, &stated("param N: u64 = 2; model { N = 2; constraint N<=3; }")).is_empty());
        for other in ["param N: u64 = 9;", "model { constraint N <= 4; }", "model small { constraint N <= 3; }"] {
            assert_eq!(unstated(&bounded, &stated(other)).len(), 1, "{other}");
        }
        for short in [r#""arithmetic":"until_overflow","outlives_panics":true"#, r#""arithmetic":"wrapping","outlives_panics":false"#] {
            assert_eq!(unstated(&limit(&format!(r#"{short},"assumptions":[],"bounds":[]"#)), &[]).len(), 1, "{short}");
        }
    }
}
