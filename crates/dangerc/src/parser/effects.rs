//! `effect NAME(a: T, ..) [-> R] by SPEC.ACTION [returns VAR] [waits] [blocking];`: an effect that the host performs,
//! bound to an action of a spec that says what the host may do.
//!
//! The checker runs the action: a call is one step under the lock of the spec's state, the `shared`
//! item `SPEC` (level 0, so a call may stand under any leveled lock), and claims read its variables as
//! `SPEC.var`. The action's first parameters take the arguments. The others are choices: the checker
//! tries each tuple of values in their domains for which the guard holds, and fails the check when
//! there is none. The result is the choices (one, or a tuple), or with `returns VAR` the spec's
//! variable VAR after the action. A native build calls the C function `NAME`, which the host
//! defines, and records each call when `DANGER_EFFECT_TRACE` names a file; `danger replay` holds
//! such a trace against the action (src/trace_replay.rs).
//!
//! All of it is written here as items and statements of the language, before the rest of the
//! parser reads the file, so every explorer, the prover and the native build see the same program.

use std::collections::BTreeSet;
use std::fmt::Write;

use super::Parser;
use crate::ast::{Effect, Spec, Tokens};
use crate::diag::{Error, Result};
use crate::lexer::{render, Token};
use crate::sugar::{split_top, toks};

/// Where the bracket that `tokens[open]` opens closes.
fn close_of(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(open) {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => {
                depth -= 1;
                if depth == 0 {
                    return Some(k);
                }
            }
            _ => {}
        }
    }
    None
}

/// The depth of brackets at each token, before it.
fn depths(tokens: &[Token]) -> Vec<i32> {
    let mut depth = 0i32;
    tokens
        .iter()
        .map(|t| {
            let here = depth;
            depth += deeper(t);
            here
        })
        .collect()
}

/// `tokens` split at each `sep` outside brackets and, where a type is written (`NAME: TYPE`, up to an
/// `in` that starts a domain), outside its generics, which `split_top` reads as comparisons:
/// `name: String, out: Result<Part, Fault> in [..]` is two parameters.
pub(crate) fn split_typed(tokens: &[Token], sep: &str) -> Vec<Tokens> {
    let mut parts = vec![Vec::new()];
    let (mut depth, mut angle, mut typed) = (0i32, 0i32, true);
    for t in tokens {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            "<" if typed => angle += 1,
            ">" if typed => angle -= 1,
            ">>" if typed => angle -= 2,
            "in" if depth == 0 => typed = false,
            _ => {}
        }
        if depth == 0 && angle <= 0 && t.is(sep) {
            parts.push(Vec::new());
            (angle, typed) = (0, true);
        } else {
            parts.last_mut().unwrap().push(t.clone());
        }
    }
    parts
}

/// How much deeper what follows a token is.
fn deeper(token: &Token) -> i32 {
    match token.text.as_str() {
        "(" | "[" | "{" => 1,
        ")" | "]" | "}" => -1,
        _ => 0,
    }
}

/// How a value crosses to the host in C: a scalar by value, an array by a pointer to its items.
#[derive(Clone, Debug)]
pub enum Abi {
    Scalar(String),
    Array(String, Tokens),
}

/// A type the model's spec code binds by value: one word.
fn word(ty: &[Token]) -> bool {
    crate::gen::is_copy_prim(&render(ty))
}

fn scalar(name: &str) -> bool {
    matches!(name, "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize" | "bool")
}

pub fn abi(ty: &[Token]) -> Option<Abi> {
    match ty {
        [t] if scalar(&t.text) => Some(Abi::Scalar(t.text.clone())),
        [open, inner @ .., close] if open.is("[") && close.is("]") => {
            let parts = split_top(inner, ";");
            match parts.as_slice() {
                [item, len] if item.len() == 1 && scalar(&item[0].text) && !len.is_empty() => Some(Abi::Array(item[0].text.clone(), len.clone())),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The names of the standard library a value in the wire form may hold.
const WIRE_STD: &[&str] = &["String", "Vec", "Option", "Result", "Box", "char", "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize", "bool"];

/// Whether a value of the type crosses to the host in the wire form of `STEM_post`, as bytes: an
/// owned type made of the standard's `WIRE_STD`, tuples, arrays and the file's own structs and enums
/// (a capitalized name, which [`wire_items`] finds).
pub fn wire(ty: &[Token]) -> bool {
    !ty.is_empty()
        && ty.iter().all(|t| match t.text.as_str() {
            "(" | ")" | "[" | "]" | "<" | ">" | "," | ";" => true,
            text if t.is_ident() => WIRE_STD.contains(&text) || text.starts_with(|c: char| c.is_ascii_uppercase()),
            text => text.chars().all(|c| c.is_ascii_digit() || c == '_') || text.ends_with("usize") && text.trim_end_matches("usize").chars().all(|c| c.is_ascii_digit()),
        })
}

/// Whether the result of an effect passes as words (a scalar, or the parts of an array or a tuple
/// through pointers), not in the wire form.
pub fn words(ret: &[Token]) -> bool {
    abi(ret).is_some() || parts(ret).iter().all(|p| abi(p).is_some())
}

/// The parts of a result type: a tuple's, or the type itself.
pub fn parts(ty: &[Token]) -> Vec<Tokens> {
    match ty {
        [open, inner @ .., close] if open.is("(") && close.is(")") => split_typed(inner, ",").into_iter().filter(|p| !p.is_empty()).collect(),
        _ => vec![ty.to_vec()],
    }
}

/// A value of the type that nothing reads before it is set.
fn blank(ty: &[Token]) -> String {
    match ty {
        [t] if t.is("bool") => "false".into(),
        [t] if scalar(&t.text) => "0".into(),
        [open, close] if open.is("(") && close.is(")") => "()".into(),
        [open, inner @ .., close] if open.is("[") && close.is("]") => match split_top(inner, ";").as_slice() {
            [item, len] => format!("[{}; {}]", blank(item), render(len)),
            _ => "Default::default()".into(),
        },
        [open, inner @ .., close] if open.is("(") && close.is(")") => {
            let items: Vec<String> = split_top(inner, ",").iter().filter(|p| !p.is_empty()).map(|p| blank(p)).collect();
            format!("({},)", items.join(", "))
        }
        _ => "Default::default()".into(),
    }
}

/// `effect NAME(a: T, ..) [-> R] by SPEC.ACTION [returns VAR];` from `tokens[at]` (the word), with
/// where it ends (its `;`).
fn declaration(tokens: &[Token], at: usize) -> Result<(Effect, usize)> {
    let line = tokens[at].line;
    let bad = |why: &str| Error::at(line, format!("{why}: an effect is `effect NAME(a: T, ..) -> R by SPEC.ACTION;`, with `returns VAR` to give the spec's VAR after the action, `waits` before the `;` for a call that waits for an answer, and `blocking` for one that may take unbounded time"));
    let name = tokens.get(at + 1).filter(|t| t.is_ident()).ok_or_else(|| bad("a name after `effect`"))?.text.clone();
    let open = at + 2;
    let close = close_of(tokens, open).ok_or_else(|| bad("its parameters"))?;
    let mut params = Vec::new();
    for part in split_typed(&tokens[open + 1..close], ",") {
        if part.is_empty() {
            continue;
        }
        let [p, colon, ty @ ..] = part.as_slice() else { return Err(bad("each parameter is `NAME: TYPE`")) };
        if !p.is_ident() || !colon.is(":") || ty.is_empty() {
            return Err(bad("each parameter is `NAME: TYPE`"));
        }
        if abi(ty).is_none() && !wire(ty) {
            return Err(Error::at(line, format!("effect `{name}`: `{}: {}`: an effect's parameter is an integer, a bool or an array of them, which C passes by value or as a pointer, or an owned value of String, Vec, Option, Result, Box, char, tuples, arrays and this file's structs and enums, which crosses as bytes in the wire form", p.text, render(ty))));
        }
        params.push((p.text.clone(), ty.to_vec()));
    }
    let mut k = close + 1;
    let ret = if tokens.get(k).is_some_and(|t| t.is("->")) {
        k += 1;
        let start = k;
        // At depth 0 only: the `;` of `[u64; 4]` is inside the type.
        let mut depth = 0i32;
        while k < tokens.len() && !(depth == 0 && (tokens[k].is("by") || tokens[k].is(";"))) {
            depth += ["(", "["].iter().any(|o| tokens[k].is(o)) as i32 - [")", "]"].iter().any(|c| tokens[k].is(c)) as i32;
            k += 1;
        }
        let ret = tokens[start..k].to_vec();
        if ret.is_empty() || !words(&ret) && !wire(&ret) {
            return Err(Error::at(line, format!("effect `{name}`: its result `{}` is an integer, a bool, an array of them, or a tuple of those, or an owned value that crosses as bytes in the wire form (String, Vec, Option, Result, Box, char, tuples, arrays and this file's structs and enums)", render(&ret))));
        }
        Some(ret)
    } else {
        None
    };
    if !tokens.get(k).is_some_and(|t| t.is("by")) {
        return Err(bad("`by SPEC.ACTION` after the parameters and the result"));
    }
    let (Some(spec), Some(dot), Some(action)) = (tokens.get(k + 1), tokens.get(k + 2), tokens.get(k + 3)) else { return Err(bad("`by SPEC.ACTION`")) };
    if !spec.is_ident() || !dot.is(".") || !action.is_ident() {
        return Err(bad("`by SPEC.ACTION`"));
    }
    k += 4;
    let returns = if tokens.get(k).is_some_and(|t| t.is("returns")) {
        let var = tokens.get(k + 1).filter(|t| t.is_ident()).ok_or_else(|| bad("a spec variable after `returns`"))?;
        k += 2;
        Some(var.text.clone())
    } else {
        None
    };
    // `waits` and `blocking`, in either order.
    let (mut waits, mut blocking, mut ticks, mut exact_ticks) = (false, false, None, false);
    while let Some(word) = tokens.get(k).filter(|t| t.is("waits") || t.is("blocking")) {
        let seen = if word.is("waits") { &mut waits } else { &mut blocking };
        if std::mem::replace(seen, true) {
            return Err(bad(&format!("`{}` twice", word.text)));
        }
        k += 1;
        // `blocking for [exactly] D`: the call takes up to (or exactly) D ticks of the model clock.
        if word.is("blocking") && tokens.get(k).is_some_and(|t| t.is("for")) {
            let mut start = k + 1;
            if tokens.get(start).is_some_and(|t| t.is("exactly")) {
                exact_ticks = true;
                start += 1;
            }
            let mut end = start;
            while end < tokens.len() && !tokens[end].is(";") && !tokens[end].is("waits") && !tokens[end].is("faults") {
                end += 1;
            }
            if end == start {
                return Err(bad("`blocking for [exactly] D` gives the ticks a call takes"));
            }
            ticks = Some(tokens[start..end].to_vec());
            k = end;
        }
    }
    // `faults`, `faults(lost)`, `faults(unknown)`, `faults(lost, unknown)`: how a call may fail.
    let mut faults = crate::ast::Faults::default();
    if tokens.get(k).is_some_and(|t| t.is("faults")) {
        k += 1;
        if tokens.get(k).is_some_and(|t| t.is("(")) {
            let end = close_of(tokens, k).ok_or_else(|| bad("`faults(..)` without its `)`"))?;
            for part in split_top(&tokens[k + 1..end], ",") {
                match part.as_slice() {
                    [w] if w.is("lost") => faults.lost = true,
                    [w] if w.is("unknown") => faults.unknown = true,
                    _ => return Err(Error::at(line, format!("effect `{name}`: `faults(..)` names `lost` (the request never took effect) and `unknown` (it took effect, and its reply was lost)"))),
                }
            }
            k = end + 1;
        } else {
            faults = crate::ast::Faults { lost: true, unknown: true };
        }
        if ret.is_some() || returns.is_some() || waits {
            return Err(Error::at(line, format!("effect `{name}` has `faults`: its result is the `bool` that says whether the reply came, so it gives no `-> R` or `returns VAR` of its own, and does not `wait`")));
        }
    }
    if !tokens.get(k).is_some_and(|t| t.is(";")) {
        return Err(bad("`;` at the end (after `faults`, if the call may fail)"));
    }
    // A call that may fail gives whether its reply came: the host's function answers that `bool`.
    let ret = if faults.any() { Some(toks("bool", line)) } else { ret };
    let effect = Effect { name, params, ret, spec: spec.text.clone(), action: action.text.clone(), returns, action_params: Vec::new(), choices: Vec::new(), checked: Vec::new(), waits, blocking, ticks, exact_ticks, faults, line };
    Ok((effect, k))
}

/// The file's structs and enums, without generics, by name: what [`wire_items`] reads.
fn type_defs(tokens: &[Token]) -> Vec<crate::trace_replay::TypeDef> {
    let depth = depths(tokens);
    let mut out = Vec::new();
    for i in 0..tokens.len() {
        if depth[i] != 0 || !(tokens[i].is("struct") || tokens[i].is("enum")) || !tokens.get(i + 1).is_some_and(Token::is_ident) {
            continue;
        }
        let end = match tokens.get(i + 2).map(|t| t.text.as_str()) {
            Some("{") => close_of(tokens, i + 2),
            Some("(") => close_of(tokens, i + 2).map(|c| c + 1),
            Some(";") => Some(i + 2),
            _ => None,
        };
        if let Some(end) = end.filter(|&e| e < tokens.len()) {
            out.extend(crate::trace_replay::type_def(&tokens[i..=end]));
        }
    }
    out
}

/// Rust: `__DgPut`, `__DgGet` and `__DgJson` of each struct and enum of the file that an effect's
/// wire-form argument or result holds, in the wire form of `STEM_post` and the JSON of
/// `danger replay`.
fn wire_items(tokens: &[Token], effects: &[Effect]) -> Result<String> {
    use crate::trace_replay::{Fields, TypeDef};
    let defs = type_defs(tokens);
    let name_of = |d: &TypeDef| match d {
        TypeDef::Struct(n, _) | TypeDef::Enum(n, _) => n.clone(),
    };
    let mut wanted: Vec<(String, u32, String)> = Vec::new();
    for e in effects {
        let mut types: Vec<&Tokens> = e.params.iter().filter(|(_, t)| abi(t).is_none()).map(|(_, t)| t).collect();
        types.extend(e.ret.iter().filter(|r| !words(r)));
        for ty in types {
            for t in ty.iter().filter(|t| t.is_ident() && !WIRE_STD.contains(&t.text.as_str())) {
                wanted.push((t.text.clone(), e.line, e.name.clone()));
            }
        }
    }
    let mut done: Vec<String> = Vec::new();
    let mut out = String::new();
    while let Some((name, line, effect)) = wanted.pop() {
        if done.contains(&name) {
            continue;
        }
        let Some(def) = defs.iter().find(|d| name_of(d) == name) else {
            return Err(Error::at(line, format!("effect `{effect}`: `{name}` crosses to the host in the wire form, which this file's own structs and enums have (without generics), and String, Vec, Option, Result, Box, char, integers, bools, tuples and arrays")));
        };
        done.push(name.clone());
        let types: Vec<&[Token]> = match def {
            TypeDef::Struct(_, f) => f.types(),
            TypeDef::Enum(_, vs) => vs.iter().flat_map(|(_, f)| f.types()).collect(),
        };
        for ty in types {
            if !wire(ty) {
                return Err(Error::at(line, format!("effect `{effect}`: `{name}` holds a `{}`, which has no wire form", render(ty))));
            }
            for t in ty.iter().filter(|t| t.is_ident() && !WIRE_STD.contains(&t.text.as_str())) {
                wanted.push((t.text.clone(), line, effect.clone()));
            }
        }
        // The fields bound by a pattern, and how each is written, read and shown.
        let pattern = |path: &str, f: &Fields| -> (String, Vec<String>) {
            match f {
                Fields::Unit => (path.to_string(), Vec::new()),
                Fields::Named(fs) => {
                    let names: Vec<String> = fs.iter().map(|(n, _)| n.clone()).collect();
                    (format!("{path} {{ {} }}", names.join(", ")), names)
                }
                Fields::Tuple(ts) => {
                    let names: Vec<String> = (0..ts.len()).map(|k| format!("__dg_f{k}")).collect();
                    (format!("{path}({})", names.join(", ")), names)
                }
            }
        };
        let build = |path: &str, f: &Fields| -> String {
            match f {
                Fields::Unit => path.to_string(),
                Fields::Named(fs) => format!("{path} {{ {} }}", fs.iter().map(|(n, t)| format!("{n}: <{}>::get(__dg_b)?", render(t))).collect::<Vec<_>>().join(", ")),
                Fields::Tuple(ts) => format!("{path}({})", ts.iter().map(|t| format!("<{}>::get(__dg_b)?", render(t))).collect::<Vec<_>>().join(", ")),
            }
        };
        // As `danger replay` reads it: named fields an object, one field the field, several an array.
        let json = |f: &Fields, names: &[String]| -> String {
            match f {
                Fields::Unit => "\"null\".to_string()".into(),
                Fields::Named(_) => {
                    let parts: Vec<String> = names.iter().map(|n| format!("format!(\"\\\"{n}\\\":{{}}\", {n}.j())")).collect();
                    format!("format!(\"{{{{{{}}}}}}\", [{}].join(\",\"))", parts.join(", "))
                }
                Fields::Tuple(_) if names.len() == 1 => format!("{}.j()", names[0]),
                Fields::Tuple(_) => format!("format!(\"[{{}}]\", [{}].join(\",\"))", names.iter().map(|n| format!("{n}.j()")).collect::<Vec<_>>().join(", ")),
            }
        };
        let allow = "#[native]\n#[allow(unused_variables, non_snake_case, clippy::all)]\n";
        match def {
            TypeDef::Struct(n, f) => {
                let (pat, names) = pattern(n, f);
                let puts: String = names.iter().map(|x| format!("{x}.put(__dg_b); ")).collect();
                writeln!(out, "{allow}impl __DgPut for {n} {{ fn put(&self, __dg_b: &mut Vec<u8>) {{ let {pat} = self; {puts}}} }}").unwrap();
                writeln!(out, "{allow}impl __DgGet for {n} {{ fn get(__dg_b: &mut &[u8]) -> Option<Self> {{ Some({}) }} }}", build(n, f)).unwrap();
                writeln!(out, "{allow}impl __DgJson for {n} {{ fn j(&self) -> String {{ let {pat} = self; {} }} }}", json(f, &names)).unwrap();
            }
            TypeDef::Enum(n, vs) => {
                let (mut puts, mut gets, mut shows) = (String::new(), String::new(), String::new());
                for (k, (v, f)) in vs.iter().enumerate() {
                    let path = format!("{n}::{v}");
                    let (pat, names) = pattern(&path, f);
                    let each: String = names.iter().map(|x| format!("{x}.put(__dg_b); ")).collect();
                    write!(puts, "{pat} => {{ {k}u32.put(__dg_b); {each}}} ").unwrap();
                    write!(gets, "{k} => Some({}), ", build(&path, f)).unwrap();
                    if matches!(f, Fields::Unit) {
                        write!(shows, "{pat} => \"\\\"{v}\\\"\".to_string(), ").unwrap();
                    } else {
                        write!(shows, "{pat} => format!(\"{{{{\\\"{v}\\\":{{}}}}}}\", {}), ", json(f, &names)).unwrap();
                    }
                }
                writeln!(out, "{allow}impl __DgPut for {n} {{ fn put(&self, __dg_b: &mut Vec<u8>) {{ match self {{ {puts}}} }} }}").unwrap();
                writeln!(out, "{allow}impl __DgGet for {n} {{ fn get(__dg_b: &mut &[u8]) -> Option<Self> {{ match u32::get(__dg_b)? {{ {gets}_ => None }} }} }}").unwrap();
                writeln!(out, "{allow}impl __DgJson for {n} {{ fn j(&self) -> String {{ match self {{ {shows}}} }} }}").unwrap();
            }
        }
    }
    Ok(out)
}

/// Writes the effects of `tokens` as the language: the items each needs and each call as statements.
/// Returns the tokens unchanged when there is no effect.
pub fn expand(tokens: Vec<Token>) -> Result<(Vec<Token>, Vec<Effect>)> {
    let depth = depths(&tokens);
    let found: Vec<usize> = (0..tokens.len())
        .filter(|&i| depth[i] == 0 && tokens[i].is("effect") && tokens.get(i + 1).is_some_and(Token::is_ident) && tokens.get(i + 2).is_some_and(|t| t.is("(")))
        .collect();
    if found.is_empty() {
        // A spec's parameter without a domain is one that only a history gives (`danger replay --history`).
        let (tokens, _) = bind_actions(tokens)?;
        return Ok((tokens, Vec::new()));
    }
    let mut effects = Vec::new();
    let mut cut = Vec::new();
    for &at in &found {
        let (effect, end) = declaration(&tokens, at)?;
        if effects.iter().any(|e: &Effect| e.name == effect.name) {
            return Err(Error::at(effect.line, format!("effect `{}` is declared twice", effect.name)));
        }
        cut.push((at, end));
        effects.push(effect);
    }
    let first_line = tokens[found[0]].line;
    // The rest, without the declarations, and with each bound action's parameters that have no
    // domain given an empty one: such an action is taken only through its effects.
    let mut rest: Vec<Token> = Vec::new();
    let mut k = 0;
    for &(at, end) in &cut {
        rest.extend_from_slice(&tokens[k..at]);
        k = end + 1;
    }
    rest.extend_from_slice(&tokens[k..]);
    let bound: BTreeSet<(String, String)> = effects.iter().map(|e| (e.spec.clone(), e.action.clone())).collect();
    let (rest, specs) = bind_actions(rest)?;
    for effect in &mut effects {
        let spec = specs.iter().find(|s| s.name == effect.spec).ok_or_else(|| Error::at(effect.line, format!("effect `{}`: no `spec {}` in this file", effect.name, effect.spec)))?;
        settle(effect, spec)?;
    }
    let mut items = String::from("#[native] const __DG_HOSTED: bool = true;\n#[model] const __DG_HOSTED: bool = false;\n");
    items.push_str(RECORDER);
    items.push_str(&wire_items(&rest, &effects)?);
    let used: BTreeSet<&str> = effects.iter().map(|e| e.spec.as_str()).collect();
    for spec in specs.iter().filter(|s| used.contains(s.name.as_str())) {
        state(&mut items, spec);
    }
    for effect in &effects {
        let spec = specs.iter().find(|s| s.name == effect.spec).unwrap();
        helpers(&mut items, effect, spec);
        host(&mut items, effect);
    }
    for spec in specs.iter().filter(|s| used.contains(s.name.as_str())) {
        environment(&mut items, spec, &bound, &effects)?;
    }
    let (calls, waiting) = calls(&rest, &effects)?;
    let mut out = toks(&items, first_line);
    out.extend(calls);
    // A proc that waits in an effect's call is strongly fair, as a receive is: a call that an
    // answer enables again and again is taken. A proc that is `unfair` or says its fairness keeps it.
    let depth = depths(&out);
    let said = |name: &str| (0..out.len()).any(|i| depth[i] == 0 && out[i].is("fair") && out.get(i + 2).is_some_and(|t| t.is(name)));
    let strong: Vec<Token> = waiting.iter().filter(|n| !said(n)).flat_map(|name| toks(&format!("fair strong {name};"), first_line)).collect();
    out.extend(strong);
    Ok((out, effects))
}

/// The tokens with each domain-less parameter of an action given the empty domain of its type, and
/// the specs the tokens declare. Such an action is taken only through an effect bound to it, or from
/// a history that gives the parameter (`given_only`).
pub(crate) fn given_only(domain: &[Token]) -> bool {
    matches!(domain, [open, l, r, a, ..] if open.is("(") && l.is("[") && r.is("]") && a.is("as"))
}

/// The tokens with each domain-less parameter of an action given the empty domain of its type.
fn bind_actions(mut tokens: Vec<Token>) -> Result<(Vec<Token>, Vec<Spec>)> {
    let mut specs = Vec::new();
    let (mut at, mut depth) = (0, 0);
    while at < tokens.len() {
        let is_spec = depth == 0 && tokens[at].is("spec") && tokens.get(at + 1).is_some_and(Token::is_ident) && tokens.get(at + 2).is_some_and(|t| t.is("{"));
        if !is_spec {
            depth += deeper(&tokens[at]);
            at += 1;
            continue;
        }
        let name = tokens[at + 1].text.clone();
        let end = close_of(&tokens, at + 2).ok_or_else(|| Error::at(tokens[at].line, format!("spec `{name}` has no closing brace")))?;
        let mut item: Vec<Token> = tokens[at..=end].to_vec();
        let mut i = 0;
        while i < item.len() {
            let here = item.get(i + 1).map(|t| t.text.clone()).unwrap_or_default();
            if item[i].is("action") && item.get(i + 2).is_some_and(|t| t.is("(")) {
                let open = i + 2;
                let close = close_of(&item, open).unwrap_or(item.len() - 1);
                let mut params = Vec::new();
                for part in split_typed(&item[open + 1..close], ",") {
                    if part.is_empty() {
                        continue;
                    }
                    let has_domain = depths(&part).iter().zip(&part).any(|(d, t)| *d == 0 && t.is("in"));
                    if has_domain {
                        params.push(part);
                        continue;
                    }
                    let [p, colon, ty @ ..] = part.as_slice() else {
                        return Err(Error::at(item[i].line, format!("action `{here}` of spec `{name}`: a parameter without a domain gives its type, `NAME: TYPE`")));
                    };
                    if !colon.is(":") || ty.is_empty() {
                        return Err(Error::at(p.line, format!("action `{here}` of spec `{name}`: a parameter without a domain gives its type, `NAME: TYPE`")));
                    }
                    let mut written = part.clone();
                    written.extend(toks(&format!(" in ([] as [{}; 0])", render(ty)), p.line));
                    params.push(written);
                }
                let mut inside = Vec::new();
                for (k, p) in params.into_iter().enumerate() {
                    if k > 0 {
                        inside.extend(toks(",", item[open].line));
                    }
                    inside.extend(p);
                }
                item.splice(open + 1..close, inside);
            }
            i += 1;
        }
        let mut parser = Parser { tokens: item[1..].to_vec(), ..Parser::default() };
        specs.push(parser.spec(tokens[at].line)?);
        let len = item.len();
        depth += item.iter().map(deeper).sum::<i32>();
        tokens.splice(at..=end, item);
        at += len;
    }
    Ok((tokens, specs))
}

/// Matches an effect to its action: which parameters are the arguments, which the choices, and
/// what the result is.
fn settle(effect: &mut Effect, spec: &Spec) -> Result<()> {
    let line = effect.line;
    let name = effect.name.clone();
    let action = spec.actions.iter().find(|a| a.name == effect.action).ok_or_else(|| Error::at(line, format!("effect `{name}`: spec `{}` has no action `{}`", spec.name, effect.action)))?;
    let n = effect.params.len();
    if action.params.len() < n {
        return Err(Error::at(line, format!("effect `{name}` takes {n} arguments, and `{}.{}` only {} parameters", spec.name, action.name, action.params.len())));
    }
    for (k, ((p, ty), (ap, domain))) in effect.params.iter().zip(&action.params).enumerate() {
        if let Some(Some(aty)) = action.types.get(k) {
            if render(aty).replace(' ', "") != render(ty).replace(' ', "") {
                return Err(Error::at(line, format!("effect `{name}`: `{p}: {}` is `{ap}: {}` in `{}.{}`", render(ty), render(aty), spec.name, action.name)));
            }
        }
        let empty = render(domain).replace(' ', "").starts_with("([]as[");
        effect.checked.push(!empty);
    }
    effect.action_params = action.params[..n].to_vec();
    let mut choices = Vec::new();
    for (k, (p, domain)) in action.params.iter().enumerate().skip(n) {
        choices.push((p.clone(), domain.clone(), action.types.get(k).cloned().flatten()));
    }
    match (&effect.returns, &effect.ret) {
        // The `bool` of a call that may fail is whether the reply came, not the action's choices.
        _ if effect.faults.any() => {}
        (Some(var), ret) => {
            let Some(v) = spec.vars.iter().find(|v| &v.name == var) else {
                return Err(Error::at(line, format!("effect `{name}` returns `{var}`, which is no variable of spec `{}`", spec.name)));
            };
            match ret {
                Some(ret) if render(ret).replace(' ', "") != render(&v.ty).replace(' ', "") => {
                    return Err(Error::at(line, format!("effect `{name}`: its result `{}` is the type of `{}.{var}`, `{}`", render(ret), spec.name, render(&v.ty))))
                }
                Some(_) => {}
                None => return Err(Error::at(line, format!("effect `{name}` returns `{var}`: write its type, `-> {}`", render(&v.ty)))),
            }
        }
        (None, Some(ret)) => {
            let want = parts(ret);
            if want.len() != choices.len() {
                return Err(Error::at(line, format!(
                    "effect `{name}`: its result `{}` has {} parts, and `{}.{}` has {} parameters after the {n} arguments, which are the result (with `returns VAR` they only choose, and the result is VAR)",
                    render(ret), want.len(), spec.name, action.name, choices.len()
                )));
            }
            for (c, ty) in choices.iter_mut().zip(&want) {
                match &c.2 {
                    Some(t) if render(t).replace(' ', "") != render(ty).replace(' ', "") => {
                        return Err(Error::at(line, format!("effect `{name}`: the result's `{}` is `{}: {}` in the action", render(ty), c.0, render(t))))
                    }
                    _ => c.2 = Some(ty.clone()),
                }
            }
        }
        (None, None) => {}
    }
    effect.choices = choices;
    Ok(())
}

/// The spec's actions that no effect is bound to, which the environment takes: a model-only
/// `daemon unfair` proc, `SPEC_env`, that, whenever one of them is enabled, takes any of them with any of its
/// choices, under the lock of the spec's state. A bound action is taken only by its effect's calls.
fn environment(out: &mut String, spec: &Spec, bound: &BTreeSet<(String, String)>, effects: &[Effect]) -> Result<()> {
    let s = &spec.name;
    let mut free = Vec::new();
    for action in spec.actions.iter().filter(|a| !bound.contains(&(s.clone(), a.name.clone()))) {
        let mut effect = Effect {
            name: format!("env_{s}_{}", action.name),
            params: Vec::new(),
            ret: None,
            spec: s.clone(),
            action: action.name.clone(),
            returns: None,
            action_params: Vec::new(),
            choices: Vec::new(),
            checked: Vec::new(),
            waits: false,
            blocking: false,
            ticks: None,
            exact_ticks: false,
            faults: Default::default(),
            line: action.line,
        };
        if let Some(e) = effects.iter().find(|e| e.name == effect.name) {
            return Err(Error::at(e.line, format!("effect `{}` has the name of the environment's step `{s}.{}`: name it otherwise", e.name, action.name)));
        }
        settle(&mut effect, spec)?;
        helpers(out, &effect, spec);
        free.push(effect.name);
    }
    if free.is_empty() {
        return Ok(());
    }
    let count = |e: &str| format!("__dg_eff_{e}_count(&*__dg_g)");
    let enabled = free.iter().map(|e| count(e)).collect::<Vec<_>>().join(" + ");
    // Every count before the one take, which changes the state the counts read.
    let mut body = String::new();
    for (k, e) in free.iter().enumerate() {
        write!(body, "let __dg_c{k}: usize = {}; ", count(e)).unwrap();
    }
    let total = (0..free.len()).map(|k| format!("__dg_c{k}")).collect::<Vec<_>>().join(" + ");
    write!(body, "let mut __dg_k: usize = choose(0..{total}); ").unwrap();
    for (k, e) in free.iter().enumerate() {
        write!(body, "if __dg_k < __dg_c{k} {{ __dg_eff_{e}_take(&mut *__dg_g, __dg_k); __dg_k = usize::MAX; }} else {{ __dg_k -= __dg_c{k}; }} ").unwrap();
    }
    writeln!(out, "#[model] #[environment] proc {s}_env daemon unfair {{ loop {{ lock __dg_g = {s} until ({enabled}) > 0 {{ {body}}} }} }}").unwrap();
    Ok(())
}

/// The struct that holds a spec's variables, its first value and the `shared` item of it.
fn state(out: &mut String, spec: &Spec) {
    let n = &spec.name;
    writeln!(out, "#[derive(Clone, PartialEq, Eq, Hash, Debug)]\npub struct __dg_spec_{n} {{").unwrap();
    for v in &spec.vars {
        writeln!(out, "    pub {}: {},", v.name, render(&v.ty)).unwrap();
    }
    out.push_str("}\n");
    let lets: String = spec.vars.iter().map(|v| format!("let {}: {} = {}; ", v.name, render(&v.ty), render(&v.init))).collect();
    let fields: Vec<&str> = spec.vars.iter().map(|v| v.name.as_str()).collect();
    writeln!(out, "pub fn __dg_spec_{n}_init() -> __dg_spec_{n} {{ {lets}__dg_spec_{n} {{ {} }} }}", fields.join(", ")).unwrap();
    writeln!(out, "shared {n}: Mutex<__dg_spec_{n}> level 0 = __dg_spec_{n}_init();").unwrap();
}

/// One part of the values a guard leaves a choice: one value, an optional inverted value, a range
/// of the choice's domain cut by bounds and exclusions, or the domain minus excluded values.
#[derive(Clone)]
enum Piece {
    Value(Tokens),
    OptionValue(Tokens),
    Range { lower: Vec<(Tokens, bool)>, upper: Vec<(Tokens, bool)>, extras: Vec<RangeCut>, exclude: Vec<Tokens> },
    Exclude(Vec<Tokens>),
}

#[derive(Clone)]
enum RangeCut {
    ShiftCmp { k: Tokens, e: Tokens, add_to_rhs: bool, below: bool, strict: bool },
    SubFromCmp { k: Tokens, e: Tokens, below: bool, strict: bool },
    DivEq { d: Tokens, h: Tokens },
    DivCmp { d: Tokens, h: Tokens, below: bool, strict: bool },
    MulEq { d: Tokens, e: Tokens },
}

#[derive(Clone, Copy)]
struct ChoiceKind {
    is_int: bool,
    is_bool: bool,
    is_char: bool,
    has_range: bool,
}

impl ChoiceKind {
    fn bounded(self) -> bool {
        (self.is_int || self.is_char) && self.has_range
    }
}

enum Affine {
    Add(Tokens),
    Sub(Tokens),
    SubFrom(Tokens),
    Div(Tokens),
    Mul(Tokens),
}

fn match_affine(side: &[Token], c: &str, free: &dyn Fn(&[Token]) -> bool) -> Option<Affine> {
    let side = unwrapped(side);
    let one = |t: &[Token]| matches!(t, [x] if x.text == *c);
    let no_add = split_top(side, "+").len() == 1 && split_top(side, "-").len() == 1;
    let plus = split_top(side, "+");
    if plus.len() == 2 && split_top(side, "-").len() == 1 {
        if one(&plus[0]) && free(&plus[1]) {
            return Some(Affine::Add(plus[1].clone()));
        }
        if one(&plus[1]) && free(&plus[0]) {
            return Some(Affine::Add(plus[0].clone()));
        }
    }
    let minus = split_top(side, "-");
    if minus.len() == 2 && split_top(side, "+").len() == 1 {
        if one(&minus[0]) && free(&minus[1]) {
            return Some(Affine::Sub(minus[1].clone()));
        }
        if one(&minus[1]) && free(&minus[0]) {
            return Some(Affine::SubFrom(minus[0].clone()));
        }
    }
    if no_add {
        let div = split_top(side, "/");
        if div.len() == 2 && split_top(side, "*").len() == 1 && one(&div[0]) && free(&div[1]) {
            return Some(Affine::Div(div[1].clone()));
        }
        let mul = split_top(side, "*");
        if mul.len() == 2 && split_top(side, "/").len() == 1 {
            if one(&mul[0]) && free(&mul[1]) {
                return Some(Affine::Mul(mul[1].clone()));
            }
            if one(&mul[1]) && free(&mul[0]) {
                return Some(Affine::Mul(mul[0].clone()));
            }
        }
    }
    None
}

/// The integer types, whose bounds can be moved by one.
const INTEGERS: [&str; 12] = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];

/// `( E )` to `E`, where the parentheses hold the whole of it.
fn unwrapped(tokens: &[Token]) -> &[Token] {
    let mut t = tokens;
    while t.len() >= 2 && t[0].is("(") && t[t.len() - 1].is(")") {
        let inner = &t[1..t.len() - 1];
        // `(a) + (b)` is not one parenthesis: the inner part must be balanced on its own.
        let mut depth = 0i32;
        if inner.iter().any(|x| {
            depth += i32::from(x.is("(")) - i32::from(x.is(")"));
            depth < 0
        }) {
            break;
        }
        t = inner;
    }
    t
}

/// What a conjunction of the guard leaves choice `c`, as pieces.
fn narrowed(tokens: &[Token], c: &str, ty_name: &str, free: &dyn Fn(&[Token]) -> bool, kind: ChoiceKind) -> Option<Vec<Piece>> {
    let one = |side: &[Token]| matches!(unwrapped(side), [t] if t.text == *c);
    let bounded = kind.bounded();
    let (mut lower, mut upper, mut extras, mut exclude, mut union) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), None);
    for conjunct in split_top(unwrapped(tokens), "&&") {
        let conjunct = unwrapped(&conjunct).to_vec();
        let line = conjunct.first().map_or(0, |t| t.line);
        let parts = split_top(&conjunct, "||");
        if parts.len() > 1 {
            if union.is_none() {
                union = parts.iter().map(|part| narrowed(part, c, ty_name, free, kind)).collect::<Option<Vec<_>>>().map(|u| u.concat());
            }
            continue;
        }
        if let [left, right] = split_top(&conjunct, "!=").as_slice() {
            let other = if one(left) && free(right) {
                Some(right)
            } else if one(right) && free(left) {
                Some(left)
            } else {
                None
            };
            if let Some(other) = other {
                if kind.is_bool {
                    return Some(vec![Piece::Value(toks(&format!("!({})", render(other)), line))]);
                }
                exclude.push(other.clone());
            }
            continue;
        }
        if let [left, right] = split_top(&conjunct, "==").as_slice() {
            if one(left) && free(right) {
                return Some(vec![Piece::Value(right.clone())]);
            }
            if one(right) && free(left) {
                return Some(vec![Piece::Value(left.clone())]);
            }
            if kind.is_int {
                for (expr, rhs) in [(left, right), (right, left)] {
                    if !free(rhs) {
                        continue;
                    }
                    match match_affine(expr, c, free) {
                        Some(Affine::Add(k)) => {
                            let inv = format!("<{ty_name}>::checked_sub({}, {})", render(rhs), render(&k));
                            return Some(vec![Piece::OptionValue(toks(&inv, line))]);
                        }
                        Some(Affine::Sub(k)) => {
                            let inv = format!("<{ty_name}>::checked_add({}, {})", render(rhs), render(&k));
                            return Some(vec![Piece::OptionValue(toks(&inv, line))]);
                        }
                        Some(Affine::SubFrom(k)) => {
                            let inv = format!("<{ty_name}>::checked_sub({}, {})", render(&k), render(rhs));
                            return Some(vec![Piece::OptionValue(toks(&inv, line))]);
                        }
                        Some(Affine::Div(d)) if bounded => extras.push(RangeCut::DivEq { d, h: rhs.clone() }),
                        Some(Affine::Mul(d)) if bounded => extras.push(RangeCut::MulEq { d, e: rhs.clone() }),
                        _ => {}
                    }
                }
            }
            continue;
        }
        if !bounded {
            continue;
        }
        // `c >= E` and `E <= c` bound it below; `c <= E` and `E >= c` above.
        for (op, below, strict) in [(">=", true, false), (">", true, true), ("<=", false, false), ("<", false, true)] {
            if let [left, right] = split_top(&conjunct, op).as_slice() {
                if one(left) && free(right) {
                    if below { lower.push((right.clone(), strict)) } else { upper.push((right.clone(), strict)) }
                    break;
                } else if one(right) && free(left) {
                    if below { upper.push((left.clone(), strict)) } else { lower.push((left.clone(), strict)) }
                    break;
                }
                if kind.is_int {
                    for (expr, rhs, eff_below) in [(left, right, below), (right, left, !below)] {
                        if !free(rhs) {
                            continue;
                        }
                        match match_affine(expr, c, free) {
                            Some(Affine::Add(k)) => extras.push(RangeCut::ShiftCmp { k, e: rhs.clone(), add_to_rhs: false, below: eff_below, strict }),
                            Some(Affine::Sub(k)) => extras.push(RangeCut::ShiftCmp { k, e: rhs.clone(), add_to_rhs: true, below: eff_below, strict }),
                            Some(Affine::SubFrom(k)) => extras.push(RangeCut::SubFromCmp { k, e: rhs.clone(), below: !eff_below, strict }),
                            Some(Affine::Div(d)) => extras.push(RangeCut::DivCmp { d, h: rhs.clone(), below: eff_below, strict }),
                            _ => {}
                        }
                    }
                    break;
                }
            }
        }
    }
    if let Some(mut pieces) = union {
        for piece in &mut pieces {
            if let Piece::Range { lower: l, upper: u, extras: ex, exclude: ne } = piece {
                l.extend(lower.iter().cloned());
                u.extend(upper.iter().cloned());
                ex.extend(extras.iter().cloned());
                ne.extend(exclude.iter().cloned());
            }
        }
        return Some(pieces);
    }
    if !lower.is_empty() || !upper.is_empty() || !extras.is_empty() {
        return Some(vec![Piece::Range { lower, upper, extras, exclude }]);
    }
    (!exclude.is_empty()).then(|| vec![Piece::Exclude(exclude)])
}

/// What the guard leaves each choice, where it leaves less than the domain.
fn pinned(effect: &Effect, guard: Option<&Tokens>) -> Vec<Option<Vec<Piece>>> {
    let mut out = vec![None; effect.choices.len()];
    let Some(guard) = guard else { return out };
    for (k, (c, domain, ty)) in effect.choices.iter().enumerate() {
        let Some(ty) = ty else { continue };
        let later: Vec<&str> = effect.choices[k..].iter().map(|x| x.0.as_str()).collect();
        let free = |e: &[Token]| !e.is_empty() && !e.iter().any(|t| later.contains(&t.text.as_str()));
        let ty_name = match ty.as_slice() {
            [t] => t.text.as_str(),
            _ => continue,
        };
        let kind = ChoiceKind {
            is_int: INTEGERS.contains(&ty_name),
            is_bool: ty_name == "bool",
            is_char: ty_name == "char",
            has_range: range_of(domain).is_some(),
        };
        out[k] = narrowed(guard, c, ty_name, &free, kind);
    }
    out
}

/// A domain `A..B` or `A..=B`, as `(A, B, inclusive)`.
fn range_of(domain: &[Token]) -> Option<(Tokens, Tokens, bool)> {
    for (op, inclusive) in [("..=", true), ("..", false)] {
        if let [a, b] = split_top(unwrapped(domain), op).as_slice() {
            if !a.is_empty() && !b.is_empty() {
                return Some((a.clone(), b.clone(), inclusive));
            }
        }
    }
    None
}

/// Whether `value` is in `domain`: a range by its bounds, anything else by its items.
fn within(domain: &[Token], value: &str) -> String {
    if split_top(domain, "..").len() == 2 || split_top(domain, "..=").len() == 2 {
        format!("({}).contains(&{value})", render(domain))
    } else {
        format!("({}).into_iter().any(|__x| __x == {value})", render(domain))
    }
}

fn step_up_expr(t: &str, expr: &str) -> String {
    if t == "char" {
        format!("{{ let __u = ({expr} as u32).saturating_add(1); let __u = if (0xD800..=0xDFFF).contains(&__u) {{ 0xE000 }} else {{ __u }}; char::from_u32(__u).unwrap_or(char::MAX) }}")
    } else {
        format!("<{t}>::saturating_add({expr}, 1)")
    }
}

fn step_down_expr(t: &str, expr: &str) -> String {
    if t == "char" {
        format!("{{ let __u = ({expr} as u32).saturating_sub(1); let __u = if (0xD800..=0xDFFF).contains(&__u) {{ 0xD7FF }} else {{ __u }}; char::from_u32(__u).unwrap_or('\\0') }}")
    } else {
        format!("<{t}>::saturating_sub({expr}, 1)")
    }
}

struct RangeVars<'a> {
    ty: &'a str,
    lo: &'a str,
    hi: &'a str,
    empty: &'a str,
    inclusive: bool,
}

fn tighten_code(bind: &mut String, rv: &RangeVars<'_>, below: bool, strict: bool, bound_expr: &str) {
    let (t, lo, hi, empty, inclusive) = (rv.ty, rv.lo, rv.hi, rv.empty, rv.inclusive);
    let max_val = if t == "char" { "char::MAX".to_owned() } else { format!("<{t}>::MAX") };
    let min_val = if t == "char" { "'\\0'".to_owned() } else { format!("<{t}>::MIN") };
    if below {
        if strict {
            writeln!(bind, "{{ let __b: {t} = {bound_expr}; if __b == {max_val} {{ {empty} = true; }} else {{ let __e: {t} = {}; if __e > {lo} {{ {lo} = __e; }} }} }} ", step_up_expr(t, "__b")).unwrap();
        } else {
            writeln!(bind, "{{ let __e: {t} = {bound_expr}; if __e > {lo} {{ {lo} = __e; }} }} ").unwrap();
        }
    } else if !inclusive && !strict {
        writeln!(bind, "{{ let __b: {t} = {bound_expr}; if __b == {max_val} {{ }} else {{ let __e: {t} = {}; if __e < {hi} {{ {hi} = __e; }} }} }} ", step_up_expr(t, "__b")).unwrap();
    } else if inclusive && strict {
        writeln!(bind, "{{ let __b: {t} = {bound_expr}; if __b == {min_val} {{ {empty} = true; }} else {{ let __e: {t} = {}; if __e < {hi} {{ {hi} = __e; }} }} }} ", step_down_expr(t, "__b")).unwrap();
    } else {
        writeln!(bind, "{{ let __e: {t} = {bound_expr}; if __e < {hi} {{ {hi} = __e; }} }} ").unwrap();
    }
}

/// The values of choice `p`, of type `t`, that `pieces` leave.
fn piece_values(p: &str, t: &str, domain: &[Token], pieces: &[Piece]) -> (String, String) {
    let signed = INTEGERS.contains(&t) && t.starts_with('i');
    let mut bind = String::new();
    let mut walks = Vec::new();
    let mut seen: Vec<String> = Vec::new();
    for (i, piece) in pieces.iter().enumerate() {
        let (walk, has) = match piece {
            Piece::Value(v) => {
                let name = format!("__dg_{p}_v{i}");
                write!(bind, "let {name}: {t} = {}; ", render(v)).unwrap();
                (format!("std::iter::once({name}.clone())"), format!("*__x == {name}"))
            }
            Piece::OptionValue(v) => {
                let name = format!("__dg_{p}_o{i}");
                write!(bind, "let {name}: Option<{t}> = {}; ", render(v)).unwrap();
                (format!("{name}.clone().into_iter()"), format!("match &{name} {{ Some(__v) => *__x == *__v, None => false }}"))
            }
            Piece::Exclude(exclude) => {
                let mut checks = Vec::new();
                for (j, ex) in exclude.iter().enumerate() {
                    let ename = format!("__dg_{p}_ex{i}_{j}");
                    write!(bind, "let {ename}: {t} = ({}); ", render(ex)).unwrap();
                    checks.push(format!("*__x != {ename}"));
                }
                (format!("({}).into_iter().filter(|__x: &{t}| {})", render(domain), checks.join(" && ")), "true".to_owned())
            }
            Piece::Range { lower, upper, extras, exclude } => {
                let (a, b, inclusive) = range_of(domain).expect("a bounded choice has a range domain");
                let (lo, hi, empty) = (format!("__dg_{p}_lo{i}"), format!("__dg_{p}_hi{i}"), format!("__dg_{p}_empty{i}"));
                let rv = RangeVars { ty: t, lo: &lo, hi: &hi, empty: &empty, inclusive };
                write!(bind, "let mut {lo}: {t} = {}; let mut {hi}: {t} = {}; let mut {empty}: bool = false; ", render(&a), render(&b)).unwrap();
                for (e, strict) in lower {
                    tighten_code(&mut bind, &rv, true, *strict, &format!("({})", render(e)));
                }
                for (e, strict) in upper {
                    tighten_code(&mut bind, &rv, false, *strict, &format!("({})", render(e)));
                }
                for cut in extras {
                    match cut {
                        RangeCut::ShiftCmp { k, e, add_to_rhs, below, strict } => {
                            let op = if *add_to_rhs { "checked_add" } else { "checked_sub" };
                            let none_empty = !signed && ((*add_to_rhs && *below) || (!*add_to_rhs && !*below));
                            write!(bind, "{{ let __e: {t} = ({}); let __k: {t} = ({}); match <{t}>::{op}(__e, __k) {{ Some(__v) => {{ ", render(e), render(k)).unwrap();
                            tighten_code(&mut bind, &rv, *below, *strict, "__v");
                            if none_empty {
                                write!(bind, "}} None => {{ {empty} = true; }} }} }} ").unwrap();
                            } else {
                                write!(bind, "}} None => {{}} }} }} ").unwrap();
                            }
                        }
                        RangeCut::SubFromCmp { k, e, below, strict } => {
                            let none_empty = !signed && !*below;
                            write!(bind, "{{ let __k: {t} = ({}); let __e: {t} = ({}); match <{t}>::checked_sub(__k, __e) {{ Some(__v) => {{ ", render(k), render(e)).unwrap();
                            tighten_code(&mut bind, &rv, *below, *strict, "__v");
                            if none_empty {
                                write!(bind, "}} None => {{ {empty} = true; }} }} }} ").unwrap();
                            } else {
                                write!(bind, "}} None => {{}} }} }} ").unwrap();
                            }
                        }
                        RangeCut::DivEq { d, h } => {
                            write!(bind, "{{ let __d: {t} = ({}); let __h: {t} = ({}); if __d > 0 {{ ", render(d), render(h)).unwrap();
                            if signed {
                                write!(bind, "if __h == 0 {{ let __dm1 = __d - 1; ").unwrap();
                                tighten_code(&mut bind, &rv, true, false, "-__dm1");
                                tighten_code(&mut bind, &rv, false, false, "__dm1");
                                write!(bind, "}} else if __h > 0 {{ if let Some(__base) = <{t}>::checked_mul(__h, __d) {{ ").unwrap();
                                tighten_code(&mut bind, &rv, true, false, "__base");
                                tighten_code(&mut bind, &rv, false, false, &format!("<{t}>::saturating_add(__base, __d - 1)"));
                                write!(bind, "}} }} else {{ if let Some(__base) = <{t}>::checked_mul(__h, __d) {{ ").unwrap();
                                tighten_code(&mut bind, &rv, true, false, &format!("<{t}>::saturating_sub(__base, __d - 1)"));
                                tighten_code(&mut bind, &rv, false, false, "__base");
                                write!(bind, "}} }} ").unwrap();
                            } else {
                                write!(bind, "match <{t}>::checked_mul(__h, __d) {{ Some(__base) => {{ ").unwrap();
                                tighten_code(&mut bind, &rv, true, false, "__base");
                                tighten_code(&mut bind, &rv, false, false, &format!("<{t}>::saturating_add(__base, __d - 1)"));
                                write!(bind, "}} None => {{ {empty} = true; }} }} ").unwrap();
                            }
                            write!(bind, "}} }} ").unwrap();
                        }
                        RangeCut::DivCmp { d, h, below, strict } => {
                            write!(bind, "{{ let __d: {t} = ({}); let __h: {t} = ({}); if __d > 0 {{ ", render(d), render(h)).unwrap();
                            let eff_h = match (*below, *strict) {
                                (true, true) => format!("<{t}>::checked_add(__h, 1)"),
                                (false, true) => format!("<{t}>::checked_sub(__h, 1)"),
                                _ => "Some(__h)".to_owned(),
                            };
                            write!(bind, "match {eff_h} {{ Some(__t) => {{ ").unwrap();
                            if signed {
                                if *below {
                                    write!(bind, "if __t > 0 {{ if let Some(__b) = <{t}>::checked_mul(__t, __d) {{ ").unwrap();
                                    tighten_code(&mut bind, &rv, true, false, "__b");
                                    write!(bind, "}} }} else if __t == 0 {{ ").unwrap();
                                    tighten_code(&mut bind, &rv, true, false, "-(__d - 1)");
                                    write!(bind, "}} else if let Some(__b) = <{t}>::checked_mul(__t, __d) {{ ").unwrap();
                                    tighten_code(&mut bind, &rv, true, false, &format!("<{t}>::saturating_sub(__b, __d - 1)"));
                                    write!(bind, "}} ").unwrap();
                                } else {
                                    write!(bind, "if __t > 0 {{ if let Some(__b) = <{t}>::checked_mul(__t, __d) {{ ").unwrap();
                                    tighten_code(&mut bind, &rv, false, false, &format!("<{t}>::saturating_add(__b, __d - 1)"));
                                    write!(bind, "}} }} else if __t == 0 {{ ").unwrap();
                                    tighten_code(&mut bind, &rv, false, false, "__d - 1");
                                    write!(bind, "}} else if let Some(__b) = <{t}>::checked_mul(__t, __d) {{ ").unwrap();
                                    tighten_code(&mut bind, &rv, false, false, "__b");
                                    write!(bind, "}} ").unwrap();
                                }
                            } else if *below {
                                write!(bind, "match <{t}>::checked_mul(__t, __d) {{ Some(__b) => {{ ").unwrap();
                                tighten_code(&mut bind, &rv, true, false, "__b");
                                write!(bind, "}} None => {{ {empty} = true; }} }} ").unwrap();
                            } else {
                                write!(bind, "if let Some(__b) = <{t}>::checked_mul(__t, __d) {{ ").unwrap();
                                tighten_code(&mut bind, &rv, false, false, &format!("<{t}>::saturating_add(__b, __d - 1)"));
                                write!(bind, "}} ").unwrap();
                            }
                            if !signed && (*below || *strict) {
                                write!(bind, "}} None => {{ {empty} = true; }} }} }} }} ").unwrap();
                            } else {
                                write!(bind, "}} None => {{}} }} }} }} ").unwrap();
                            }
                        }
                        RangeCut::MulEq { d, e } => {
                            write!(bind, "{{ let __d: {t} = ({}); let __e: {t} = ({}); if __d != 0 {{ if __e % __d == 0 {{ let __q = __e / __d; ", render(d), render(e)).unwrap();
                            tighten_code(&mut bind, &rv, true, false, "__q");
                            tighten_code(&mut bind, &rv, false, false, "__q");
                            write!(bind, "}} else {{ {empty} = true; }} }} }} ").unwrap();
                        }
                    }
                }
                let dots = if inclusive { "..=" } else { ".." };
                let raw_range = format!("({lo}{dots}{hi})");
                let iter_expr = format!("(if {empty} {{ None }} else {{ Some({raw_range}) }}).into_iter().flatten()");
                let (iter_expr, has_extra) = if exclude.is_empty() {
                    (iter_expr, format!("{raw_range}.contains(__x) && !{empty}"))
                } else {
                    let mut checks = Vec::new();
                    for (j, ex) in exclude.iter().enumerate() {
                        let ename = format!("__dg_{p}_ex{i}_{j}");
                        write!(bind, "let {ename}: {t} = ({}); ", render(ex)).unwrap();
                        checks.push(format!("*__x != {ename}"));
                    }
                    let cond = checks.join(" && ");
                    (format!("{iter_expr}.filter(|__x: &{t}| {cond})"), format!("{raw_range}.contains(__x) && !{empty}"))
                };
                (iter_expr, has_extra)
            }
        };
        let walk = if seen.is_empty() { walk } else { format!("{walk}.filter(|__x: &{t}| !({}))", seen.join(" || ")) };
        walks.push(walk);
        seen.push(has);
    }
    let first = walks.remove(0);
    let chain = walks.into_iter().fold(first, |all, w| format!("{all}.chain({w})"));
    (bind, chain)
}

/// The loops over the choices, with `inner` innermost: over the domain for a free choice, over
/// what the guard leaves for a narrowed one.
fn choice_loops(effect: &Effect, pins: &[Option<Vec<Piece>>], inner: &str) -> String {
    let mut code = String::new();
    for ((p, domain, ty), pin) in effect.choices.iter().zip(pins) {
        match (pin, ty) {
            (Some(pieces), Some(t)) => {
                let t = render(t);
                let (bind, values) = piece_values(p, &t, domain, pieces);
                write!(code, "{{ {bind}for {p} in {values} {{ let {p}: {t} = {p}; if {} {{ ", within(domain, p)).unwrap()
            }
            _ => {
                let typed = ty.as_ref().map(|t| format!("let {p}: {} = {p}; ", render(t))).unwrap_or_default();
                write!(code, "for {p} in ({}).into_iter() {{ {typed}", render(domain)).unwrap();
            }
        }
    }
    code.push_str(inner);
    for pin in pins {
        code.push_str(if pin.is_some() { " } } }" } else { " }" });
    }
    code
}

/// `__dg_eff_NAME_count`, how many answers the action allows, and `__dg_eff_NAME_take`, which takes
/// the k-th of them and gives the effect's result.
fn helpers(out: &mut String, effect: &Effect, spec: &Spec) {
    let (name, s) = (&effect.name, &spec.name);
    let action = spec.actions.iter().find(|a| a.name == effect.action).unwrap();
    let params: String = effect.action_params.iter().zip(&effect.params).map(|((p, _), (_, ty))| format!(", {p}: {}", render(ty))).collect();
    // As the model's spec reads them: a word by value; anything else by reference where the guard
    // and the domains only read it (`v[i]`, `f(v)`), and as a copy where they borrow it (`&v`).
    let read_by: Vec<Token> = action.guard.iter().flatten().chain(effect.action_params.iter().flat_map(|(_, d)| d.iter())).cloned().collect();
    let reads: String = spec
        .vars
        .iter()
        .map(|v| {
            if word(&v.ty) {
                format!("let {0}: {1} = __dg_s.{0}; ", v.name, render(&v.ty))
            } else if crate::array_ref::guard_can_borrow_var(&read_by, &v.name) {
                format!("let {0}: &{1} = &__dg_s.{0}; ", v.name, render(&v.ty))
            } else {
                format!("let {0}: {1} = __dg_s.{0}.clone(); ", v.name, render(&v.ty))
            }
        })
        .collect();
    let writes: String = spec.vars.iter().map(|v| format!("let mut {0}: {1} = __dg_s.{0}.clone(); ", v.name, render(&v.ty))).collect();
    let back: String = spec.vars.iter().map(|v| format!("__dg_s.{0} = {0}; ", v.name)).collect();
    let guard = action.guard.as_ref().map_or("true".to_string(), |g| render(g));
    let pins = pinned(effect, action.guard.as_ref());
    let mut within = String::new();
    for ((p, domain), checked) in effect.action_params.iter().zip(&effect.checked) {
        if *checked {
            write!(
                within,
                "assert!(({}).into_iter().any(|__x| __x == {p}), \"effect {name}: its argument `{p}` = {{:?}} is outside the domain of `{s}.{}`\", {p}); ",
                render(domain),
                action.name
            )
            .unwrap();
        }
    }
    let ret = effect.ret.as_ref().map_or("()".to_string(), |r| render(r));
    let picked: Vec<&str> = effect.choices.iter().map(|c| c.0.as_str()).collect();
    let tuple = format!("({})", picked.iter().map(|p| format!("{p},")).collect::<String>());
    let result = match (&effect.returns, picked.as_slice()) {
        // The reply came: a call that fails does not take the answer (see `calls`).
        _ if effect.faults.any() => "true".to_string(),
        (Some(var), _) => format!("__dg_s.{var}.clone()"),
        (None, _) if effect.ret.is_none() => "()".to_string(),
        (None, [one]) => one.to_string(),
        (None, _) => format!("({})", picked.join(", ")),
    };
    writeln!(
        out,
        "#[allow(unused_variables, unused_mut, unused_parens, non_snake_case)]\npub fn __dg_eff_{name}_count(__dg_s: &__dg_spec_{s}{params}) -> usize {{ {reads}{within}let mut __dg_n: usize = 0; {} __dg_n }}",
        choice_loops(effect, &pins, &format!("if {guard} {{ __dg_n += 1; }}"))
    )
    .unwrap();
    // With no choices there is one answer, which the caller has counted: the action's body as it is, in a
    // form the prover reads (src/formal/control), with no search for the k-th answer.
    if effect.choices.is_empty() {
        writeln!(
            out,
            "#[allow(unused_variables, unused_mut, unused_parens, non_snake_case, clippy::all)]\npub fn __dg_eff_{name}_take(__dg_s: &mut __dg_spec_{s}{params}, __dg_k: usize) -> {ret} {{ {writes}{{ {} }} {back}{result} }}",
            render(&action.body)
        )
        .unwrap();
        return;
    }
    let search = choice_loops(effect, &pins, &format!("if {guard} {{ if __dg_n == __dg_k {{ __dg_found = Some({tuple}); break 'dg_search; }} __dg_n += 1; }}"));
    // A labelled block, so that a `break` finds its label whichever choices are looped over.
    let search = format!("'dg_search: {{ {search} }}");
    writeln!(
        out,
        // The caller takes only a k it counted (below), so this arm fires only where the count
        // and the take disagree, which no model can write: it panics as it always did, in the
        // checker as in the host's library, and the interpreter lowers the panic to the fault.
        "#[allow(unused_variables, unused_mut, unused_parens, unused_labels, non_snake_case, clippy::all)]\npub fn __dg_eff_{name}_take(__dg_s: &mut __dg_spec_{s}{params}, __dg_k: usize) -> {ret} {{ let {tuple} = {{ {reads}let mut __dg_n: usize = 0; let mut __dg_found = None; {search} match __dg_found {{ Some(__dg_f) => __dg_f, None => panic!(\"effect {name}: its answer is gone\") }} }}; {writes}{{ {} }} {back}{result} }}",
        render(&action.body)
    )
    .unwrap();
}

/// What the native build calls: the host's C function, its trace, and a model twin that is never
/// run (the model takes the action instead).
fn host(out: &mut String, effect: &Effect) {
    let name = &effect.name;
    let mut c_params = Vec::new();
    let mut passed = Vec::new();
    let mut prepare = String::new();
    for (p, ty) in &effect.params {
        match abi(ty) {
            Some(Abi::Scalar(t)) => {
                c_params.push(format!("{p}: {t}"));
                passed.push(p.clone());
            }
            Some(Abi::Array(t, _)) => {
                c_params.push(format!("{p}: *const {t}"));
                passed.push(format!("{p}.as_ptr()"));
            }
            // In the wire form: a pointer to the bytes and their length.
            None => {
                write!(prepare, "let __dg_w_{p}: Vec<u8> = __dg_wire(&{p}); ").unwrap();
                c_params.push(format!("{p}: *const u8, {p}_len: usize"));
                passed.push(format!("__dg_w_{p}.as_ptr(), __dg_w_{p}.len()"));
            }
        }
    }
    let ret = effect.ret.clone();
    let (c_ret, finish) = match ret.as_deref() {
        None => (String::new(), String::new()),
        Some(ret) if !words(ret) => {
            // The host answers in the wire form, through `put(slot, bytes, len)`, which copies them.
            prepare.push_str("let mut __dg_got: Option<Vec<u8>> = None; ");
            c_params.push("__dg_put: extern \"C\" fn(*mut std::ffi::c_void, *const u8, usize), __dg_slot: *mut std::ffi::c_void".into());
            passed.push("__dg_put_bytes, &mut __dg_got as *mut Option<Vec<u8>> as *mut std::ffi::c_void".into());
            (String::new(), format!("__dg_unwire::<{}>(__dg_got, \"{name}\")", render(ret)))
        }
        Some(ret) => match abi(ret) {
            Some(Abi::Scalar(t)) => (format!(" -> {t}"), String::new()),
            whole => {
                let mut outs = Vec::new();
                for (k, part) in parts(ret).iter().enumerate() {
                    write!(prepare, "let mut __dg_o{k}: {} = {}; ", render(part), blank(part)).unwrap();
                    match abi(part).unwrap() {
                        Abi::Scalar(t) => {
                            c_params.push(format!("__dg_out{k}: *mut {t}"));
                            passed.push(format!("&mut __dg_o{k}"));
                        }
                        Abi::Array(t, _) => {
                            c_params.push(format!("__dg_out{k}: *mut {t}"));
                            passed.push(format!("__dg_o{k}.as_mut_ptr()"));
                        }
                    }
                    outs.push(format!("__dg_o{k}"));
                }
                let finish = if outs.len() == 1 && whole.is_some() { outs[0].clone() } else { format!("({})", outs.join(", ")) };
                (String::new(), finish)
            }
        },
    };
    let rust_ret = ret.as_ref().map_or("()".to_string(), |r| render(r));
    let params: String = effect.params.iter().map(|(p, ty)| format!("{p}: {}", render(ty))).collect::<Vec<_>>().join(", ");
    writeln!(out, "#[native]\nextern \"C\" {{\n    #[link_name = \"{name}\"]\n    fn __dg_host_{name}({}){c_ret};\n}}", c_params.join(", ")).unwrap();
    let call = format!("unsafe {{ __dg_host_{name}({}) }}", passed.join(", "));
    let value = if finish.is_empty() && prepare.is_empty() { call } else if finish.is_empty() { format!("{{ {prepare}{call} }}") } else { format!("{{ {prepare}{call}; {finish} }}") };
    let args: Vec<String> = effect.params.iter().map(|(p, _)| format!("__DgJson::j(&{p})")).collect();
    writeln!(
        out,
        "#[native]\n#[allow(unused_mut, clippy::all)]\nfn __dg_eff_{name}({params}) -> {rust_ret} {{ danger_rt::native::life::point(); if !__dg_tracing() {{ return {value}; }} let __dg_args = [{}]; __dg_traced(\"{name}\", &__dg_args, || {value}) }}",
        args.join(", ")
    )
    .unwrap();
    writeln!(out, "#[model]\n#[allow(unused_variables)]\nfn __dg_eff_{name}({params}) -> {rust_ret} {{ unreachable!(\"effect {name} is the host's\") }}").unwrap();
}

/// The native build's trace of effects: one JSON line a call, in `danger replay`'s words.
const RECORDER: &str = r#"pub trait __DgJson { fn j(&self) -> String; }
impl __DgJson for u8 { fn j(&self) -> String { self.to_string() } }
impl __DgJson for u16 { fn j(&self) -> String { self.to_string() } }
impl __DgJson for u32 { fn j(&self) -> String { self.to_string() } }
impl __DgJson for u64 { fn j(&self) -> String { self.to_string() } }
impl __DgJson for usize { fn j(&self) -> String { self.to_string() } }
impl __DgJson for i8 { fn j(&self) -> String { self.to_string() } }
impl __DgJson for i16 { fn j(&self) -> String { self.to_string() } }
impl __DgJson for i32 { fn j(&self) -> String { self.to_string() } }
impl __DgJson for i64 { fn j(&self) -> String { self.to_string() } }
impl __DgJson for isize { fn j(&self) -> String { self.to_string() } }
impl __DgJson for bool { fn j(&self) -> String { self.to_string() } }
impl __DgJson for () { fn j(&self) -> String { "null".to_string() } }
impl<T: __DgJson, const N: usize> __DgJson for [T; N] { fn j(&self) -> String { format!("[{}]", self.iter().map(__DgJson::j).collect::<Vec<_>>().join(",")) } }
impl<A: __DgJson, B: __DgJson> __DgJson for (A, B) { fn j(&self) -> String { format!("[{},{}]", self.0.j(), self.1.j()) } }
impl<A: __DgJson, B: __DgJson, C: __DgJson> __DgJson for (A, B, C) { fn j(&self) -> String { format!("[{},{},{}]", self.0.j(), self.1.j(), self.2.j()) } }
impl<A: __DgJson, B: __DgJson, C: __DgJson, D: __DgJson> __DgJson for (A, B, C, D) { fn j(&self) -> String { format!("[{},{},{},{}]", self.0.j(), self.1.j(), self.2.j(), self.3.j()) } }
impl<A: __DgJson, B: __DgJson, C: __DgJson, D: __DgJson, E: __DgJson> __DgJson for (A, B, C, D, E) { fn j(&self) -> String { format!("[{},{},{},{},{}]", self.0.j(), self.1.j(), self.2.j(), self.3.j(), self.4.j()) } }
impl<A: __DgJson, B: __DgJson, C: __DgJson, D: __DgJson, E: __DgJson, F: __DgJson> __DgJson for (A, B, C, D, E, F) { fn j(&self) -> String { format!("[{},{},{},{},{},{}]", self.0.j(), self.1.j(), self.2.j(), self.3.j(), self.4.j(), self.5.j()) } }
impl<A: __DgJson, B: __DgJson, C: __DgJson, D: __DgJson, E: __DgJson, F: __DgJson, G: __DgJson> __DgJson for (A, B, C, D, E, F, G) { fn j(&self) -> String { format!("[{},{},{},{},{},{},{}]", self.0.j(), self.1.j(), self.2.j(), self.3.j(), self.4.j(), self.5.j(), self.6.j()) } }
impl<A: __DgJson, B: __DgJson, C: __DgJson, D: __DgJson, E: __DgJson, F: __DgJson, G: __DgJson, H: __DgJson> __DgJson for (A, B, C, D, E, F, G, H) { fn j(&self) -> String { format!("[{},{},{},{},{},{},{},{}]", self.0.j(), self.1.j(), self.2.j(), self.3.j(), self.4.j(), self.5.j(), self.6.j(), self.7.j()) } }
impl<A: __DgJson, B: __DgJson, C: __DgJson, D: __DgJson, E: __DgJson, F: __DgJson, G: __DgJson, H: __DgJson, I: __DgJson> __DgJson for (A, B, C, D, E, F, G, H, I) { fn j(&self) -> String { format!("[{},{},{},{},{},{},{},{},{}]", self.0.j(), self.1.j(), self.2.j(), self.3.j(), self.4.j(), self.5.j(), self.6.j(), self.7.j(), self.8.j()) } }
impl<A: __DgJson, B: __DgJson, C: __DgJson, D: __DgJson, E: __DgJson, F: __DgJson, G: __DgJson, H: __DgJson, I: __DgJson, J: __DgJson> __DgJson for (A, B, C, D, E, F, G, H, I, J) { fn j(&self) -> String { format!("[{},{},{},{},{},{},{},{},{},{}]", self.0.j(), self.1.j(), self.2.j(), self.3.j(), self.4.j(), self.5.j(), self.6.j(), self.7.j(), self.8.j(), self.9.j()) } }
impl<A: __DgJson, B: __DgJson, C: __DgJson, D: __DgJson, E: __DgJson, F: __DgJson, G: __DgJson, H: __DgJson, I: __DgJson, J: __DgJson, K: __DgJson> __DgJson for (A, B, C, D, E, F, G, H, I, J, K) { fn j(&self) -> String { format!("[{},{},{},{},{},{},{},{},{},{},{}]", self.0.j(), self.1.j(), self.2.j(), self.3.j(), self.4.j(), self.5.j(), self.6.j(), self.7.j(), self.8.j(), self.9.j(), self.10.j()) } }
impl<A: __DgJson, B: __DgJson, C: __DgJson, D: __DgJson, E: __DgJson, F: __DgJson, G: __DgJson, H: __DgJson, I: __DgJson, J: __DgJson, K: __DgJson, L: __DgJson> __DgJson for (A, B, C, D, E, F, G, H, I, J, K, L) { fn j(&self) -> String { format!("[{},{},{},{},{},{},{},{},{},{},{},{}]", self.0.j(), self.1.j(), self.2.j(), self.3.j(), self.4.j(), self.5.j(), self.6.j(), self.7.j(), self.8.j(), self.9.j(), self.10.j(), self.11.j()) } }
#[native]
fn __dg_jstr(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() { match c { '"' => o.push_str("\\\""), '\\' => o.push_str("\\\\"), '\n' => o.push_str("\\n"), '\r' => o.push_str("\\r"), '\t' => o.push_str("\\t"), c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)), c => o.push(c) } }
    o.push('"');
    o
}
#[native]
impl __DgJson for String { fn j(&self) -> String { __dg_jstr(self) } }
#[native]
impl __DgJson for char { fn j(&self) -> String { __dg_jstr(&self.to_string()) } }
#[native]
impl<T: __DgJson> __DgJson for Vec<T> { fn j(&self) -> String { format!("[{}]", self.iter().map(__DgJson::j).collect::<Vec<_>>().join(",")) } }
#[native]
impl<T: __DgJson> __DgJson for Option<T> { fn j(&self) -> String { match self { Some(v) => v.j(), None => "null".to_string() } } }
#[native]
impl<T: __DgJson> __DgJson for Box<T> { fn j(&self) -> String { (**self).j() } }
#[native]
impl<T: __DgJson, E: __DgJson> __DgJson for Result<T, E> { fn j(&self) -> String { match self { Ok(v) => format!("{{\"Ok\":{}}}", v.j()), Err(e) => format!("{{\"Err\":{}}}", e.j()) } } }
/// The wire form of `STEM_post`: integers little-endian at their width (`usize` and `isize` as 8
/// bytes), a `bool` and an `Option`'s tag as one byte, a `char` as a `u32`, a `String` or `Vec` as a
/// `u32` length and the items, an enum (and a `Result`: `Ok` 0, `Err` 1) as a `u32` variant index
/// and its fields, a struct, tuple or array as its fields in order.
#[native]
pub trait __DgPut { fn put(&self, b: &mut Vec<u8>); }
#[native]
pub trait __DgGet: Sized { fn get(b: &mut &[u8]) -> Option<Self>; }
#[native]
fn __dg_bytes<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> { if b.len() < n { return None; } let (h, t) = b.split_at(n); *b = t; Some(h) }
#[native]
fn __dg_wire<T: __DgPut>(v: &T) -> Vec<u8> { let mut b = Vec::new(); v.put(&mut b); b }
#[native]
extern "C" fn __dg_put_bytes(slot: *mut std::ffi::c_void, bytes: *const u8, len: usize) {
    let got = if len == 0 || bytes.is_null() { Vec::new() } else { unsafe { std::slice::from_raw_parts(bytes, len) }.to_vec() };
    unsafe { *(slot as *mut Option<Vec<u8>>) = Some(got); }
}
#[native]
fn __dg_unwire<T: __DgGet>(got: Option<Vec<u8>>, name: &str) -> T {
    let Some(bytes) = got else { panic!("effect {name}: the host returned without an answer: it calls put(slot, bytes, len) once") };
    let mut b: &[u8] = &bytes;
    match T::get(&mut b) { Some(v) if b.is_empty() => v, _ => panic!("effect {name}: the host's {} bytes are not its result in the wire form", bytes.len()) }
}
#[native]
impl __DgPut for u8 { fn put(&self, b: &mut Vec<u8>) { b.extend_from_slice(&self.to_le_bytes()) } }
#[native]
impl __DgPut for u16 { fn put(&self, b: &mut Vec<u8>) { b.extend_from_slice(&self.to_le_bytes()) } }
#[native]
impl __DgPut for u32 { fn put(&self, b: &mut Vec<u8>) { b.extend_from_slice(&self.to_le_bytes()) } }
#[native]
impl __DgPut for u64 { fn put(&self, b: &mut Vec<u8>) { b.extend_from_slice(&self.to_le_bytes()) } }
#[native]
impl __DgPut for usize { fn put(&self, b: &mut Vec<u8>) { b.extend_from_slice(&(*self as u64).to_le_bytes()) } }
#[native]
impl __DgPut for i8 { fn put(&self, b: &mut Vec<u8>) { b.extend_from_slice(&self.to_le_bytes()) } }
#[native]
impl __DgPut for i16 { fn put(&self, b: &mut Vec<u8>) { b.extend_from_slice(&self.to_le_bytes()) } }
#[native]
impl __DgPut for i32 { fn put(&self, b: &mut Vec<u8>) { b.extend_from_slice(&self.to_le_bytes()) } }
#[native]
impl __DgPut for i64 { fn put(&self, b: &mut Vec<u8>) { b.extend_from_slice(&self.to_le_bytes()) } }
#[native]
impl __DgPut for isize { fn put(&self, b: &mut Vec<u8>) { b.extend_from_slice(&(*self as i64).to_le_bytes()) } }
#[native]
impl __DgPut for bool { fn put(&self, b: &mut Vec<u8>) { b.push(*self as u8) } }
#[native]
impl __DgPut for char { fn put(&self, b: &mut Vec<u8>) { (*self as u32).put(b) } }
#[native]
impl __DgPut for () { fn put(&self, _: &mut Vec<u8>) {} }
#[native]
impl __DgPut for String { fn put(&self, b: &mut Vec<u8>) { (self.len() as u32).put(b); b.extend_from_slice(self.as_bytes()) } }
#[native]
impl<T: __DgPut> __DgPut for Vec<T> { fn put(&self, b: &mut Vec<u8>) { (self.len() as u32).put(b); for x in self { x.put(b) } } }
#[native]
impl<T: __DgPut, const N: usize> __DgPut for [T; N] { fn put(&self, b: &mut Vec<u8>) { for x in self { x.put(b) } } }
#[native]
impl<T: __DgPut> __DgPut for Option<T> { fn put(&self, b: &mut Vec<u8>) { match self { None => b.push(0), Some(v) => { b.push(1); v.put(b) } } } }
#[native]
impl<T: __DgPut> __DgPut for Box<T> { fn put(&self, b: &mut Vec<u8>) { (**self).put(b) } }
#[native]
impl<T: __DgPut, E: __DgPut> __DgPut for Result<T, E> { fn put(&self, b: &mut Vec<u8>) { match self { Ok(v) => { 0u32.put(b); v.put(b) } Err(e) => { 1u32.put(b); e.put(b) } } } }
#[native]
impl __DgGet for u8 { fn get(b: &mut &[u8]) -> Option<Self> { Some(Self::from_le_bytes(__dg_bytes(b, 1)?.try_into().ok()?)) } }
#[native]
impl __DgGet for u16 { fn get(b: &mut &[u8]) -> Option<Self> { Some(Self::from_le_bytes(__dg_bytes(b, 2)?.try_into().ok()?)) } }
#[native]
impl __DgGet for u32 { fn get(b: &mut &[u8]) -> Option<Self> { Some(Self::from_le_bytes(__dg_bytes(b, 4)?.try_into().ok()?)) } }
#[native]
impl __DgGet for u64 { fn get(b: &mut &[u8]) -> Option<Self> { Some(Self::from_le_bytes(__dg_bytes(b, 8)?.try_into().ok()?)) } }
#[native]
impl __DgGet for usize { fn get(b: &mut &[u8]) -> Option<Self> { usize::try_from(u64::get(b)?).ok() } }
#[native]
impl __DgGet for i8 { fn get(b: &mut &[u8]) -> Option<Self> { Some(Self::from_le_bytes(__dg_bytes(b, 1)?.try_into().ok()?)) } }
#[native]
impl __DgGet for i16 { fn get(b: &mut &[u8]) -> Option<Self> { Some(Self::from_le_bytes(__dg_bytes(b, 2)?.try_into().ok()?)) } }
#[native]
impl __DgGet for i32 { fn get(b: &mut &[u8]) -> Option<Self> { Some(Self::from_le_bytes(__dg_bytes(b, 4)?.try_into().ok()?)) } }
#[native]
impl __DgGet for i64 { fn get(b: &mut &[u8]) -> Option<Self> { Some(Self::from_le_bytes(__dg_bytes(b, 8)?.try_into().ok()?)) } }
#[native]
impl __DgGet for isize { fn get(b: &mut &[u8]) -> Option<Self> { isize::try_from(i64::get(b)?).ok() } }
#[native]
impl __DgGet for bool { fn get(b: &mut &[u8]) -> Option<Self> { match __dg_bytes(b, 1)?[0] { 0 => Some(false), 1 => Some(true), _ => None } } }
#[native]
impl __DgGet for char { fn get(b: &mut &[u8]) -> Option<Self> { char::from_u32(u32::get(b)?) } }
#[native]
impl __DgGet for () { fn get(_: &mut &[u8]) -> Option<Self> { Some(()) } }
#[native]
impl __DgGet for String { fn get(b: &mut &[u8]) -> Option<Self> { let n = u32::get(b)? as usize; String::from_utf8(__dg_bytes(b, n)?.to_vec()).ok() } }
#[native]
impl<T: __DgGet> __DgGet for Vec<T> { fn get(b: &mut &[u8]) -> Option<Self> { let n = u32::get(b)? as usize; if n > b.len() { return None; } let mut v = Vec::with_capacity(n); for _ in 0..n { v.push(T::get(b)?); } Some(v) } }
#[native]
impl<T: __DgGet, const N: usize> __DgGet for [T; N] { fn get(b: &mut &[u8]) -> Option<Self> { let mut v = Vec::with_capacity(N); for _ in 0..N { v.push(T::get(b)?); } v.try_into().ok() } }
#[native]
impl<T: __DgGet> __DgGet for Option<T> { fn get(b: &mut &[u8]) -> Option<Self> { match __dg_bytes(b, 1)?[0] { 0 => Some(None), 1 => Some(Some(T::get(b)?)), _ => None } } }
#[native]
impl<T: __DgGet> __DgGet for Box<T> { fn get(b: &mut &[u8]) -> Option<Self> { T::get(b).map(Box::new) } }
#[native]
impl<T: __DgGet, E: __DgGet> __DgGet for Result<T, E> { fn get(b: &mut &[u8]) -> Option<Self> { match u32::get(b)? { 0 => Some(Ok(T::get(b)?)), 1 => Some(Err(E::get(b)?)), _ => None } } }
#[native]
impl<T0: __DgPut> __DgPut for (T0,) { fn put(&self, b: &mut Vec<u8>) { self.0.put(b); } }
#[native]
impl<T0: __DgGet> __DgGet for (T0,) { fn get(b: &mut &[u8]) -> Option<Self> { Some((T0::get(b)?,)) } }
#[native]
impl<T0: __DgPut, T1: __DgPut> __DgPut for (T0, T1) { fn put(&self, b: &mut Vec<u8>) { self.0.put(b); self.1.put(b); } }
#[native]
impl<T0: __DgGet, T1: __DgGet> __DgGet for (T0, T1) { fn get(b: &mut &[u8]) -> Option<Self> { Some((T0::get(b)?, T1::get(b)?)) } }
#[native]
impl<T0: __DgPut, T1: __DgPut, T2: __DgPut> __DgPut for (T0, T1, T2) { fn put(&self, b: &mut Vec<u8>) { self.0.put(b); self.1.put(b); self.2.put(b); } }
#[native]
impl<T0: __DgGet, T1: __DgGet, T2: __DgGet> __DgGet for (T0, T1, T2) { fn get(b: &mut &[u8]) -> Option<Self> { Some((T0::get(b)?, T1::get(b)?, T2::get(b)?)) } }
#[native]
impl<T0: __DgPut, T1: __DgPut, T2: __DgPut, T3: __DgPut> __DgPut for (T0, T1, T2, T3) { fn put(&self, b: &mut Vec<u8>) { self.0.put(b); self.1.put(b); self.2.put(b); self.3.put(b); } }
#[native]
impl<T0: __DgGet, T1: __DgGet, T2: __DgGet, T3: __DgGet> __DgGet for (T0, T1, T2, T3) { fn get(b: &mut &[u8]) -> Option<Self> { Some((T0::get(b)?, T1::get(b)?, T2::get(b)?, T3::get(b)?)) } }
#[native]
impl<T0: __DgPut, T1: __DgPut, T2: __DgPut, T3: __DgPut, T4: __DgPut> __DgPut for (T0, T1, T2, T3, T4) { fn put(&self, b: &mut Vec<u8>) { self.0.put(b); self.1.put(b); self.2.put(b); self.3.put(b); self.4.put(b); } }
#[native]
impl<T0: __DgGet, T1: __DgGet, T2: __DgGet, T3: __DgGet, T4: __DgGet> __DgGet for (T0, T1, T2, T3, T4) { fn get(b: &mut &[u8]) -> Option<Self> { Some((T0::get(b)?, T1::get(b)?, T2::get(b)?, T3::get(b)?, T4::get(b)?)) } }
#[native]
impl<T0: __DgPut, T1: __DgPut, T2: __DgPut, T3: __DgPut, T4: __DgPut, T5: __DgPut> __DgPut for (T0, T1, T2, T3, T4, T5) { fn put(&self, b: &mut Vec<u8>) { self.0.put(b); self.1.put(b); self.2.put(b); self.3.put(b); self.4.put(b); self.5.put(b); } }
#[native]
impl<T0: __DgGet, T1: __DgGet, T2: __DgGet, T3: __DgGet, T4: __DgGet, T5: __DgGet> __DgGet for (T0, T1, T2, T3, T4, T5) { fn get(b: &mut &[u8]) -> Option<Self> { Some((T0::get(b)?, T1::get(b)?, T2::get(b)?, T3::get(b)?, T4::get(b)?, T5::get(b)?)) } }
#[native]
impl<T0: __DgPut, T1: __DgPut, T2: __DgPut, T3: __DgPut, T4: __DgPut, T5: __DgPut, T6: __DgPut> __DgPut for (T0, T1, T2, T3, T4, T5, T6) { fn put(&self, b: &mut Vec<u8>) { self.0.put(b); self.1.put(b); self.2.put(b); self.3.put(b); self.4.put(b); self.5.put(b); self.6.put(b); } }
#[native]
impl<T0: __DgGet, T1: __DgGet, T2: __DgGet, T3: __DgGet, T4: __DgGet, T5: __DgGet, T6: __DgGet> __DgGet for (T0, T1, T2, T3, T4, T5, T6) { fn get(b: &mut &[u8]) -> Option<Self> { Some((T0::get(b)?, T1::get(b)?, T2::get(b)?, T3::get(b)?, T4::get(b)?, T5::get(b)?, T6::get(b)?)) } }
#[native]
impl<T0: __DgPut, T1: __DgPut, T2: __DgPut, T3: __DgPut, T4: __DgPut, T5: __DgPut, T6: __DgPut, T7: __DgPut> __DgPut for (T0, T1, T2, T3, T4, T5, T6, T7) { fn put(&self, b: &mut Vec<u8>) { self.0.put(b); self.1.put(b); self.2.put(b); self.3.put(b); self.4.put(b); self.5.put(b); self.6.put(b); self.7.put(b); } }
#[native]
impl<T0: __DgGet, T1: __DgGet, T2: __DgGet, T3: __DgGet, T4: __DgGet, T5: __DgGet, T6: __DgGet, T7: __DgGet> __DgGet for (T0, T1, T2, T3, T4, T5, T6, T7) { fn get(b: &mut &[u8]) -> Option<Self> { Some((T0::get(b)?, T1::get(b)?, T2::get(b)?, T3::get(b)?, T4::get(b)?, T5::get(b)?, T6::get(b)?, T7::get(b)?)) } }
#[native]
impl<T0: __DgPut, T1: __DgPut, T2: __DgPut, T3: __DgPut, T4: __DgPut, T5: __DgPut, T6: __DgPut, T7: __DgPut, T8: __DgPut> __DgPut for (T0, T1, T2, T3, T4, T5, T6, T7, T8) { fn put(&self, b: &mut Vec<u8>) { self.0.put(b); self.1.put(b); self.2.put(b); self.3.put(b); self.4.put(b); self.5.put(b); self.6.put(b); self.7.put(b); self.8.put(b); } }
#[native]
impl<T0: __DgGet, T1: __DgGet, T2: __DgGet, T3: __DgGet, T4: __DgGet, T5: __DgGet, T6: __DgGet, T7: __DgGet, T8: __DgGet> __DgGet for (T0, T1, T2, T3, T4, T5, T6, T7, T8) { fn get(b: &mut &[u8]) -> Option<Self> { Some((T0::get(b)?, T1::get(b)?, T2::get(b)?, T3::get(b)?, T4::get(b)?, T5::get(b)?, T6::get(b)?, T7::get(b)?, T8::get(b)?)) } }
#[native]
impl<T0: __DgPut, T1: __DgPut, T2: __DgPut, T3: __DgPut, T4: __DgPut, T5: __DgPut, T6: __DgPut, T7: __DgPut, T8: __DgPut, T9: __DgPut> __DgPut for (T0, T1, T2, T3, T4, T5, T6, T7, T8, T9) { fn put(&self, b: &mut Vec<u8>) { self.0.put(b); self.1.put(b); self.2.put(b); self.3.put(b); self.4.put(b); self.5.put(b); self.6.put(b); self.7.put(b); self.8.put(b); self.9.put(b); } }
#[native]
impl<T0: __DgGet, T1: __DgGet, T2: __DgGet, T3: __DgGet, T4: __DgGet, T5: __DgGet, T6: __DgGet, T7: __DgGet, T8: __DgGet, T9: __DgGet> __DgGet for (T0, T1, T2, T3, T4, T5, T6, T7, T8, T9) { fn get(b: &mut &[u8]) -> Option<Self> { Some((T0::get(b)?, T1::get(b)?, T2::get(b)?, T3::get(b)?, T4::get(b)?, T5::get(b)?, T6::get(b)?, T7::get(b)?, T8::get(b)?, T9::get(b)?)) } }
#[native]
impl<T0: __DgPut, T1: __DgPut, T2: __DgPut, T3: __DgPut, T4: __DgPut, T5: __DgPut, T6: __DgPut, T7: __DgPut, T8: __DgPut, T9: __DgPut, T10: __DgPut> __DgPut for (T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10) { fn put(&self, b: &mut Vec<u8>) { self.0.put(b); self.1.put(b); self.2.put(b); self.3.put(b); self.4.put(b); self.5.put(b); self.6.put(b); self.7.put(b); self.8.put(b); self.9.put(b); self.10.put(b); } }
#[native]
impl<T0: __DgGet, T1: __DgGet, T2: __DgGet, T3: __DgGet, T4: __DgGet, T5: __DgGet, T6: __DgGet, T7: __DgGet, T8: __DgGet, T9: __DgGet, T10: __DgGet> __DgGet for (T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10) { fn get(b: &mut &[u8]) -> Option<Self> { Some((T0::get(b)?, T1::get(b)?, T2::get(b)?, T3::get(b)?, T4::get(b)?, T5::get(b)?, T6::get(b)?, T7::get(b)?, T8::get(b)?, T9::get(b)?, T10::get(b)?)) } }
#[native]
impl<T0: __DgPut, T1: __DgPut, T2: __DgPut, T3: __DgPut, T4: __DgPut, T5: __DgPut, T6: __DgPut, T7: __DgPut, T8: __DgPut, T9: __DgPut, T10: __DgPut, T11: __DgPut> __DgPut for (T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11) { fn put(&self, b: &mut Vec<u8>) { self.0.put(b); self.1.put(b); self.2.put(b); self.3.put(b); self.4.put(b); self.5.put(b); self.6.put(b); self.7.put(b); self.8.put(b); self.9.put(b); self.10.put(b); self.11.put(b); } }
#[native]
impl<T0: __DgGet, T1: __DgGet, T2: __DgGet, T3: __DgGet, T4: __DgGet, T5: __DgGet, T6: __DgGet, T7: __DgGet, T8: __DgGet, T9: __DgGet, T10: __DgGet, T11: __DgGet> __DgGet for (T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11) { fn get(b: &mut &[u8]) -> Option<Self> { Some((T0::get(b)?, T1::get(b)?, T2::get(b)?, T3::get(b)?, T4::get(b)?, T5::get(b)?, T6::get(b)?, T7::get(b)?, T8::get(b)?, T9::get(b)?, T10::get(b)?, T11::get(b)?)) } }
#[native]
fn __dg_trace_file() -> &'static Option<std::sync::Mutex<std::fs::File>> {
    static FILE: std::sync::OnceLock<Option<std::sync::Mutex<std::fs::File>>> = std::sync::OnceLock::new();
    FILE.get_or_init(|| std::env::var_os("DANGER_EFFECT_TRACE").and_then(|p| std::fs::OpenOptions::new().create(true).append(true).open(p).ok()).map(std::sync::Mutex::new))
}
#[native]
#[inline]
fn __dg_tracing() -> bool { __dg_trace_file().is_some() }
/// Calls the host and writes the call's line while no other effect runs, so that the trace's order
/// is an order in which the calls happened one at a time.
#[native]
fn __dg_traced<T: __DgJson>(name: &str, args: &[String], call: impl FnOnce() -> T) -> T {
    use std::io::Write;
    let Some(file) = __dg_trace_file() else { return call() };
    let mut file = file.lock().unwrap_or_else(|e| e.into_inner());
    let r = call();
    let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
    let pid = std::thread::current().name().unwrap_or("host").to_string();
    let line = format!("{{\"effect\":\"{name}\",\"args\":[{}],\"result\":{},\"pid\":\"{pid}\",\"t\":{t}}}\n", args.join(","), r.j());
    let _ = file.write_all(line.as_bytes());
    r
}
"#;

/// Each call of an effect as statements: in the native build a call of the host, in the model the
/// action, one step under the spec's lock.
/// The tokens with each call written out, and the procs, not `unfair`, that make a call that waits.
fn calls(tokens: &[Token], effects: &[Effect]) -> Result<(Vec<Token>, BTreeSet<String>)> {
    let depth = depths(tokens);
    let mut waiting = BTreeSet::new();
    // The proc or machine whose body holds `tokens[i]`, unless it is `unfair`.
    let holder = |i: usize| -> Option<String> {
        let at = (0..i).rev().find(|&j| depth[j] == 0 && (tokens[j].is("proc") || tokens[j].is("machine")) && tokens.get(j + 1).is_some_and(Token::is_ident))?;
        let open = (at..i).find(|&j| tokens[j].is("{"))?;
        let unfair = tokens[at..open].iter().any(|t| t.is("unfair"));
        (!unfair).then(|| tokens[at + 1].text.clone())
    };
    // Spec items are left as they are: an action does not call an effect.
    let mut in_spec = vec![false; tokens.len()];
    let mut i = 0;
    while i < tokens.len() {
        if depth[i] == 0 && tokens[i].is("spec") && tokens.get(i + 2).is_some_and(|t| t.is("{")) {
            let end = close_of(tokens, i + 2).unwrap_or(tokens.len() - 1);
            in_spec[i..=end].iter_mut().for_each(|x| *x = true);
            i = end;
        }
        i += 1;
    }
    let mut out: Vec<Token> = Vec::new();
    let mut fresh = 0usize;
    let mut i = 0;
    let mut emitted = 0; // tokens[..emitted] are in `out`, or written again
    while i < tokens.len() {
        let t = &tokens[i];
        let effect = effects.iter().find(|e| t.is(&e.name));
        let called = effect.is_some()
            && !in_spec[i]
            && tokens.get(i + 1).is_some_and(|n| n.is("("))
            && !(i > 0 && matches!(tokens[i - 1].text.as_str(), "." | "::" | "fn"));
        if !called {
            i += 1;
            continue;
        }
        let effect = effect.unwrap();
        let line = t.line;
        let refuse = || Error::at(line, format!("effect `{0}` is called as a statement of its own: `let x = {0}(..);`, `x = {0}(..);` or `{0}(..);`", effect.name));
        let close = close_of(tokens, i + 1).ok_or_else(refuse)?;
        if !tokens.get(close + 1).is_some_and(|t| t.is(";")) {
            return Err(refuse());
        }
        // The statement starts after the last `;` or `}` at its depth, or the `{` that holds it.
        let mut start = i;
        while start > 0 {
            let prev = &tokens[start - 1];
            // A `}` has the depth of what it closes, one more than the statement after it.
            if depth[start - 1] == depth[i] && prev.is(";") || depth[start - 1] == depth[i] + 1 && prev.is("}") || depth[start - 1] < depth[i] && prev.is("{") {
                break;
            }
            if depth[start - 1] < depth[i] {
                return Err(refuse());
            }
            start -= 1;
        }
        if start < emitted {
            return Err(refuse());
        }
        let head = &tokens[start..i];
        // A result in the wire form may have no value to start from: it is held as an `Option`.
        let held = effect.ret.as_ref().is_some_and(|r| !words(r));
        let taken = if held { format!("__dg_r{fresh}.take().expect(\"effect {}: its answer\")", effect.name) } else { format!("__dg_r{fresh}") };
        let tail = match head {
            [] => String::new(),
            // A `let` without a type takes the result's, as a pattern that a later step reads must.
            [l, .., eq] if l.is("let") && eq.is("=") => match (&effect.ret, head.iter().any(|t| t.is(":"))) {
                (Some(ret), false) => format!("{}: {} = {taken};", render(&head[..head.len() - 1]), render(ret)),
                _ => format!("{} = {taken};", render(&head[..head.len() - 1])),
            },
            [.., eq] if eq.is("=") && !head.iter().any(|t| t.is("let")) => format!("{} = {taken};", render(&head[..head.len() - 1])),
            _ => return Err(refuse()),
        };
        if !tail.is_empty() && effect.ret.is_none() {
            return Err(Error::at(line, format!("effect `{}` gives no result to bind", effect.name)));
        }
        let args = split_top(&tokens[i + 2..close], ",").into_iter().filter(|a| !a.is_empty()).collect::<Vec<_>>();
        if args.len() != effect.params.len() {
            return Err(Error::at(line, format!("effect `{}` takes {} arguments, and this call gives {}", effect.name, effect.params.len(), args.len())));
        }
        let mut code = String::new();
        let mut names = Vec::new();
        for (k, (arg, (_, ty))) in args.iter().zip(&effect.params).enumerate() {
            // A literal, a param or a local of the caller is passed as it is, with no local of its own: only
            // the caller writes its locals, so the value is the same after the call's ticks, and a proof
            // needs no fact about a copy.
            if let [t] = arg.as_slice() {
                if abi(ty).is_some() && matches!(t.kind, crate::lexer::Kind::Ident | crate::lexer::Kind::Literal) {
                    names.push(format!("({} as {})", t.text, render(ty)));
                    continue;
                }
            }
            // A value in the wire form is copied, so that the local it came from stays whole in every step.
            let copy = if abi(ty).is_some() { "" } else { ".clone()" };
            writeln!(code, "let __dg_a{fresh}_{k}: {} = ({}){copy};", render(ty), render(arg)).unwrap();
            names.push(format!("__dg_a{fresh}_{k}"));
        }
        // The spec's helpers take their arguments by value: one in the wire form is a copy each time.
        let again: Vec<String> = names.iter().zip(&effect.params).map(|(a, (_, ty))| if abi(ty).is_some() { a.clone() } else { format!("{a}.clone()") }).collect();
        let with = if names.is_empty() { String::new() } else { format!(", {}", again.join(", ")) };
        let (s, n) = (&effect.spec, &effect.name);
        let assign = |value: &str| match (&effect.ret, held) {
            (Some(_), true) => format!("__dg_r{fresh} = Some({value});"),
            (Some(_), false) => format!("__dg_r{fresh} = {value};"),
            (None, _) => format!("{value};"),
        };
        // `waits`: the call is disabled until the action allows an answer, as a `lock .. until` is.
        if effect.waits {
            waiting.extend(holder(i));
        }
        let wait = if effect.waits { format!(" until __dg_eff_{n}_count(&*__dg_s{fresh}{with}) > 0") } else { String::new() };
        match &effect.ret {
            Some(ret) if held => writeln!(code, "let mut __dg_r{fresh}: Option<{}> = None;", render(ret)).unwrap(),
            Some(ret) => writeln!(code, "let mut __dg_r{fresh}: {} = {};", render(ret), blank(ret)).unwrap(),
            None => {}
        }
        // `blocking for [exactly] D`: in the model the call first takes up to (or exactly) D ticks (src/parser/host.rs).
        let busy = match &effect.ticks {
            Some(d) if effect.exact_ticks => format!(
                "__dg_busy {n} {} for (({}) as u64); ",
                effects.iter().position(|e| e.name == *n).unwrap_or(0) + 1,
                render(d)
            ),
            Some(d) => format!("let __dg_t{fresh}: u64 = choose(0..(({}) as u64) + 1); __dg_busy {n} {} for __dg_t{fresh}; ", render(d), effects.iter().position(|e| e.name == *n).unwrap_or(0) + 1),
            None => String::new(),
        };
        let answer = format!(
            "let __dg_n{fresh}: usize = __dg_eff_{n}_count(&*__dg_s{fresh}{with}); assert!(__dg_n{fresh} > 0, \"effect {n}: `{s}.{}` allows no answer here (with `waits` the call would wait for one)\"); if __dg_n{fresh} > 0 {{ let __dg_k{fresh}: usize = choose(0..__dg_n{fresh}); {} }}",
            effect.action,
            assign(&format!("__dg_eff_{n}_take(&mut *__dg_s{fresh}{with}, __dg_k{fresh})"))
        );
        // `faults`: the explorer tries each outcome: the reply came (0), the request was lost before it
        // took effect (1), or it took effect and its reply was lost (2). The action runs for 0 and 2.
        let answer = match effect.faults {
            f if !f.any() => answer,
            f => {
                let mut outcomes = vec!["0u64"];
                if f.lost {
                    outcomes.push("1u64");
                }
                if f.unknown {
                    outcomes.push("2u64");
                }
                let pick = if outcomes.len() == 2 { format!("if choose(0..2usize) == 0 {{ 0u64 }} else {{ {} }}", outcomes[1]) } else { "choose(0..3u64)".to_string() };
                format!("let __dg_f{fresh}: u64 = {pick}; if __dg_f{fresh} == 1 {{ {} }} else {{ {answer} if __dg_f{fresh} == 2 {{ {} }} }}", assign("false"), assign("false"))
            }
        };
        writeln!(
            code,
            "if __DG_HOSTED {{ {} }} else {{ {busy}lock __dg_s{fresh} = {s}{wait} {{ {answer} }} }}",
            assign(&format!("__dg_eff_{n}({})", again.join(", "))),
        )
        .unwrap();
        code.push_str(&tail);
        out.extend_from_slice(&tokens[emitted..start]);
        out.extend(toks(&code, line));
        emitted = close + 2;
        i = close + 2;
        fresh += 1;
    }
    out.extend_from_slice(&tokens[emitted..]);
    Ok((out, waiting))
}

/// Whether an item is what an effect needs in a native build only: the host's C function, the call
/// of it, and the trace's writer. `danger emit --functions` and `danger replay` leave them out.
pub fn host_only(item: &crate::ast::RustItem) -> bool {
    let named = |n: &str| item.name.as_deref() == Some(n);
    let wrapper = item.name.as_deref().is_some_and(|n| n.starts_with("__dg_eff_") && !n.ends_with("_count") && !n.ends_with("_take"));
    wrapper
        || named("__dg_trace_file")
        || named("__dg_tracing")
        || named("__dg_traced")
        || ["__dg_jstr", "__dg_bytes", "__dg_wire", "__dg_put_bytes", "__dg_unwire", "__DgPut", "__DgGet"].iter().any(|n| named(n))
        || (item.keyword == "extern" && item.body.iter().any(|t| t.text.starts_with("__dg_host_")))
        // The wire form's codec, and the trace's JSON of what only a wire-form value holds.
        || (item.keyword == "impl" && item.only == Some(crate::ast::Only::Native) && item.body.iter().any(|t| t.is("__DgPut") || t.is("__DgGet") || t.is("__DgJson")))
}
