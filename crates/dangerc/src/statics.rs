//! Reads an atomic `static` as the `shared` state it is.
//!
//! A checker sees only what is `shared`, `aux` or local, so [`crate::hidden`] refuses a `static` that
//! can change. An atomic one that is only used through methods with an operation of the same meaning
//! can be written with those operations: `M.store(1, SeqCst)` is `store M = 1`. A sum is none of them,
//! as `fetch_add` wraps where `fetch M += 1` stops. If a single use is anything else, or the program so
//! written does not pass both builds, all stays as it was and is refused.
use std::collections::BTreeMap;

use crate::ast::{Only, Program};
use crate::lexer::{Kind, Token};
use crate::rename::group_end;
use crate::sugar::{split_top, toks};

/// Statements that speak of the state without taking a step.
const CLAIMS: &[&str] = &["invariant", "transition", "lemma", "property", "refines"];

pub fn as_shared(tokens: &[Token]) -> Option<Vec<Token>> {
    let statics = found(tokens);
    if statics.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(tokens.len());
    let (mut at, mut depth, mut claim) = (0, 0i32, false);
    while at < tokens.len() {
        let t = &tokens[at];
        if depth == 0 {
            if let Some((prim, value, end)) = declared(tokens, at) {
                out.extend(toks(&format!("shared {}: {prim} =", tokens[at + 1].text), t.line));
                out.extend(value.iter().cloned());
                out.extend(toks(";", t.line));
                at = end;
                continue;
            }
            // Code in a module of its own keeps to Rust, and what a macro makes of a name is unknown.
            let closed = ["mod", "impl", "trait", "macro_rules"].iter().any(|w| t.is(w));
            // Nor is it known here what the file of a module does.
            let elsewhere = t.is("mod") && tokens.get(at + 2).is_some_and(|t| t.is(";"));
            if elsewhere || closed && rest_of_item(tokens, at).iter().any(|t| mentions(t, &statics)) {
                return None;
            }
            claim |= CLAIMS.iter().any(|w| t.is(w));
            claim &= !t.is(";");
        }
        if statics.contains_key(t.text.as_str()) {
            let (code, end) = used(tokens, at, &statics, claim)?;
            out.extend(code);
            at = end;
            continue;
        }
        if mentions(t, &statics) {
            return None;
        }
        if t.kind == Kind::Punct {
            depth += i32::from(["(", "[", "{"].iter().any(|w| t.is(w))) - i32::from([")", "]", "}"].iter().any(|w| t.is(w)));
            claim &= !(depth == 0 && t.is("}"));
        }
        out.push(t.clone());
        at += 1;
    }
    Some(out)
}

/// Whether the program that [`as_shared`] made can be built both ways.
pub fn stands(program: &Program) -> bool {
    program.not_inlined.is_empty() && [Only::Native, Only::Model].into_iter().all(|build| crate::sema::analyze(&program.for_build(build)).is_ok())
}

type Statics<'t> = BTreeMap<&'t str, &'static str>;

fn found(tokens: &[Token]) -> Statics<'_> {
    let mut out = Statics::new();
    let mut depth = 0;
    for at in 0..tokens.len() {
        if depth == 0 {
            if let Some((prim, ..)) = declared(tokens, at) {
                out.insert(&tokens[at + 1].text, prim);
            }
        }
        let t = &tokens[at];
        if t.kind == Kind::Punct {
            depth += i32::from(["(", "[", "{"].iter().any(|w| t.is(w))) - i32::from([")", "]", "}"].iter().any(|w| t.is(w)));
        }
    }
    out
}

/// A name in a string counts too, as `format!("{M}")` reads it.
fn mentions(t: &Token, statics: &Statics) -> bool {
    t.text.split(|c: char| !(c.is_alphanumeric() || c == '_')).any(|word| statics.contains_key(word))
}

fn rest_of_item(tokens: &[Token], at: usize) -> &[Token] {
    let open = tokens[at..].iter().position(|t| t.is("{") || t.is(";")).map_or(tokens.len(), |k| at + k);
    let end = if tokens.get(open).is_some_and(|t| t.is("{")) { group_end(tokens, open) } else { open };
    &tokens[at..end]
}

/// `static NAME: AtomicT = AtomicT::new(VALUE);` at `at`: the type inside, the value and the end.
fn declared(tokens: &[Token], at: usize) -> Option<(&'static str, &[Token], usize)> {
    if !tokens[at].is("static") || !tokens.get(at + 1)?.is_ident() || !tokens.get(at + 2)?.is(":") {
        return None;
    }
    // An attribute may say that only one build has it.
    if at > 0 && !(tokens[at - 1].is(";") || tokens[at - 1].is("}")) {
        return None;
    }
    let (atomic, equals) = path(tokens, at + 3)?;
    let (made, open) = path(tokens, equals + 1)?;
    let new = tokens.get(open - 1)?.is("new") && made == "new" && tokens.get(open)?.is("(");
    let named = open >= 3 && tokens[open - 2].is("::") && tokens[open - 3].is(atomic);
    if !tokens.get(equals)?.is("=") || !new || !named {
        return None;
    }
    let end = group_end(tokens, open);
    if !tokens.get(end)?.is(";") {
        return None;
    }
    Some((inside(atomic)?, &tokens[open + 1..end - 1], end + 1))
}

fn inside(atomic: &str) -> Option<&'static str> {
    Some(match atomic {
        "AtomicBool" => "bool",
        "AtomicU8" => "u8",
        "AtomicU16" => "u16",
        "AtomicU32" => "u32",
        "AtomicU64" => "u64",
        "AtomicUsize" => "usize",
        "AtomicI8" => "i8",
        "AtomicI16" => "i16",
        "AtomicI32" => "i32",
        "AtomicI64" => "i64",
        "AtomicIsize" => "isize",
        _ => return None,
    })
}

/// The last word of `a::b::C` at `at`, and where the path ends.
fn path(tokens: &[Token], mut at: usize) -> Option<(&str, usize)> {
    while tokens.get(at)?.is_ident() && tokens.get(at + 1).is_some_and(|t| t.is("::")) {
        at += 2;
    }
    tokens[at].is_ident().then(|| (tokens[at].text.as_str(), at + 1))
}

/// The operation for one use, and the end of what it stands for.
fn used(tokens: &[Token], at: usize, statics: &Statics, claim: bool) -> Option<(Vec<Token>, usize)> {
    let before = at.checked_sub(1).map(|k| &tokens[k]);
    if before.is_some_and(|t| t.is(".") || t.is("::") || t.is("&") || t.is("let") || t.is("|") || t.is("mut")) || !tokens.get(at + 1)?.is(".") {
        return None;
    }
    let (name, line, method) = (&tokens[at].text, tokens[at].line, tokens.get(at + 2)?);
    if !tokens.get(at + 3)?.is("(") {
        return None;
    }
    let end = group_end(tokens, at + 3);
    let split = split_top(&tokens[at + 4..end - 1], ",");
    let arguments: Vec<&[Token]> = split.iter().map(|a| &a[..]).filter(|a| !a.is_empty()).collect();
    if claim {
        return (method.is("load") && arguments.len() == 1).then(|| (vec![tokens[at].clone()], end));
    }
    // An argument may use another.
    let value = |tokens: &[Token]| -> Option<Vec<Token>> {
        (!tokens.iter().any(|t| mentions(t, statics))).then(|| {
            let mut all = toks("(", line);
            all.extend(tokens.iter().cloned());
            all.extend(toks(")", line));
            all
        })
    };
    let starts = before.is_none_or(|t| t.is(";") || t.is("{") || t.is("}"));
    let whole = starts && tokens.get(end).is_some_and(|t| t.is(";"));
    let mut code = match (method.text.as_str(), &arguments[..]) {
        ("load", [order]) => toks(&format!("load@{} {name}", ordering(order)?), line),
        ("store", [new, order]) if whole => {
            let mut code = toks(&format!("store@{} {name} =", ordering(order)?), line);
            code.extend(value(new)?);
            code
        }
        ("swap", [new, order]) => {
            let mut code = toks(&format!("swap@{} {name} =", ordering(order)?), line);
            code.extend(value(new)?);
            code
        }
        ("fetch_and" | "fetch_or" | "fetch_xor", [with, order]) => {
            let by = match method.text.as_str() {
                "fetch_and" => "&=",
                "fetch_or" => "|=",
                _ => "^=",
            };
            let mut code = toks(&format!("fetch@{} {name} {by}", ordering(order)?), line);
            code.extend(value(with)?);
            code
        }
        ("compare_exchange" | "compare_exchange_weak", [old, new, won, lost]) => {
            let word = if method.is("compare_exchange") { "cas" } else { "cas_weak" };
            let mut code = toks(&format!("{word}@{}/{} {name}:", ordering(won)?, ordering(lost)?), line);
            code.extend(value(old)?);
            code.extend(toks("=>", line));
            code.extend(value(new)?);
            code
        }
        _ => return None,
    };
    if !tokens.get(end).is_some_and(|t| t.is(";")) {
        let inner = std::mem::take(&mut code);
        code = toks("(", line);
        code.extend(inner);
        code.extend(toks(")", line));
    }
    Some((code, end))
}

fn ordering(argument: &[Token]) -> Option<&'static str> {
    let (last, end) = path(argument, 0)?;
    if end != argument.len() {
        return None;
    }
    Some(match last {
        "Relaxed" => "relaxed",
        "Acquire" => "acquire",
        "Release" => "release",
        "AcqRel" => "acqrel",
        "SeqCst" => "seqcst",
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::lex;

    fn written(source: &str) -> Option<String> {
        as_shared(&lex(source).unwrap()).map(|t| t.iter().map(|t| t.text.clone()).collect::<Vec<_>>().join(" "))
    }

    #[test]
    fn each_use_becomes_the_operation_of_the_same_meaning() {
        let program = |body: &str| format!("static M: AtomicU8 = AtomicU8::new(0);\nproc p {{ {body} }}\n");
        for (rust, danger) in [
            ("M.store(1, Ordering::SeqCst);", "store @ seqcst M = ( 1 ) ;"),
            ("let n = M.load(std::sync::atomic::Ordering::Acquire);", "let n = load @ acquire M ;"),
            ("if M.load(SeqCst) == 1 { }", "if ( load @ seqcst M ) == 1 { }"),
            ("let o = M.swap(2, AcqRel);", "let o = swap @ acqrel M = ( 2 ) ;"),
            ("let o = M.fetch_or(2, SeqCst);", "let o = fetch @ seqcst M |= ( 2 ) ;"),
            ("let w = M.compare_exchange(0, 1, AcqRel, Relaxed).is_ok();", "let w = ( cas @ acqrel / relaxed M : ( 0 ) => ( 1 ) ) . is_ok ( ) ;"),
        ] {
            assert_eq!(written(&program(rust)).unwrap(), format!("shared M : u8 = 0 ; proc p {{ {danger} }}"));
        }
        assert_eq!(written("static M: AtomicBool = AtomicBool::new(false);\ninvariant c: !M.load(SeqCst);").unwrap(), "shared M : bool = false ; invariant c : ! M ;");
    }

    #[test]
    fn a_use_without_such_an_operation_leaves_the_program_as_it_is() {
        for body in [
            "M.fetch_add(1, SeqCst);",
            "M.fetch_max(1, SeqCst);",
            "M.store(1, order);",
            "take(&M);",
            "let r = &M;",
            "M.store(M.load(SeqCst), SeqCst);",
            "println!(\"{M:?}\");",
            "let M = 1;",
            "other::M.store(1, SeqCst);",
            "f(M.store(1, SeqCst));",
        ] {
            assert_eq!(written(&format!("static M: AtomicU8 = AtomicU8::new(0);\nproc p {{ {body} }}")), None, "{body}");
        }
        for items in [
            "static M: AtomicU8 = make();",
            "static M: Mutex<u8> = Mutex::new(0);",
            "static M: AtomicU8 = AtomicU8::new(0);\nmod k { fn f() { super::M.store(1, SeqCst); } }",
            "static M: AtomicU8 = AtomicU8::new(0);\nmacro_rules! put { () => { M.store(1, SeqCst) } }",
            "mod k;\nstatic M: AtomicU8 = AtomicU8::new(0);",
            "pub static M: AtomicU8 = AtomicU8::new(0);",
            "#[native]\nstatic M: AtomicU8 = AtomicU8::new(0);",
            "fn f() { static M: AtomicU8 = AtomicU8::new(0); }",
        ] {
            assert_eq!(written(items), None, "{items}");
        }
    }
}
