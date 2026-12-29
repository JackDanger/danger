//! A small independent check on the exact function that will be compiled.
//! A proof of a precondition at call sites is deliberately insufficient
//! to introduce unsafe code. The accepted indices are safe for every input.

use crate::ast::Program;
use crate::lexer::lex;

/// Restrict to a closed set of plain function items. This rules out aliases
/// shadowing primitives (including usize with an overloaded remainder),
/// imported bindings, lint attributes, proc macros, cfg and external modules.
/// Decline raw strings and character literals that could confuse the span
/// scanner. The tokens must be precisely those the prover saw.
pub(super) fn plain_module(source: &str, program: &Program) -> bool {
    if !source.is_ascii()
        || source.contains(['#', '"', '\''])
        || program
            .rust_items
            .iter()
            .any(|item| item.keyword != "fn" || !item.attrs.is_empty())
    {
        return false;
    }
    let Ok(tokens) = lex(source) else {
        return false;
    };
    tokens.iter().map(|t| &t.text).eq(program
        .rust_items
        .iter()
        .flat_map(|item| &item.body)
        .map(|t| &t.text))
}

fn decimal(s: &str) -> Option<usize> {
    if s.bytes().all(|b| b.is_ascii_digit()) {
        s.parse().ok()
    } else {
        None
    }
}

/// SAFETY of the generated read: the only receiver is the actual immutable
/// array argument. No lets, calls, casts, other bindings or mutation intervene.
/// The primitive slice method is named directly, so no trait method on the
/// array can intercept it. See literal_index, guarded_index and remainder_index in
/// proofs/src/ContractElision.antt.
pub(super) fn read(source: &str, name: &str, program: &Program) -> Option<String> {
    let mut named = program
        .rust_items
        .iter()
        .filter(|item| item.name.as_deref() == Some(name));
    let item = named.next()?;
    if named.next().is_some()
        || !item.contract.requires.is_empty()
        || item.contract.ensures.is_empty()
    {
        return None;
    }
    let tokens = lex(source).ok()?;
    if !tokens
        .iter()
        .map(|t| &t.text)
        .eq(item.body.iter().map(|t| &t.text))
    {
        return None;
    }
    let words: Vec<_> = tokens.iter().map(|t| t.text.as_str()).collect();
    expression(&words)
}

fn expression(words: &[&str]) -> Option<String> {
    let words = words.strip_prefix(&["pub"]).unwrap_or(words);
    let ["fn", _, "(", array, ":", "&", "[", ty, ";", size, "]", tail @ ..] = words else {
        return None;
    };
    if !matches!(
        *ty,
        "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize" | "bool"
    ) {
        return None;
    }
    let len = decimal(size)?;
    let read = |index: &str| format!("unsafe {{ *<[_]>::get_unchecked({array}, {index}) }}");
    let expr = match tail {
        [")", "->", ret, "{", receiver, "[", k, "]", "}"]
            if ret == ty && receiver == array && decimal(k)? < len =>
        {
            read(&format!("{k}usize"))
        }
        [",", i, ":", "usize", ")", "->", ret, "{", receiver, "[", arg, "%", k, "]", "}"]
            if ret == ty
                && receiver == array
                && i == arg
                && i != array
                && (1..=len).contains(&decimal(k)?) =>
        {
            read(&format!("{i} % {k}usize"))
        }
        [",", i, ":", "usize", ")", "->", ret, "{", "if", tested, "<", limit, "{", receiver, "[", arg, "]", "}", "else", "{", "0", "}", "}"]
            if ret == ty
                && *ty != "bool"
                && receiver == array
                && i == tested
                && i == arg
                && i != array
                && (1..=len).contains(&decimal(limit)?) =>
        {
            format!("if {i} < {limit}usize {{ {} }} else {{ 0 }}", read(i))
        }
        _ => return None,
    };
    Some(format!(" {expr} "))
}
