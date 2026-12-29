//! Go emission for Rust items (enums, structs, consts, fns) and expressions.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::*;
use crate::lexer::{Kind, Token};

use super::{go_type, pascal_case, Imports};

/// Tracks enum definitions so `Enum::Variant { ... }` and match arms lower cleanly to Go.
#[derive(Clone)]
pub(super) struct EnumDef {
    pub(super) name: String,
    pub(super) variants: Vec<EnumVariant>,
}

#[derive(Clone)]
pub(super) struct EnumVariant {
    pub(super) name: String,
    /// Named fields `(field_name, go_type)` or tuple fields `("f0", go_type)`.
    pub(super) fields: Vec<(String, String)>,
}


pub(super) fn sanitize_ident(raw: &str) -> String {
    raw.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}

pub(super) fn render_tokens_raw(tokens: &[Token]) -> String {
    crate::lexer::render(tokens)
}

pub(super) fn proc_count_expr(
    proc: &Proc,
    enums: &BTreeMap<String, EnumDef>,
    prefixed: &BTreeSet<String>,
    prefix: &str,
    imports: &mut Imports,
) -> String {
    match &proc.index {
        Some((_, lo, hi)) => {
            let lo_e = translate_expr_prefixed(lo, enums, prefixed, prefix, imports);
            let hi_e = translate_expr_prefixed(hi, enums, prefixed, prefix, imports);
            format!("(uint64({hi_e}) - uint64({lo_e}))")
        }
        None => "1".into(),
    }
}

pub(super) fn split_closure(tokens: &[Token]) -> (&str, &[Token]) {
    if tokens.len() >= 3 && tokens[0].is("|") {
        if let Some(end) = tokens[1..].iter().position(|t| t.is("|")) {
            let var = if end >= 1 { tokens[1].text.as_str() } else { "_" };
            return (var, &tokens[end + 2..]);
        }
    }
    ("_", tokens)
}

pub(super) fn extract_array_literal(tokens: &[Token]) -> Vec<&[Token]> {
    if tokens.first().is_some_and(|t| t.is("[")) && tokens.last().is_some_and(|t| t.is("]")) {
        split_top_tokens(&tokens[1..tokens.len() - 1], ",")
    } else {
        vec![tokens]
    }
}

pub(super) fn split_range(tokens: &[Token]) -> Option<(&[Token], &[Token])> {
    let mut depth = 0usize;
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.saturating_sub(1),
            ".." if depth == 0 => return Some((&tokens[..i], &tokens[i + 1..])),
            _ => {}
        }
    }
    None
}

pub(super) fn split_range_inclusive(tokens: &[Token]) -> Option<(&[Token], &[Token])> {
    let mut depth = 0usize;
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.saturating_sub(1),
            "..=" if depth == 0 => return Some((&tokens[..i], &tokens[i + 1..])),
            _ => {}
        }
    }
    None
}

pub(super) fn split_top_tokens<'a>(tokens: &'a [Token], sep: &str) -> Vec<&'a [Token]> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.saturating_sub(1),
            s if s == sep && depth == 0 => {
                parts.push(&tokens[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < tokens.len() {
        parts.push(&tokens[start..]);
    }
    parts
}

pub(super) fn parse_enum_def(body: &[Token]) -> Option<EnumDef> {
    let enum_pos = body.iter().position(|t| t.is("enum"))?;
    let name = body.get(enum_pos + 1)?.text.clone();
    let open = body.iter().position(|t| t.is("{"))?;
    let close = body.iter().rposition(|t| t.is("}"))?;
    let inner = &body[open + 1..close];
    let mut variants = Vec::new();
    for part in split_top_tokens(inner, ",") {
        // Strip leading attributes on variants.
        let mut i = 0;
        while part.get(i).is_some_and(|t| t.is("#")) {
            i += 1;
            if part.get(i).is_some_and(|t| t.is("[")) {
                let mut d = 0;
                while i < part.len() {
                    if part[i].is("[") {
                        d += 1;
                    } else if part[i].is("]") {
                        d -= 1;
                        if d == 0 {
                            i += 1;
                            break;
                        }
                    }
                    i += 1;
                }
            }
        }
        let Some(vname) = part.get(i).filter(|t| t.is_ident()).map(|t| t.text.clone()) else {
            continue;
        };
        let mut fields = Vec::new();
        if part.get(i + 1).is_some_and(|t| t.is("{")) {
            let end = part.len().saturating_sub(1);
            for f in split_top_tokens(&part[i + 2..end], ",") {
                if let Some(colon) = f.iter().position(|t| t.is(":")) {
                    let fname = f[0].text.clone();
                    let fty = go_type(&render_tokens_raw(&f[colon + 1..]));
                    fields.push((fname, fty));
                }
            }
        } else if part.get(i + 1).is_some_and(|t| t.is("(")) {
            let end = part.len().saturating_sub(1);
            for (k, f) in split_top_tokens(&part[i + 2..end], ",").iter().enumerate() {
                if !f.is_empty() {
                    fields.push((format!("f{k}"), go_type(&render_tokens_raw(f))));
                }
            }
        }
        variants.push(EnumVariant { name: vname, fields });
    }
    Some(EnumDef { name, variants })
}

pub(super) fn emit_enum_go(def: &EnumDef, out: &mut String) {
    out.push_str("const (\n");
    for (idx, v) in def.variants.iter().enumerate() {
        if idx == 0 {
            writeln!(out, "\t{}_{}_tag = iota", def.name, v.name).unwrap();
        } else {
            writeln!(out, "\t{}_{}_tag", def.name, v.name).unwrap();
        }
    }
    out.push_str(")\n\n");
    writeln!(out, "type {} struct {{", def.name).unwrap();
    out.push_str("\t__tag int\n");
    for v in &def.variants {
        for (fname, fty) in &v.fields {
            writeln!(out, "\t{}_{} {}", v.name, fname, fty).unwrap();
        }
    }
    out.push_str("}\n\n");
}

pub(super) fn emit_struct_item(body: &[Token], out: &mut String) {
    let Some(pos) = body.iter().position(|t| t.is("struct")) else { return };
    let Some(name) = body.get(pos + 1).map(|t| &t.text) else { return };
    let Some(open) = body.iter().position(|t| t.is("{")) else { return };
    let Some(close) = body.iter().rposition(|t| t.is("}")) else { return };
    writeln!(out, "type {name} struct {{").unwrap();
    for f in split_top_tokens(&body[open + 1..close], ",") {
        let f = if f.first().is_some_and(|t| t.is("pub")) { &f[1..] } else { f };
        if let Some(colon) = f.iter().position(|t| t.is(":")) {
            let fname = &f[0].text;
            let fty = go_type(&render_tokens_raw(&f[colon + 1..]));
            writeln!(out, "\t{fname} {fty}").unwrap();
        }
    }
    out.push_str("}\n");
}

pub(super) fn emit_const_item(body: &[Token], out: &mut String) {
    let Some(pos) = body.iter().position(|t| t.is("const")) else { return };
    let Some(name) = body.get(pos + 1).map(|t| &t.text) else { return };
    let Some(colon) = body.iter().position(|t| t.is(":")) else { return };
    let Some(eq) = body.iter().position(|t| t.is("=")) else { return };
    let ty = go_type(&render_tokens_raw(&body[colon + 1..eq]));
    let end = body.len().saturating_sub(usize::from(body.last().is_some_and(|t| t.is(";"))));
    let val = render_tokens_raw(&body[eq + 1..end]);
    writeln!(out, "const {name} {ty} = {val}").unwrap();
}

pub(super) fn emit_fn_item(
    body: &[Token],
    enums: &BTreeMap<String, EnumDef>,
    out: &mut String,
    imports: &mut Imports,
) {
    let is_pub = body.first().is_some_and(|t| t.is("pub"));
    let Some(fn_pos) = body.iter().position(|t| t.is("fn")) else { return };
    let Some(name) = body.get(fn_pos + 1).map(|t| t.text.as_str()) else { return };
    let Some(lparen) = body.iter().position(|t| t.is("(")) else { return };
    let mut depth = 0usize;
    let mut rparen = lparen;
    for (i, t) in body.iter().enumerate().skip(lparen) {
        if t.is("(") {
            depth += 1;
        } else if t.is(")") {
            depth -= 1;
            if depth == 0 {
                rparen = i;
                break;
            }
        }
    }
    let Some(lbrace) = body.iter().enumerate().skip(rparen).find(|(_, t)| t.is("{")).map(|(i, _)| i) else {
        return;
    };
    let Some(rbrace) = body.iter().rposition(|t| t.is("}")) else { return };

    let mut params = Vec::new();
    let mut param_names = Vec::new();
    for p in split_top_tokens(&body[lparen + 1..rparen], ",") {
        if p.is_empty() {
            continue;
        }
        if let Some(colon) = p.iter().position(|t| t.is(":")) {
            let pname = &p[0].text;
            let pty = go_type(&render_tokens_raw(&p[colon + 1..]));
            params.push(format!("{pname} {pty}"));
            param_names.push(pname.clone());
        }
    }
    let ret_ty = body[rparen + 1..lbrace]
        .iter()
        .position(|t| t.is("->"))
        .map(|arrow| go_type(&render_tokens_raw(&body[rparen + 1 + arrow + 1..lbrace])))
        .unwrap_or_default();

    let sig_ret = if ret_ty.is_empty() {
        String::new()
    } else {
        format!(" {ret_ty}")
    };
    let inner = &body[lbrace + 1..rbrace];
    let go_body = translate_fn_body(inner, !ret_ty.is_empty(), enums, imports);

    writeln!(out, "func {name}({}){sig_ret} {{\n{go_body}}}", params.join(", ")).unwrap();
    // If declared `pub fn foo(...)` with lowercase name, also export `Foo(...)` for Go callers!
    if is_pub && name.chars().next().is_some_and(|c| c.is_ascii_lowercase()) {
        let exported = pascal_case(name);
        if exported != name {
            let ret_kw = if ret_ty.is_empty() { "" } else { "return " };
            writeln!(
                out,
                "func {exported}({}){sig_ret} {{\n\t{ret_kw}{name}({})\n}}",
                params.join(", "),
                param_names.join(", ")
            )
            .unwrap();
        }
    }
}

fn translate_fn_body(
    tokens: &[Token],
    has_return: bool,
    enums: &BTreeMap<String, EnumDef>,
    imports: &mut Imports,
) -> String {
    // Split into semicolon-separated statements, with optional trailing tail expression.
    let mut stmts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.saturating_sub(1),
            ";" if depth == 0 => {
                stmts.push((&tokens[start..i], true));
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < tokens.len() {
        stmts.push((&tokens[start..], false));
    }
    let mut out = String::new();
    let empty = BTreeSet::new();
    for (i, (part, ended_semi)) in stmts.iter().enumerate() {
        if part.is_empty() {
            continue;
        }
        let is_last = i + 1 == stmts.len();
        if !ended_semi && is_last && has_return && !part[0].is("return") {
            let expr = translate_expr(part, enums, &empty, imports);
            writeln!(out, "\treturn {expr}").unwrap();
        } else if part[0].is("return") {
            if part.len() == 1 {
                out.push_str("\treturn\n");
            } else {
                let expr = translate_expr(&part[1..], enums, &empty, imports);
                writeln!(out, "\treturn {expr}").unwrap();
            }
        } else if part[0].is("let") {
            let rest = if part.get(1).is_some_and(|t| t.is("mut")) { &part[2..] } else { &part[1..] };
            if let Some(eq) = rest.iter().position(|t| t.is("=")) {
                let name = &rest[0].text;
                let expr = translate_expr(&rest[eq + 1..], enums, &empty, imports);
                if let Some(colon) = rest[..eq].iter().position(|t| t.is(":")) {
                    let gty = go_type(&render_tokens_raw(&rest[colon + 1..eq]));
                    writeln!(out, "\tvar {name} {gty} = {expr}").unwrap();
                } else {
                    writeln!(out, "\t{name} := {expr}").unwrap();
                }
            }
        } else {
            let expr = translate_expr(part, enums, &empty, imports);
            writeln!(out, "\t{expr}").unwrap();
        }
    }
    out
}

pub(super) fn translate_log_macro(
    tokens: &[Token],
    enums: &BTreeMap<String, EnumDef>,
    prefixed: &BTreeSet<String>,
    prefix: &str,
    imports: &mut Imports,
) -> Option<String> {
    if tokens.len() < 4 || !tokens[0].is("log") || !tokens[1].is("!") || !tokens[2].is("(") {
        return None;
    }
    let close = tokens.iter().rposition(|t| t.is(")"))?;
    let args = split_top_tokens(&tokens[3..close], ",");
    let first = args.first()?;
    if first.len() != 1 || first[0].kind != Kind::Literal || !first[0].text.starts_with('"') {
        return None;
    }
    imports.fmt = true;
    let raw_lit = &first[0].text;
    let inner = raw_lit.strip_prefix('"')?.strip_suffix('"')?;
    let mut fmt_str = String::new();
    let mut go_args: Vec<String> = Vec::new();
    let mut extra_idx = 1usize;

    let bytes = inner.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            fmt_str.push_str("%%");
            i += 1;
        } else if bytes[i] == b'{' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                fmt_str.push('{');
                i += 2;
                continue;
            }
            if let Some(rel_close) = inner[i + 1..].find('}') {
                let spec = &inner[i + 1..i + 1 + rel_close];
                let name = spec.split(':').next().unwrap_or("").trim();
                fmt_str.push_str("%v");
                if !name.is_empty() {
                    if prefixed.contains(name) {
                        go_args.push(format!("{prefix}_{name}"));
                    } else {
                        go_args.push(name.to_string());
                    }
                } else if let Some(arg) = args.get(extra_idx) {
                    extra_idx += 1;
                    go_args.push(translate_expr_prefixed(arg, enums, prefixed, prefix, imports));
                }
                i = i + 1 + rel_close + 1;
                continue;
            }
            fmt_str.push('{');
            i += 1;
        } else if bytes[i] == b'}' && i + 1 < bytes.len() && bytes[i + 1] == b'}' {
            fmt_str.push('}');
            i += 2;
        } else {
            fmt_str.push(bytes[i] as char);
            i += 1;
        }
    }
    while extra_idx < args.len() {
        go_args.push(translate_expr_prefixed(args[extra_idx], enums, prefixed, prefix, imports));
        extra_idx += 1;
    }

    if go_args.is_empty() {
        Some(format!("fmt.Println(\"{fmt_str}\")"))
    } else {
        Some(format!("fmt.Printf(\"{fmt_str}\\n\", {})", go_args.join(", ")))
    }
}

pub(super) fn translate_rust_stmt(
    tokens: &[Token],
    enums: &BTreeMap<String, EnumDef>,
    prefixed: &BTreeSet<String>,
    prefix: &str,
    imports: &mut Imports,
) -> Option<String> {
    if tokens.is_empty() {
        return None;
    }
    let end = tokens.len().saturating_sub(usize::from(tokens.last().is_some_and(|t| t.is(";"))));
    let slice = &tokens[..end];
    if slice.is_empty() {
        return None;
    }
    // Erase standalone `assert!(...)` or `debug_assert!(...)` if any slipped into native?
    // Keep non-aux `assert!` as panic check, erase `announce(...)`.
    if slice[0].is("announce") {
        return None;
    }
    // Handle `x += 1` / `x -= 1` / `x = expr` / `*guard = expr`
    let code = translate_expr_prefixed(slice, enums, prefixed, prefix, imports);
    Some(code)
}

pub(super) fn translate_expr(
    tokens: &[Token],
    enums: &BTreeMap<String, EnumDef>,
    prefixed: &BTreeSet<String>,
    imports: &mut Imports,
) -> String {
    translate_expr_prefixed(tokens, enums, prefixed, "", imports)
}

#[allow(clippy::only_used_in_recursion)]
pub(super) fn translate_expr_prefixed(
    tokens: &[Token],
    enums: &BTreeMap<String, EnumDef>,
    prefixed: &BTreeSet<String>,
    prefix: &str,
    imports: &mut Imports,
) -> String {
    // Handle Rust casts (`expr as T`), `.wrapping_add(v)`, `.wrapping_sub(v)`,
    // `Enum::Variant { ... }`, `Enum::Variant(...)`, and prefixed params/variants.
    let mut out = String::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];

        // 1. `Enum::Variant { field: val, .. }` or `Enum::Variant(args...)` or `Enum::Variant`
        if t.is_ident() && tokens.get(i + 1).is_some_and(|n| n.is("::")) && tokens.get(i + 2).is_some_and(|n| n.is_ident()) {
            let ename = &t.text;
            let vname = &tokens[i + 2].text;
            if let Some(def) = enums.get(ename) {
                if let Some(variant) = def.variants.iter().find(|v| v.name == *vname) {
                    if tokens.get(i + 3).is_some_and(|n| n.is("{")) {
                        if let Some(close) = find_matching(tokens, i + 3, "{", "}") {
                            let inner = &tokens[i + 4..close];
                            let mut fields = vec![format!("__tag: {ename}_{vname}_tag")];
                            for part in split_top_tokens(inner, ",") {
                                if part.is_empty() {
                                    continue;
                                }
                                if part.len() == 1 && part[0].is_ident() {
                                    let f = &part[0].text;
                                    let v = if !prefix.is_empty() && prefixed.contains(f) {
                                        format!("{prefix}_{f}")
                                    } else {
                                        f.clone()
                                    };
                                    fields.push(format!("{vname}_{f}: {v}"));
                                } else if let Some(colon) = part.iter().position(|tk| tk.is(":")) {
                                    let f = &part[0].text;
                                    let v = translate_expr_prefixed(&part[colon + 1..], enums, prefixed, prefix, imports);
                                    fields.push(format!("{vname}_{f}: {v}"));
                                }
                            }
                            out.push_str(&format!("{ename}{{{}}}", fields.join(", ")));
                            i = close + 1;
                            continue;
                        }
                    } else if tokens.get(i + 3).is_some_and(|n| n.is("(")) {
                        if let Some(close) = find_matching(tokens, i + 3, "(", ")") {
                            let inner = &tokens[i + 4..close];
                            let mut fields = vec![format!("__tag: {ename}_{vname}_tag")];
                            for (idx, part) in split_top_tokens(inner, ",").iter().enumerate() {
                                if let Some((fkey, _)) = variant.fields.get(idx) {
                                    let v = translate_expr_prefixed(part, enums, prefixed, prefix, imports);
                                    fields.push(format!("{vname}_{fkey}: {v}"));
                                }
                            }
                            out.push_str(&format!("{ename}{{{}}}", fields.join(", ")));
                            i = close + 1;
                            continue;
                        }
                    } else {
                        out.push_str(&format!("{ename}{{__tag: {ename}_{vname}_tag}}"));
                        i += 3;
                        continue;
                    }
                }
            }
        }

        // 2. `.wrapping_add(x)` / `.wrapping_sub(x)` / `.wrapping_mul(x)`
        if t.is(".")
            && tokens.get(i + 1).is_some_and(|n| matches!(n.text.as_str(), "wrapping_add" | "wrapping_sub" | "wrapping_mul"))
            && tokens.get(i + 2).is_some_and(|n| n.is("("))
        {
            if let Some(close) = find_matching(tokens, i + 2, "(", ")") {
                let op = match tokens[i + 1].text.as_str() {
                    "wrapping_add" => "+",
                    "wrapping_sub" => "-",
                    _ => "*",
                };
                let rhs = translate_expr_prefixed(&tokens[i + 3..close], enums, prefixed, prefix, imports);
                out.push_str(&format!(" {op} ({rhs})"));
                i = close + 1;
                continue;
            }
        }

        // 3. `.is_ok()` / `.is_err()` after CAS (in Go, CompareAndSwap returns bool directly)
        if t.is(".")
            && tokens.get(i + 1).is_some_and(|n| matches!(n.text.as_str(), "is_ok" | "is_err"))
            && tokens.get(i + 2).is_some_and(|n| n.is("("))
            && tokens.get(i + 3).is_some_and(|n| n.is(")"))
        {
            if tokens[i + 1].text == "is_err" {
                out = format!("!({out})");
            }
            i += 4;
            continue;
        }

        // 4. `as TYPE` cast on the immediately preceding atom/parenthesized expr
        if t.is("as") && tokens.get(i + 1).is_some_and(|n| n.is_ident()) {
            let gty = go_type(&tokens[i + 1].text);
            out = wrap_last_atom_with_cast(&out, &gty);
            i += 2;
            continue;
        }

        // 5. Numeric literal suffixes like `0u64`, `1usize`, `2u8` -> strip Rust suffix
        if t.kind == Kind::Literal && t.text.chars().next().is_some_and(|c| c.is_ascii_digit()) {
            let cleaned = strip_rust_int_suffix(&t.text);
            push_spaced(&mut out, cleaned);
            i += 1;
            continue;
        }

        // 6. Prefixed param/variant ident
        if t.kind == Kind::Ident && !prefix.is_empty() && prefixed.contains(&t.text) {
            // Don't prefix if preceded by `.` (field access)
            let after_dot = i > 0 && tokens[i - 1].is(".");
            if after_dot {
                push_spaced(&mut out, &t.text);
            } else {
                push_spaced(&mut out, &format!("{prefix}_{}", t.text));
            }
            i += 1;
            continue;
        }

        push_spaced(&mut out, &t.text);
        i += 1;
    }
    out.trim().to_string()
}

fn find_matching(tokens: &[Token], open_idx: usize, open: &str, close: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (i, t) in tokens.iter().enumerate().skip(open_idx) {
        if t.is(open) {
            depth += 1;
        } else if t.is(close) {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

fn strip_rust_int_suffix(lit: &str) -> &str {
    for suffix in ["usize", "isize", "u128", "i128", "u64", "i64", "u32", "i32", "u16", "i16", "u8", "i8"] {
        if let Some(stem) = lit.strip_suffix(suffix) {
            if !stem.is_empty() && stem.chars().next().is_some_and(|c| c.is_ascii_digit()) {
                return stem.trim_end_matches('_');
            }
        }
    }
    lit
}

fn wrap_last_atom_with_cast(s: &str, gty: &str) -> String {
    let trimmed = s.trim_end();
    if trimmed.ends_with(')') {
        let mut depth = 0usize;
        let bytes = trimmed.as_bytes();
        let mut idx = bytes.len();
        while idx > 0 {
            idx -= 1;
            if bytes[idx] == b')' {
                depth += 1;
            } else if bytes[idx] == b'(' {
                depth -= 1;
                if depth == 0 {
                    // Check if preceded by a function/ident name like `foo(...)`
                    let mut start = idx;
                    while start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_' || bytes[start - 1] == b'.') {
                        start -= 1;
                    }
                    return format!("{}{gty}({})", &trimmed[..start], &trimmed[start..]);
                }
            }
        }
    }
    // Otherwise wrap the last identifier/number token.
    let bytes = trimmed.as_bytes();
    let mut start = bytes.len();
    while start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_' || bytes[start - 1] == b'.') {
        start -= 1;
    }
    format!("{}{gty}({})", &trimmed[..start], &trimmed[start..])
}

fn push_spaced(out: &mut String, tok: &str) {
    if out.is_empty() {
        out.push_str(tok);
        return;
    }
    let last = out.as_bytes()[out.len() - 1];
    let first = tok.as_bytes()[0];
    let no_space = matches!(last, b'(' | b'[' | b'.' | b'!' | b'&' | b'*')
        || matches!(first, b')' | b']' | b',' | b';' | b'.' | b'(' | b'[');
    if !no_space && last != b' ' {
        out.push(' ');
    }
    out.push_str(tok);
}
