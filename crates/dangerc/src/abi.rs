//! `danger emit --abi cpp|rust`: everything that code outside Danger must agree with the program
//! on, in one stamped file. That is each `codes` family (as constants, an `enum class`, `_known`
//! and `_name`), each integer `const` and `param` with its value worked out, each constant that a
//! `shape` gives another value in production (in a `model` and a `prod` namespace), the names of
//! the processes and of the functions `emit --functions` writes, and the layout of each `record`.
//!
//! A constant that this file cannot work out is named in a comment, so that a reader sees it is
//! missing and nobody copies it by hand without knowing.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::{Only, Program};
use crate::lexer::{render, Kind, Token};

/// A `const` or `param` of the program.
struct Constant {
    name: String,
    ty: String,
    expr: Vec<Token>,
}

/// What the file says of a constant.
enum Value {
    Int(u64),
    Bool(bool),
    /// The constant's type and expression, which this file does not evaluate.
    Unknown,
}

struct Abi {
    constants: Vec<(Constant, Value)>,
    /// Each constant whose production value differs, with its model and production values.
    shaped: Vec<(String, String, u64, u64)>,
    procs: Vec<String>,
    functions: Vec<String>,
}

/// The names that `codes` and `record` declarations add as Rust items: the file writes those
/// with the family, not again among the constants.
fn generated(program: &Program) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut text = String::new();
    for c in &program.codes {
        text.push_str(&c.rust_items());
    }
    for r in &program.records {
        text.push_str(&r.rust_items());
    }
    for n in &program.names {
        text.push_str(&n.rust_items());
    }
    let tokens = crate::lexer::lex(&text).unwrap_or_default();
    let named = |word: &str| -> BTreeSet<String> {
        tokens.windows(2).filter(|w| w[0].is(word) && w[1].is_ident()).map(|w| w[1].text.clone()).collect()
    };
    (named("const"), named("fn"))
}

/// `const NAME: T = EXPR;` of one item, wherever its `pub` stands.
fn constant(body: &[Token]) -> Option<Constant> {
    let at = body.iter().position(|t| t.is("const"))?;
    let name = body.get(at + 1).filter(|t| t.is_ident())?.text.clone();
    if !body.get(at + 2)?.is(":") {
        return None;
    }
    let eq = (at + 3..body.len()).find(|&k| body[k].is("="))?;
    let end = (eq..body.len()).rev().find(|&k| body[k].is(";")).unwrap_or(body.len());
    Some(Constant { name, ty: render(&body[at + 3..eq]), expr: body[eq + 1..end].to_vec() })
}

fn token(kind: Kind, text: &str) -> Token {
    Token { kind, text: text.into(), line: 0 }
}

fn collect(program: &Program, prod: Option<&[Token]>) -> crate::diag::Result<Abi> {
    let (consts, fns) = generated(program);
    let mut found: Vec<Constant> = Vec::new();
    let mut all_consts: Vec<Constant> = Vec::new();
    for p in &program.params {
        let c = Constant { name: p.name.clone(), ty: render(&p.ty), expr: p.value.clone() };
        all_consts.push(Constant { name: c.name.clone(), ty: c.ty.clone(), expr: c.expr.clone() });
        found.push(c);
    }
    let mut functions = Vec::new();
    for item in &program.rust_items {
        if item.only == Some(Only::Model) {
            continue;
        }
        match item.keyword.as_str() {
            "const" => {
                // Danger's own (`__DG_HOSTED`): no part of the program's ABI, and a name that C and C++ reserve.
                if let Some(c) = constant(&item.body).filter(|c| !c.name.starts_with("__")) {
                    if !consts.contains(&c.name) {
                        all_consts.push(Constant { name: c.name.clone(), ty: c.ty.clone(), expr: c.expr.clone() });
                        found.push(c);
                    } else {
                        all_consts.push(c);
                    }
                }
            }
            "fn" if !item.inlined => {
                if let Some(name) = item.name.as_ref().filter(|n| !fns.contains(*n)) {
                    functions.push(name.clone());
                }
            }
            _ => {}
        }
    }
    // All constants (including generated `codes`/`names`/`record` constants) as one stream for evaluation.
    let mut tokens = Vec::new();
    for c in &all_consts {
        tokens.push(token(Kind::Ident, "const"));
        tokens.push(token(Kind::Ident, &c.name));
        tokens.push(token(Kind::Punct, ":"));
        tokens.extend(crate::lexer::lex(&c.ty).unwrap_or_default());
        tokens.push(token(Kind::Punct, "="));
        tokens.extend(c.expr.iter().cloned());
        tokens.push(token(Kind::Punct, ";"));
    }
    let values = crate::lint::values(&crate::lint::consts(&tokens), &BTreeMap::new());
    let shapes = crate::lint::shapes(program, &tokens, prod)?;
    let by_shape: BTreeMap<&str, (u64, u64)> = shapes.iter().map(|s| (s.name.as_str(), (s.model, s.prod))).collect();
    let mut constants = Vec::new();
    let mut shaped = Vec::new();
    for c in found {
        let value = match (values.get(&c.name), render(&c.expr).as_str()) {
            (_, "true") if c.ty == "bool" => Value::Bool(true),
            (_, "false") if c.ty == "bool" => Value::Bool(false),
            (Some(&v), _) if int_type(&c.ty).is_some() => Value::Int(v),
            _ => Value::Unknown,
        };
        if let (Some(&(model, prod)), Value::Int(_)) = (by_shape.get(c.name.as_str()), &value) {
            shaped.push((c.name.clone(), c.ty.clone(), model, prod));
            continue;
        }
        constants.push((c, value));
    }
    Ok(Abi { constants, shaped, procs: program.procs.iter().map(|p| p.name.clone()).collect(), functions })
}

/// The C++ type of a Rust integer type that the evaluator can hold.
fn int_type(ty: &str) -> Option<&'static str> {
    Some(match ty {
        "u8" => "std::uint8_t",
        "u16" => "std::uint16_t",
        "u32" => "std::uint32_t",
        "u64" => "std::uint64_t",
        "usize" => "std::size_t",
        _ => return None,
    })
}

fn names(list: &[String]) -> String {
    list.iter().map(|n| format!("\"{n}\"")).collect::<Vec<_>>().join(", ")
}

fn camel(name: &str) -> String {
    let mut chars = name.chars();
    chars.next().map(|c| c.to_ascii_uppercase().to_string() + chars.as_str()).unwrap_or_default()
}

fn synthesize_codes(
    constants: &[(Constant, Value)],
    existing: &[crate::codes::Codes],
    prefixes: &[String],
) -> crate::diag::Result<(Vec<crate::codes::Codes>, BTreeSet<String>)> {
    let mut extra: Vec<crate::codes::Codes> = Vec::new();
    let mut consumed: BTreeSet<String> = BTreeSet::new();
    for raw in prefixes {
        let stem = raw.trim_end_matches('_');
        if stem.is_empty() || !stem.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            return Err(crate::diag::Error::at(0, format!("--enum {raw}: prefix must be a non-empty identifier")));
        }
        let upper = format!("{}_", stem.to_ascii_uppercase());
        let lower_prefix = stem.to_ascii_lowercase();
        let family_name = camel(&lower_prefix);
        if existing.iter().chain(&extra).any(|c| c.prefix().eq_ignore_ascii_case(&lower_prefix)) {
            return Err(crate::diag::Error::at(0, format!("--enum {raw}: a family with prefix `{lower_prefix}` already exists")));
        }
        let mut entries: Vec<(String, u64)> = Vec::new();
        let mut matched_types: BTreeSet<&str> = BTreeSet::new();
        let mut seen_values: BTreeMap<u64, String> = BTreeMap::new();
        for (c, value) in constants {
            let Value::Int(v) = value else { continue };
            let Some(suffix) = c.name.strip_prefix(&upper).filter(|s| !s.is_empty()) else { continue };
            if let Some(prev) = seen_values.insert(*v, c.name.clone()) {
                return Err(crate::diag::Error::at(0, format!("--enum {raw}: `{prev}` and `{}` share value {v}", c.name)));
            }
            matched_types.insert(c.ty.as_str());
            entries.push((suffix.to_owned(), *v));
            consumed.insert(c.name.clone());
        }
        if entries.is_empty() {
            return Err(crate::diag::Error::at(0, format!("--enum {raw}: no integer constants start with `{upper}`")));
        }
        let ty = match matched_types.iter().copied().collect::<Vec<_>>().as_slice() {
            [single @ ("u8" | "u16" | "u32" | "u64")] => (*single).to_owned(),
            _ => "u64".to_owned(),
        };
        let max_val = match ty.as_str() {
            "u8" => u8::MAX as u64,
            "u16" => u16::MAX as u64,
            "u32" => u32::MAX as u64,
            _ => u64::MAX,
        };
        if let Some((suffix, v)) = entries.iter().find(|(_, v)| *v > max_val) {
            return Err(crate::diag::Error::at(0, format!("--enum {raw}: `{upper}{suffix}` ({v}) does not fit in {ty}")));
        }
        extra.push(crate::codes::Codes { name: family_name, ty, entries, line: 0 });
    }
    Ok((extra, consumed))
}

/// The C++ header of `danger emit --abi cpp`.
pub fn cpp(program: &Program, prod: Option<&[Token]>, source: &str, namespace: &str, stem: &str, enum_prefixes: &[String]) -> crate::diag::Result<String> {
    let (entries, posts) = crate::hosted::cpp(program, stem);
    let abi = collect(program, prod)?;
    let (extra_codes, consumed) = synthesize_codes(&abi.constants, &program.codes, enum_prefixes)?;
    let all_codes: Vec<crate::codes::Codes> = program.codes.iter().chain(&extra_codes).cloned().collect();
    let mut out = format!(
        "// Generated by `danger emit --abi cpp` from {source}. Do not edit: change the program there.\n#pragma once\n#include <array>\n#include <cstddef>\n#include <cstdint>\n#include <cstring>\n#include <optional>\n#include <stdexcept>\n#include <string_view>\n#include <vector>\n\n{}{entries}namespace {namespace} {{\n\n",
        crate::records::CPP_CHECK
    );
    let records: BTreeSet<&str> = program.records.iter().map(|r| r.name.as_str()).collect();
    for c in &all_codes {
        let name = camel(&c.name);
        if records.contains(name.as_str()) {
            return Err(crate::diag::Error::at(c.line, format!("`codes {}` and a `record` would both be the C++ type `{name}`", c.name)));
        }
        let ty = int_type(&c.ty).unwrap_or("std::uint64_t");
        let members: String = c.entries.iter().map(|(n, v)| format!("{n} = {v}, ")).collect();
        writeln!(out, "// codes {} as an enum: static_cast<{ty}>({name}::X) is the constant {}_X.", c.name, c.prefix().to_uppercase()).unwrap();
        writeln!(out, "enum class {name} : {ty} {{ {members}}};").unwrap();
    }
    out.push_str(&crate::records::cpp_body(&program.records, &all_codes));
    for n in &program.names {
        let ty = int_type(&n.ty).unwrap_or("std::uint64_t");
        writeln!(out, "// names {}: {}_X is the index of a name, {}_COUNT their number.", n.name, n.prefix, n.prefix).unwrap();
        for (k, (_, suffix)) in n.entries.iter().enumerate() {
            writeln!(out, "constexpr {ty} {}_{suffix} = {k};", n.prefix).unwrap();
        }
        writeln!(out, "constexpr {ty} {}_COUNT = {};", n.prefix, n.entries.len()).unwrap();
        writeln!(out, "inline constexpr std::array<std::string_view, {}> {} = {{{}}};\n", n.entries.len(), n.name, n.literals()).unwrap();
    }
    out.push_str("// The constants and params of the program.\n");
    for (c, value) in &abi.constants {
        if consumed.contains(&c.name) {
            continue;
        }
        match value {
            Value::Int(v) => writeln!(out, "constexpr {} {} = UINT64_C({v});", int_type(&c.ty).unwrap(), c.name).unwrap(),
            Value::Bool(b) => writeln!(out, "constexpr bool {} = {b};", c.name).unwrap(),
            Value::Unknown => writeln!(out, "// {}: {} = {} is no integer this header can work out, so it is not written", c.name, c.ty, render(&c.expr)).unwrap(),
        }
    }
    if !abi.shaped.is_empty() {
        out.push_str("\n// The constants that the shape changes: `model` holds the values the checker ran, `prod` the production ones.\n");
        for (space, pick) in [("model", 0), ("prod", 1)] {
            writeln!(out, "namespace {space} {{").unwrap();
            for (name, ty, model, prod) in &abi.shaped {
                writeln!(out, "constexpr {} {name} = UINT64_C({});", int_type(ty).unwrap(), if pick == 0 { model } else { prod }).unwrap();
            }
            writeln!(out, "}} // namespace {space}").unwrap();
        }
    }
    writeln!(out, "\n// The processes of the program, and the functions `danger emit --functions` writes.").unwrap();
    writeln!(out, "inline constexpr std::array<std::string_view, {}> procs = {{{}}};", abi.procs.len(), names(&abi.procs)).unwrap();
    writeln!(out, "inline constexpr std::array<std::string_view, {}> functions = {{{}}};", abi.functions.len(), names(&abi.functions)).unwrap();
    out.push_str(&posts);
    writeln!(out, "\n}} // namespace {namespace}").unwrap();
    Ok(out)
}

/// The Rust file of `danger emit --abi rust`.
pub fn rust(program: &Program, prod: Option<&[Token]>, source: &str, enum_prefixes: &[String]) -> crate::diag::Result<String> {
    let abi = collect(program, prod)?;
    let (extra_codes, consumed) = synthesize_codes(&abi.constants, &program.codes, enum_prefixes)?;
    let all_codes: Vec<crate::codes::Codes> = program.codes.iter().chain(&extra_codes).cloned().collect();
    let mut out = format!("// Generated by `danger emit --abi rust` from {source}. Do not edit: change the program there.\n\n");
    out.push_str(&crate::records::rust_body(&program.records, &all_codes));
    for n in &program.names {
        writeln!(out, "// names {}", n.name).unwrap();
        out.push_str(&n.rust_items());
        writeln!(out, "pub const {}: [&str; {}] = [{}];\n", n.name.to_uppercase(), n.entries.len(), n.literals()).unwrap();
    }
    out.push_str("// The constants and params of the program.\n");
    for (c, value) in &abi.constants {
        if consumed.contains(&c.name) {
            continue;
        }
        match value {
            Value::Int(v) => writeln!(out, "pub const {}: {} = {v};", c.name, c.ty).unwrap(),
            Value::Bool(b) => writeln!(out, "pub const {}: bool = {b};", c.name).unwrap(),
            Value::Unknown => writeln!(out, "// {}: {} = {} is no integer this file can work out, so it is not written", c.name, c.ty, render(&c.expr)).unwrap(),
        }
    }
    if !abi.shaped.is_empty() {
        out.push_str("\n// The constants that the shape changes: `model` holds the values the checker ran, `prod` the production ones.\n");
        for (space, pick) in [("model", 0), ("prod", 1)] {
            writeln!(out, "pub mod {space} {{").unwrap();
            for (name, ty, model, prod) in &abi.shaped {
                writeln!(out, "    pub const {name}: {ty} = {};", if pick == 0 { model } else { prod }).unwrap();
            }
            writeln!(out, "}}").unwrap();
        }
    }
    writeln!(out, "\n// The processes of the program, and the functions `danger emit --functions` writes.").unwrap();
    writeln!(out, "pub const PROCS: [&str; {}] = [{}];", abi.procs.len(), names(&abi.procs)).unwrap();
    writeln!(out, "pub const FUNCTIONS: [&str; {}] = [{}];", abi.functions.len(), names(&abi.functions)).unwrap();
    Ok(out)
}
