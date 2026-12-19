use std::fmt::Write;

use crate::ast::*;
use crate::lexer::{render, Token};
use crate::sema::Symbols;

pub const LINT_ALLOWS: &str = "#![allow(unused, non_snake_case, non_camel_case_types, non_upper_case_globals, \
unreachable_code, unreachable_patterns, dead_code, unused_must_use, clippy::all)]\n";

const DERIVES: &str = "Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord";

pub fn rust_items(program: &Program, mode: Only) -> String {
    let mut out = format!("pub const MODEL: bool = {};\n\n", mode == Only::Model);
    let all_tokens: Vec<&Token> = program.rust_items.iter().flat_map(|i| i.body.iter()).collect();
    for item in &program.rust_items {
        if item.only.is_some_and(|only| only != mode) {
            continue;
        }
        let has_derive = item.attrs.iter().any(|t| t.is("derive"));
        let is_data = matches!(item.keyword.as_str(), "struct" | "enum");
        if is_data && !has_derive {
            let extra = if item.keyword == "struct" { ", Default" } else { "" };
            writeln!(out, "#[derive({DERIVES}{extra})]").unwrap();
        }
        if !item.attrs.is_empty() {
            writeln!(out, "{}", render(&item.attrs)).unwrap();
        }
        writeln!(out, "{}\n", render(&item.body)).unwrap();
        if item.keyword == "enum" && !has_derive {
            if let Some(name) = &item.name {
                let manual = all_tokens.windows(4).any(|w| {
                    w[0].is("Default") && w[1].is("for") && w[2].text == *name && (w[3].is("{") || w[3].is("<"))
                });
                if !manual {
                    if let Some(default) = enum_default(name, &item.body) {
                        writeln!(out, "impl Default for {name} {{ fn default() -> Self {{ {default} }} }}\n").unwrap();
                    }
                }
            }
        }
    }
    if !program.rust_items.iter().any(|i| i.name.as_deref() == Some("Msg")) {
        out.push_str("pub type Msg = ();\n");
    }
    out
}

fn enum_default(name: &str, body: &[Token]) -> Option<String> {
    let open = body.iter().position(|t| t.is("{"))?;
    if body[..open].iter().any(|t| t.is("<")) {
        return None;
    }
    let mut at = open + 1;
    while body.get(at).is_some_and(|t| t.is("#")) {
        at += 1;
        let mut depth = 0;
        while let Some(t) = body.get(at) {
            at += 1;
            if t.is("[") {
                depth += 1;
            } else if t.is("]") {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
        }
    }
    let variant = body.get(at)?.text.clone();
    let shape = body.get(at + 1)?;
    let fields = |close: &str| -> Vec<&[Token]> {
        let mut parts = Vec::new();
        let mut depth = 0;
        let mut start = at + 2;
        let mut i = at + 2;
        while let Some(t) = body.get(i) {
            match t.text.as_str() {
                "(" | "[" | "{" | "<" => depth += 1,
                ")" | "]" | "}" | ">" if depth > 0 => depth -= 1,
                ">>" if depth > 1 => depth -= 2,
                "," if depth == 0 => {
                    parts.push(&body[start..i]);
                    start = i + 1;
                }
                c if c == close && depth == 0 => {
                    if start < i {
                        parts.push(&body[start..i]);
                    }
                    break;
                }
                _ => {}
            }
            i += 1;
        }
        parts
    };
    Some(if shape.is("(") {
        let n = fields(")").len();
        format!("{name}::{variant}({})", vec!["Default::default()"; n].join(", "))
    } else if shape.is("{") {
        let names: Vec<String> = fields("}").iter().filter_map(|f| f.first().map(|t| t.text.clone())).collect();
        let inits: Vec<String> = names.iter().map(|n| format!("{n}: Default::default()")).collect();
        format!("{name}::{variant} {{ {} }}", inits.join(", "))
    } else {
        format!("{name}::{variant}")
    })
}

pub fn instance_count(proc: &Proc) -> String {
    match &proc.index {
        Some((_, lo, hi)) => format!("(({}) as usize - ({}) as usize)", render(hi), render(lo)),
        None => "1".into(),
    }
}

pub fn pid_module(program: &Program) -> String {
    let mut out = String::from("pub mod pid {\n    use super::*;\n");
    let mut base = String::from("0");
    for proc in &program.procs {
        let n = &proc.name;
        writeln!(out, "    pub fn count_{n}() -> usize {{ {} }}", instance_count(proc)).unwrap();
        writeln!(out, "    pub fn base_{n}() -> usize {{ {base} }}").unwrap();
        match &proc.index {
            Some((_, lo, _)) => writeln!(
                out,
                "    pub fn {n}(i: usize) -> usize {{ let k = i - (({lo}) as usize); assert!(k < count_{n}(), \"no such {n}\"); base_{n}() + k }}",
                lo = render(lo)
            )
            .unwrap(),
            None => writeln!(out, "    pub fn {n}() -> usize {{ base_{n}() }}").unwrap(),
        }
        base = format!("base_{n}() + count_{n}()");
    }
    writeln!(out, "    pub fn total() -> usize {{ {base} }}").unwrap();
    out.push_str("}\n");
    out
}

pub fn index_start(proc: &Proc) -> String {
    match &proc.index {
        Some((_, lo, _)) => format!("({}) as usize", render(lo)),
        None => "0".into(),
    }
}

pub fn is_copy_prim(ty: &str) -> bool {
    crate::parser::ATOMIC_PRIMS.contains(&ty)
}

/// Binds every global and process set by name, for invariants, properties and refinement maps.
pub fn state_view(program: &Program, symbols: &Symbols, state: &str) -> String {
    let mut out = String::new();
    for (name, (_, is_array)) in &symbols.atomics {
        if *is_array {
            writeln!(out, "let {name} = &{state}.g.{name};").unwrap();
        } else {
            writeln!(out, "let {name} = {state}.g.{name};").unwrap();
        }
    }
    for name in symbols.mutexes.keys() {
        writeln!(out, "let {name} = &{state}.g.{name};").unwrap();
    }
    for (name, ty) in &symbols.ghosts {
        if is_copy_prim(ty) {
            writeln!(out, "let {name} = {state}.g.{name};").unwrap();
        } else {
            writeln!(out, "let {name} = &{state}.g.{name};").unwrap();
        }
    }
    for proc in &program.procs {
        writeln!(out, "let {0} = &{state}.{0};", proc.name).unwrap();
    }
    writeln!(out, "let mailbox = &{state}.net.boxes;").unwrap();
    out
}
