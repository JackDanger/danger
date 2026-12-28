use std::fmt::Write;

use crate::ast::*;
use crate::lexer::{render, Token};
use crate::sema::Symbols;

pub const LINT_ALLOWS: &str = "#![allow(unused, non_snake_case, non_camel_case_types, non_upper_case_globals, \
unreachable_code, unreachable_patterns, dead_code, unused_must_use, private_interfaces, irrefutable_let_patterns, \
clippy::all)]\n";

const DERIVES: &str = "Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord";

pub fn rust_items(program: &Program, mode: Only) -> String {
    let mut out = format!("pub const MODEL: bool = {};\n\n", mode == Only::Model);
    for p in &program.params {
        writeln!(
            out,
            "pub const {}: {} = {};",
            p.name,
            render(&p.ty),
            render(&p.value)
        )
        .unwrap();
    }
    for v in &program.variants {
        writeln!(
            out,
            "pub const {0}: bool = cfg!(feature = \"{0}\");",
            v.name
        )
        .unwrap();
    }
    out.push('\n');
    let all_tokens: Vec<&Token> = program
        .rust_items
        .iter()
        .flat_map(|i| i.body.iter())
        .collect();
    for item in &program.rust_items {
        if item.inlined || item.only.is_some_and(|only| only != mode) {
            continue;
        }
        let mut attrs = item.attrs.clone();
        let mut default_impl = String::new();
        if matches!(item.keyword.as_str(), "struct" | "enum") {
            let mut derived = take_derives(&mut attrs);
            for d in DERIVES.split(", ") {
                if !derived.iter().any(|x| x == d) {
                    derived.push(d.to_string());
                }
            }
            let manual_default = item.name.as_ref().is_some_and(|name| {
                all_tokens.windows(4).any(|w| {
                    w[0].is("Default")
                        && w[1].is("for")
                        && w[2].text == *name
                        && (w[3].is("{") || w[3].is("<"))
                })
            });
            if item.keyword == "struct"
                && !manual_default
                && !derived.iter().any(|d| d == "Default")
            {
                derived.push("Default".into());
            }
            writeln!(out, "#[derive({})]", derived.join(", ")).unwrap();
            if item.keyword == "enum" && !manual_default && !derived.iter().any(|d| d == "Default")
            {
                if let Some(default) = item
                    .name
                    .as_ref()
                    .and_then(|name| enum_default(name, &item.body))
                {
                    default_impl = format!(
                        "impl Default for {} {{ fn default() -> Self {{ {default} }} }}\n",
                        item.name.as_ref().unwrap()
                    );
                }
            }
        }
        if !attrs.is_empty() {
            writeln!(out, "{}", render(&attrs)).unwrap();
        }
        if let Some(source) = &item.module_source {
            // Replace only the semicolon after `mod name`. Leave Rust
            // syntax, literals, macros and inner doc comments untouched.
            let declaration = render(&item.body[..item.body.len() - 1]);
            writeln!(out, "{declaration} {{\n{source}\n}}").unwrap();
        } else {
            writeln!(out, "{}\n{default_impl}", render(&item.body)).unwrap();
        }
    }
    out
}

/// Removes every `#[derive(..)]` from `attrs` and returns what they listed.
fn take_derives(attrs: &mut Tokens) -> Vec<String> {
    let mut derived = Vec::new();
    let mut kept = Vec::new();
    let mut i = 0;
    while i < attrs.len() {
        let is_derive = attrs[i].is("#")
            && attrs.get(i + 1).is_some_and(|t| t.is("["))
            && attrs.get(i + 2).is_some_and(|t| t.is("derive"));
        let end = (i + 1..attrs.len())
            .find(|&j| attrs[j].is("#"))
            .unwrap_or(attrs.len());
        if is_derive {
            derived.extend(
                attrs[i..end]
                    .iter()
                    .skip(4)
                    .filter(|t| t.is_ident())
                    .map(|t| t.text.clone()),
            );
        } else {
            kept.extend_from_slice(&attrs[i..end]);
        }
        i = end;
    }
    *attrs = kept;
    derived
}

/// One enum that carries every mailbox's message type, so the network holds them all; a send is
/// type-checked by `__addressed`, which takes a `Pid<M>` and an `M`.
pub fn envelope(program: &Program, symbols: &Symbols) -> String {
    let types = &symbols.message_types;
    let variants: Vec<String> = types
        .iter()
        .enumerate()
        .map(|(k, t)| format!("__{k}({t})"))
        .collect();
    let mut out = format!(
        "#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]\npub enum __Message {{ {} }}\n\n",
        variants.join(", ")
    );
    let scrutinee = if types.is_empty() { "*self" } else { "self" };
    let debug: String = (0..types.len())
        .map(|k| format!("__Message::__{k}(m) => write!(f, \"{{:?}}\", m), "))
        .collect();
    writeln!(
        out,
        "impl std::fmt::Debug for __Message {{\n    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {{ match {scrutinee} {{ {debug} }} }}\n}}\n"
    )
    .unwrap();
    let linear: String = types
        .iter()
        .enumerate()
        .map(|(k, t)| {
            format!(
                "__Message::__{k}(_) => {}, ",
                !crate::sema::is_droppable(program, t)
            )
        })
        .collect();
    writeln!(out, "impl __Message {{\n    pub fn is_linear(&self) -> bool {{ match {scrutinee} {{ {linear} }} }}\n}}\n").unwrap();
    out.push_str("pub trait __Envelope: Sized {\n    fn wrap(self) -> __Message;\n    fn peek(m: &__Message) -> &Self;\n    fn unwrap(m: __Message) -> Self;\n}\n\n");
    for (k, t) in types.iter().enumerate() {
        let others = if types.len() > 1 {
            "_ => unreachable!(\"a message of another type\"),"
        } else {
            ""
        };
        writeln!(
            out,
            "impl __Envelope for {t} {{\n    fn wrap(self) -> __Message {{ __Message::__{k}(self) }}\n    fn peek(m: &__Message) -> &Self {{ match m {{ __Message::__{k}(x) => x, {others} }} }}\n    fn unwrap(m: __Message) -> Self {{ match m {{ __Message::__{k}(x) => x, {others} }} }}\n}}\n"
        )
        .unwrap();
    }
    out.push_str("fn __addressed<M: __Envelope>(to: danger_rt::Pid<M>, message: M) -> (usize, __Message) { (to.index(), message.wrap()) }\n\n");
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
        format!(
            "{name}::{variant}({})",
            vec!["Default::default()"; n].join(", ")
        )
    } else if shape.is("{") {
        let names: Vec<String> = fields("}")
            .iter()
            .filter_map(|f| f.first().map(|t| t.text.clone()))
            .collect();
        let inits: Vec<String> = names
            .iter()
            .map(|n| format!("{n}: Default::default()"))
            .collect();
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

/// The message type a process receives, as Rust names it.
pub fn message_type(proc: &Proc) -> String {
    proc.mailbox
        .as_ref()
        .map_or("danger_rt::NoMailbox".to_string(), |m| render(&m.message))
}

pub fn pid_module(program: &Program) -> String {
    let mut out = String::from("pub mod pid {\n    use super::*;\n");
    let mut base = String::from("0");
    for proc in &program.procs {
        let n = &proc.name;
        let m = message_type(proc);
        writeln!(
            out,
            "    pub fn count_{n}() -> usize {{ {} }}",
            instance_count(proc)
        )
        .unwrap();
        writeln!(out, "    pub fn base_{n}() -> usize {{ {base} }}").unwrap();
        match &proc.index {
            Some((_, lo, _)) => writeln!(
                out,
                "    pub fn {n}(i: usize) -> danger_rt::Pid<{m}> {{ let k = i - (({lo}) as usize); assert!(k < count_{n}(), \"no such {n}\"); danger_rt::Pid::new(base_{n}() + k) }}",
                lo = render(lo)
            )
            .unwrap(),
            None => writeln!(out, "    pub fn {n}() -> danger_rt::Pid<{m}> {{ danger_rt::Pid::new(base_{n}()) }}").unwrap(),
        }
        base = format!("base_{n}() + count_{n}()");
    }
    writeln!(out, "    pub fn total() -> usize {{ {base} }}").unwrap();
    out.push_str("}\n");
    out
}

/// The `Pid` a `start` names.
pub fn start_target(proc: &str, member: &Option<Tokens>) -> String {
    match member {
        Some(m) => format!("pid::{proc}(({}) as usize).index()", render(m)),
        None => format!("pid::{proc}().index()"),
    }
}

/// The binding of an arm's `from NAME`: a `Pid<R>` when the mailbox declares `reply R`, else a
/// `Sender`.
pub fn from_binding(proc: &Proc, name: &str) -> String {
    match proc.mailbox.as_ref().and_then(|m| m.reply.as_ref()) {
        Some(reply) => format!(
            "let {name}: danger_rt::Pid<{}> = danger_rt::Pid::new(__from);",
            render(reply)
        ),
        None => format!("let {name}: danger_rt::Sender = danger_rt::Sender::new(__from);"),
    }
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
    for (name, ty) in &symbols.auxes {
        if is_copy_prim(ty) {
            writeln!(out, "let {name} = {state}.g.{name};").unwrap();
        } else {
            writeln!(out, "let {name} = &{state}.g.{name};").unwrap();
        }
    }
    for proc in &program.procs {
        writeln!(out, "let {0} = &{state}.{0};", proc.name).unwrap();
    }
    out
}

/// The process a `send` goes to: `node[k]` names a member of an indexed set, `coordinator` the only
/// process of an unindexed one, and anything else is a `Pid` expression.
pub fn target(
    tokens: &[Token],
    procs: &std::collections::BTreeMap<String, crate::sema::ProcSym>,
) -> String {
    let Some(first) = tokens.first() else {
        return String::new();
    };
    match procs.get(&first.text).map(|p| p.indexed) {
        Some(false) if tokens.len() == 1 => format!("pid::{}()", first.text),
        Some(true) if tokens.len() >= 4 && tokens[1].is("[") && closes_at_end(&tokens[1..]) => {
            format!(
                "pid::{}(({}) as usize)",
                first.text,
                render(&tokens[2..tokens.len() - 1])
            )
        }
        _ => render(tokens),
    }
}

fn closes_at_end(tokens: &[Token]) -> bool {
    let mut depth = 0;
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => {
                depth -= 1;
                if depth == 0 {
                    return i == tokens.len() - 1;
                }
            }
            _ => {}
        }
    }
    false
}

/// `View`: the shared and aux state of one model state, by name. A `transition` sees the state
/// after the step through bare names and the state before it as `old`.
pub fn view_struct(program: &Program, symbols: &Symbols) -> String {
    let mut fields = String::from("    pub _state: std::marker::PhantomData<&'a ()>,\n");
    let mut inits = String::from("_state: std::marker::PhantomData, ");
    for sh in &program.shared {
        let (ty, by_ref) = match &sh.kind {
            SharedKind::Atomic { prim } => (prim.clone(), false),
            SharedKind::AtomicArray { .. } => (render(&sh.ty), true),
            SharedKind::Mutex { inner, len } => (array_of(render(inner), len), true),
        };
        push_field(&mut fields, &mut inits, &sh.name, &ty, by_ref);
    }
    for (name, ty) in &symbols.auxes {
        push_field(&mut fields, &mut inits, name, ty, !is_copy_prim(ty));
    }
    format!(
        "pub struct View<'a> {{\n{fields}}}\n\nimpl<'a> View<'a> {{\n    pub fn of(__s: &'a State) -> Self {{ View {{ {inits}}} }}\n}}\n\n"
    )
}

/// `T`, or `[T; N]` for an array of `len` elements.
pub fn array_of(ty: String, len: &Option<Tokens>) -> String {
    match len {
        Some(len) => format!("[{ty}; {}]", render(len)),
        None => ty,
    }
}

fn push_field(fields: &mut String, inits: &mut String, name: &str, ty: &str, by_ref: bool) {
    if by_ref {
        writeln!(fields, "    pub {name}: &'a {ty},").unwrap();
        write!(inits, "{name}: &__s.g.{name}, ").unwrap();
    } else {
        writeln!(fields, "    pub {name}: {ty},").unwrap();
        write!(inits, "{name}: __s.g.{name}, ").unwrap();
    }
}
