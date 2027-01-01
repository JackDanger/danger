use std::collections::BTreeSet;
use std::fmt::Write;

use crate::ast::*;
use crate::lexer::{render, Token};
use crate::sema::Symbols;

pub const LINT_ALLOWS: &str = "#![allow(unused, non_snake_case, non_camel_case_types, non_upper_case_globals, \
unreachable_code, unreachable_patterns, dead_code, unused_must_use, private_interfaces, irrefutable_let_patterns, \
clippy::all)]\n";

const DERIVES: &str = "Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord";

pub fn rust_items(program: &Program, mode: Only) -> String {
    rust_items_inner(program, mode, false)
}

pub fn rust_items_native(program: &Program, unchecked_records: bool) -> String {
    rust_items_inner(program, Only::Native, unchecked_records)
}

fn rust_items_inner(program: &Program, mode: Only, unchecked_records: bool) -> String {
    let drop_record_checks = mode == Only::Native && unchecked_records && !program.records.is_empty();
    let mut out = format!("pub const MODEL: bool = {};\n\n", mode == Only::Model);
    for p in &program.params {
        writeln!(out, "pub const {}: {} = {};", p.name, render(&p.ty), render(&p.value)).unwrap();
    }
    for v in &program.variants {
        writeln!(out, "pub const {0}: bool = cfg!(feature = \"{0}\");", v.name).unwrap();
    }
    out.push('\n');
    let all_tokens: Vec<&Token> = program.rust_items.iter().flat_map(|i| i.body.iter()).collect();
    // `danger check --record-calls`: each function says when the search first calls it.
    let records = mode == Only::Model && crate::slice::recording();
    if records {
        out.push_str(&crate::slice::recorder(program.rust_items.len()));
    }
    for (k, item) in program.rust_items.iter().enumerate() {
        if item.inlined || item.only.is_some_and(|only| only != mode) {
            continue;
        }
        if drop_record_checks
            && item.keyword == "fn"
            && item.name.as_deref().is_some_and(|n| program.records.iter().any(|r| r.is_checked_fn(n)))
        {
            continue;
        }
        let mut attrs = item.attrs.clone();
        strip_lint_attrs(&mut attrs);
        let mut default_impl = String::new();
        if matches!(item.keyword.as_str(), "struct" | "enum") {
            let mut derived = take_derives(&mut attrs);
            for d in DERIVES.split(", ") {
                if !derived.iter().any(|x| x == d) {
                    derived.push(d.to_string());
                }
            }
            let manual_default = item.name.as_ref().is_some_and(|name| {
                all_tokens.windows(4).any(|w| w[0].is("Default") && w[1].is("for") && w[2].text == *name && (w[3].is("{") || w[3].is("<")))
            });
            if item.keyword == "struct" && !manual_default && !derived.iter().any(|d| d == "Default") {
                // An array field longer than 32 has no `Default` in Rust, so a derive would not compile:
                // such a struct gets an impl that builds each array with `std::array::from_fn`.
                match item.name.as_ref().and_then(|name| struct_default(name, &item.body)) {
                    Some(manual) => default_impl = manual,
                    None => derived.push("Default".into()),
                }
            }
            writeln!(out, "#[derive({})]", derived.join(", ")).unwrap();
            if item.keyword == "enum" && !manual_default && !derived.iter().any(|d| d == "Default") {
                if let Some(default) = item.name.as_ref().and_then(|name| enum_default(name, &item.body)) {
                    default_impl = format!("impl Default for {} {{ fn default() -> Self {{ {default} }} }}\n", item.name.as_ref().unwrap());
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
        } else if let Some(open) = records.then(|| recorded_body(item)).flatten() {
            let name = item.name.as_deref().unwrap_or("");
            let tail = strip_body_contract_tokens(&item.body[open + 1..]);
            writeln!(out, "{} __dg_called({k}, {name:?}); {}\n{default_impl}", render(&item.body[..=open]), render(&tail)).unwrap();
        } else {
            let body = strip_body_contract_tokens(&item.body);
            writeln!(out, "{}\n{default_impl}", render(&body)).unwrap();
        }
    }
    if drop_record_checks {
        for r in &program.records {
            out.push_str(&r.unchecked_mutators());
        }
    }
    out
}

/// Where the body of a function that records its calls opens: a named `fn` that is not `const` or
/// `async` (a `const fn` may run in the compiler, where nothing records it; see `crate::slice`).
fn recorded_body(item: &RustItem) -> Option<usize> {
    let at = item.body.iter().position(|t| t.is("fn"))?;
    if item.keyword != "fn" || item.name.is_none() || item.body[..at].iter().any(|t| t.is("const") || t.is("async")) {
        return None;
    }
    let mut depth = 0i32;
    for (i, t) in item.body.iter().enumerate().skip(at) {
        match t.text.as_str() {
            "(" | "[" if t.kind == crate::lexer::Kind::Punct => depth += 1,
            ")" | "]" if t.kind == crate::lexer::Kind::Punct => depth -= 1,
            "{" if t.kind == crate::lexer::Kind::Punct && depth == 0 && !item.body[i - 1].is("<") && !item.body[i - 1].is(",") => return Some(i),
            _ => {}
        }
    }
    None
}

/// The program's own Rust items for a build that is not a model: its params as constants, its
/// variants as features, and its constants, types and functions, as the source writes them, with
/// no runtime, no derives beyond the source's own and no process. A function that only a model may
/// call (`choose`, `log!`, a process or a lock) is refused.
pub fn functions(program: &Program) -> Result<String, String> {
    functions_reached(program, &BTreeSet::new())
}

/// As [`functions`], with the `fn` and `mod` items limited to the ones named in `reach`: an empty
/// `reach` writes every item; a non-empty one writes what its names reach (each kept body's own
/// names), which a `build --functions` crate needs, since the freestanding crate has no allocator
/// and an unreachable sibling that uses one would refuse the whole crate.
pub fn functions_reached(program: &Program, reach: &BTreeSet<String>) -> Result<String, String> {
    if let Some(why) = impure_param(program) {
        return Err(why);
    }
    let mut out = String::from("// Generated by `danger emit --functions`: the program's functions without Danger's runtime.\n\n");
    for p in &program.params {
        writeln!(out, "pub const {}: {} = {};", p.name, render(&p.ty), render(&p.value)).unwrap();
    }
    for v in &program.variants {
        writeln!(out, "#[allow(non_upper_case_globals)]\npub const {0}: bool = cfg!(feature = \"{0}\");", v.name).unwrap();
    }
    out.push('\n');
    for item in function_items(program) {
        let name = item.name.as_deref().unwrap_or("an item");
        if let Some(given) = item.name.as_deref() {
            if !reach.is_empty() && matches!(item.keyword.as_str(), "fn" | "mod") && !reach.contains(given) {
                continue;
            }
        }
        let uses = |word: &str| item.body.iter().any(|t| t.is(word));
        if let Some(word) = ["choose", "log", "danger_rt", "Pid", "Mutex", "spawn"].into_iter().find(|w| uses(w)) {
            return Err(format!("`{name}` uses `{word}`, which only a model has; --functions writes what a build without Danger's runtime can compile"));
        }
        if item.module_source.is_some() {
            return Err(format!("`{name}` is a module of another file; --functions writes one file"));
        }
        let mut attrs = item.attrs.clone();
        strip_lint_attrs(&mut attrs);
        if !attrs.is_empty() {
            writeln!(out, "{}", render(&attrs)).unwrap();
        }
        let body = strip_body_contract_tokens(&item.body);
        writeln!(out, "{}\n", render(&body)).unwrap();
    }
    Ok(out)
}

/// The names of `fn` and `mod` items that `roots` reach: a kept item's body, and the bodies of
/// the items it names, hand their own item names on. An item that carries no name of its own
/// (`impl` blocks among them) is kept whole, and the names its body says are roots too, so a
/// helper that only an `impl`-method calls stays with it. An empty result keeps everything.
pub fn reach(program: &Program, roots: impl IntoIterator<Item = String>) -> BTreeSet<String> {
    let named: std::collections::BTreeMap<&str, Vec<String>> = function_items(program)
        .filter(|item| matches!(item.keyword.as_str(), "fn" | "mod") && item.name.is_some())
        .filter_map(|item| {
            item.name.as_deref().map(|name| {
                (name, item.body.iter().filter(|t| t.is_ident()).map(|t| t.text.clone()).collect())
            })
        })
        .collect();
    let mut reach: BTreeSet<String> = BTreeSet::new();
    let mut front: Vec<String> = roots.into_iter().filter(|name| named.contains_key(name.as_str())).collect();
    for item in function_items(program).filter(|item| item.name.is_none()) {
        front.extend(
            item.body
                .iter()
                .filter(|t| t.is_ident())
                .map(|t| t.text.clone())
                .filter(|word| named.contains_key(word.as_str())),
        );
    }
    while let Some(name) = front.pop() {
        if !reach.insert(name.clone()) {
            continue;
        }
        for word in &named[name.as_str()] {
            if named.contains_key(word.as_str()) && reach.insert(word.clone()) {
                front.push(word.clone());
            }
        }
    }
    reach
}

/// The items of the program that `--functions` writes: those a build without Danger's runtime keeps.
pub fn function_items(program: &Program) -> impl Iterator<Item = &RustItem> {
    program.rust_items.iter().filter(|item| !(item.inlined || item.only == Some(Only::Model) || crate::parser::host_only(item)))
}

fn strip_lint_attrs(attrs: &mut Vec<Token>) {
    let mut kept = Vec::with_capacity(attrs.len());
    let mut i = 0;
    while i < attrs.len() {
        if attrs[i].is("#")
            && attrs.get(i + 1).is_some_and(|t| t.is("["))
            && attrs.get(i + 2).is_some_and(|t| t.is("model_only") || t.is("not_shape"))
            && attrs.get(i + 3).is_some_and(|t| t.is("]"))
        {
            i += 4;
            continue;
        }
        kept.push(attrs[i].clone());
        i += 1;
    }
    *attrs = kept;
}

/// Strips `#[invariant(...)]` and `#[decreases(...)]` attributes from function-body tokens so
/// emitted native/model Rust compiles with zero runtime cost.
fn strip_body_contract_tokens(tokens: &[Token]) -> Vec<Token> {
    let mut out = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        if tokens[i].is("#")
            && tokens.get(i + 1).is_some_and(|t| t.is("["))
            && tokens.get(i + 2).is_some_and(|t| matches!(t.text.as_str(), "invariant" | "decreases"))
        {
            let mut depth = 1usize;
            let mut k = i + 2;
            while k < tokens.len() && depth > 0 {
                if tokens[k].is("[") {
                    depth += 1;
                } else if tokens[k].is("]") {
                    depth -= 1;
                }
                k += 1;
            }
            if depth == 0 {
                i = k;
                continue;
            }
        }
        out.push(tokens[i].clone());
        i += 1;
    }
    out
}

/// Methods whose call a constant may hold.
const CONST_METHODS: &[&str] = &[
    "len", "pow", "wrapping_add", "wrapping_sub", "wrapping_mul", "wrapping_shl", "wrapping_shr", "saturating_add", "saturating_sub",
    "saturating_mul", "count_ones", "count_zeros", "leading_zeros", "trailing_zeros", "rotate_left", "rotate_right", "is_power_of_two",
    "next_power_of_two", "swap_bytes", "to_be", "to_le",
];

/// Why the value of a param cannot be the `pub const` that a native build and `--functions` write
/// it as: it calls a method of an iterator or a collection (`find`, `collect`, ..), a macro, a closure,
/// a function of the program that is not a `const fn`, or a word that only a model has. Rust would
/// refuse such a constant too, but later, in a file the user did not write.
pub fn impure_param(program: &Program) -> Option<String> {
    let not_const: Vec<&str> = program
        .rust_items
        .iter()
        .filter(|i| i.keyword == "fn" && !i.body.iter().take_while(|t| !t.is("fn")).any(|t| t.is("const")))
        .filter_map(|i| i.name.as_deref())
        .collect();
    for p in &program.params {
        let v = &p.value;
        let word = (0..v.len()).find_map(|k| {
            let t = &v[k];
            let next = v.get(k + 1);
            let before = k.checked_sub(1).map(|j| &v[j]);
            if t.is_ident() && before.is_some_and(|b| b.is(".")) && next.is_some_and(|n| n.is("(") || n.is("::")) && !CONST_METHODS.contains(&t.text.as_str()) {
                return Some(format!("the method `{}`", t.text));
            }
            if t.is_ident() && next.is_some_and(|n| n.is("!")) && !v.get(k + 2).is_some_and(|n| n.is("=")) {
                return Some(format!("the macro `{}!`", t.text));
            }
            if t.is("|") && before.is_none_or(|b| b.is("(") || b.is(",") || b.is("=")) || t.is("||") && before.is_none_or(|b| b.is("(") || b.is(",")) {
                return Some("a closure".into());
            }
            if t.is_ident() && next.is_some_and(|n| n.is("(")) && !before.is_some_and(|b| b.is(".")) && not_const.contains(&t.text.as_str()) {
                return Some(format!("`{}`, a function that is not a `const fn`", t.text));
            }
            ["choose", "danger_rt", "Pid", "Mutex", "spawn"].into_iter().find(|w| t.is(w)).map(|w| format!("`{w}`, which only a model has"))
        });
        if let Some(word) = word {
            return Some(format!(
                "param `{}` is built with {word}: a native build and --functions write each param as a `pub const`, which can call only constant functions. Compute the value in a `const fn`, or write it out",
                p.name
            ));
        }
    }
    None
}

/// Removes every `#[derive(..)]` from `attrs` and returns what they listed.
fn take_derives(attrs: &mut Tokens) -> Vec<String> {
    let mut derived = Vec::new();
    let mut kept = Vec::new();
    let mut i = 0;
    while i < attrs.len() {
        let is_derive = attrs[i].is("#") && attrs.get(i + 1).is_some_and(|t| t.is("[")) && attrs.get(i + 2).is_some_and(|t| t.is("derive"));
        let end = (i + 1..attrs.len()).find(|&j| attrs[j].is("#")).unwrap_or(attrs.len());
        if is_derive {
            derived.extend(attrs[i..end].iter().skip(4).filter(|t| t.is_ident()).map(|t| t.text.clone()));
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
    let variants: Vec<String> = types.iter().enumerate().map(|(k, t)| format!("__{k}({t})")).collect();
    let mut out = format!(
        "#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]\npub enum __Message {{ {} }}\n\n",
        variants.join(", ")
    );
    let scrutinee = if types.is_empty() { "*self" } else { "self" };
    let debug: String = (0..types.len()).map(|k| format!("__Message::__{k}(m) => write!(f, \"{{:?}}\", m), ")).collect();
    writeln!(
        out,
        "impl std::fmt::Debug for __Message {{\n    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {{ match {scrutinee} {{ {debug} }} }}\n}}\n"
    )
    .unwrap();
    let linear: String = types
        .iter()
        .enumerate()
        .map(|(k, t)| format!("__Message::__{k}(_) => {}, ", !crate::sema::is_droppable(program, t)))
        .collect();
    writeln!(out, "impl __Message {{\n    pub fn is_linear(&self) -> bool {{ match {scrutinee} {{ {linear} }} }}\n}}\n").unwrap();
    out.push_str("pub trait __Envelope: Sized {\n    fn wrap(self) -> __Message;\n    fn peek(m: &__Message) -> &Self;\n    fn unwrap(m: __Message) -> Self;\n}\n\n");
    for (k, t) in types.iter().enumerate() {
        let others = if types.len() > 1 { "_ => unreachable!(\"a message of another type\")," } else { "" };
        writeln!(
            out,
            "impl __Envelope for {t} {{\n    fn wrap(self) -> __Message {{ __Message::__{k}(self) }}\n    fn peek(m: &__Message) -> &Self {{ match m {{ __Message::__{k}(x) => x, {others} }} }}\n    fn unwrap(m: __Message) -> Self {{ match m {{ __Message::__{k}(x) => x, {others} }} }}\n}}\n"
        )
        .unwrap();
    }
    out.push_str("fn __addressed<M: __Envelope>(to: danger_rt::Pid<M>, message: M) -> (usize, __Message) { (to.index(), message.wrap()) }\n\n");
    out
}

/// Splits `tokens` on top-level `sep`, tracking `()`, `[]`, `{}` and `<>` depth.
fn split_top_angles(tokens: &[Token], sep: &str) -> Vec<Vec<Token>> {
    let mut parts = vec![Vec::new()];
    let mut depth = 0i32;
    for t in tokens {
        if depth == 0 && t.is(sep) {
            parts.push(Vec::new());
            continue;
        }
        match t.text.as_str() {
            "(" | "[" | "{" | "<" => depth += 1,
            ")" | "]" | "}" | ">" if depth > 0 => depth -= 1,
            ">>" if depth >= 2 => depth -= 2,
            _ => {}
        }
        parts.last_mut().unwrap().push(t.clone());
    }
    parts
}

/// Skips leading `#[...]` attributes and `pub` / `pub(...)` visibility on a struct field.
fn skip_field_prefix(part: &[Token]) -> usize {
    let mut at = 0;
    while at < part.len() && part[at].is("#") {
        at += 2; // `#` and `[`
        let mut depth = 1i32;
        while at < part.len() && depth > 0 {
            depth += part[at].is("[") as i32 - part[at].is("]") as i32;
            at += 1;
        }
    }
    if part.get(at).is_some_and(|t| t.is("pub")) {
        at += 1;
        if part.get(at).is_some_and(|t| t.is("(")) {
            while at < part.len() && !part[at].is(")") {
                at += 1;
            }
            at += 1;
        }
    }
    at
}

/// `impl Default` for a named or tuple struct (plain or generic) that has an array field,
/// using `std::array::from_fn` so arrays longer than 32 elements compile cleanly; or `None` to derive.
fn struct_default(name: &str, body: &[Token]) -> Option<String> {
    let struct_pos = body.iter().position(|t| t.is("struct"))?;
    let name_pos = struct_pos + 1;
    if !body.get(name_pos).is_some_and(|t| t.text == name) {
        return None;
    }
    let mut pos = name_pos + 1;

    // Optional generic parameters `<...>`.
    let mut impl_params: Vec<String> = Vec::new();
    let mut type_args: Vec<String> = Vec::new();
    let mut type_params: Vec<String> = Vec::new();
    if body.get(pos).is_some_and(|t| t.is("<")) {
        let mut depth = 0i32;
        let mut close = None;
        let mut split_last = false;
        for (i, t) in body.iter().enumerate().skip(pos) {
            match t.text.as_str() {
                "<" | "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth -= 1,
                ">" => {
                    depth -= 1;
                    if depth == 0 {
                        close = Some(i);
                        break;
                    }
                }
                ">>" => {
                    if depth == 2 {
                        close = Some(i);
                        split_last = true;
                        break;
                    }
                    depth -= 2;
                }
                _ => {}
            }
        }
        let close = close?;
        let mut inner = body[pos + 1..close].to_vec();
        if split_last {
            inner.push(Token { kind: crate::lexer::Kind::Punct, text: ">".into(), line: body[close].line });
        }
        for param in split_top_angles(&inner, ",") {
            if param.is_empty() {
                continue;
            }
            // Strip any default `= DefaultTy` at depth 0 for the `impl<...>` header.
            let mut depth = 0i32;
            let eq = param.iter().position(|t| {
                let hit = depth == 0 && t.is("=");
                match t.text.as_str() {
                    "<" | "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" | ">" if depth > 0 => depth -= 1,
                    ">>" if depth >= 2 => depth -= 2,
                    _ => {}
                }
                hit
            });
            let head = &param[..eq.unwrap_or(param.len())];
            if head.is_empty() {
                return None;
            }
            impl_params.push(render(head));
            if head[0].is("const") {
                let cname = head.get(1)?.text.clone();
                type_args.push(cname);
            } else if head[0].text.starts_with('\'') {
                if head[0].text == "'" {
                    type_args.push(format!("'{}", head.get(1)?.text));
                } else {
                    type_args.push(head[0].text.clone());
                }
            } else if head[0].is_ident() {
                type_args.push(head[0].text.clone());
                type_params.push(head[0].text.clone());
            } else {
                return None;
            }
        }
        pos = close + 1;
    }

    let mut any_array = false;
    let mut where_tokens: &[Token] = &[];
    let ctor = if body.get(pos).is_some_and(|t| t.is("(")) {
        // Tuple struct: `struct Name<..>(Ty1, Ty2) [where ..];`
        let after_paren = crate::rename::group_end(body, pos);
        if after_paren <= pos + 1 || !body.last()?.is(";") {
            return None;
        }
        if body.get(after_paren).is_some_and(|t| t.is("where")) {
            where_tokens = &body[after_paren + 1..body.len() - 1];
        }
        let mut inits = Vec::new();
        for part in split_top_angles(&body[pos + 1..after_paren - 1], ",") {
            let at = skip_field_prefix(&part);
            if at >= part.len() {
                continue;
            }
            let ty = &part[at..];
            any_array |= ty[0].is("[");
            inits.push(default_of(ty));
        }
        format!("Self({})", inits.join(", "))
    } else {
        // Named-field struct: `struct Name<..> [where ..] { field: Ty, .. }`
        if body.get(pos).is_some_and(|t| t.is("where")) {
            let mut depth = 0i32;
            let open = (pos + 1..body.len()).find(|&i| {
                let t = &body[i];
                if depth == 0 && t.is("{") {
                    return true;
                }
                match t.text.as_str() {
                    "(" | "[" | "{" | "<" => depth += 1,
                    ")" | "]" | "}" | ">" if depth > 0 => depth -= 1,
                    ">>" if depth >= 2 => depth -= 2,
                    _ => {}
                }
                false
            })?;
            where_tokens = &body[pos + 1..open];
            pos = open;
        }
        if !body.get(pos).is_some_and(|t| t.is("{")) || !body.last()?.is("}") {
            return None;
        }
        let mut fields = Vec::new();
        for part in split_top_angles(&body[pos + 1..body.len() - 1], ",") {
            let at = skip_field_prefix(&part);
            if at >= part.len() {
                continue;
            }
            let (field, colon, ty) = (part.get(at)?, part.get(at + 1)?, part.get(at + 2..)?);
            if !field.is_ident() || !colon.is(":") || ty.is_empty() {
                return None;
            }
            any_array |= ty[0].is("[");
            fields.push(format!("{}: {}", field.text, default_of(ty)));
        }
        format!("Self {{ {} }}", fields.join(", "))
    };

    if !any_array {
        return None;
    }
    let impl_gen = if impl_params.is_empty() { String::new() } else { format!("<{}>", impl_params.join(", ")) };
    let ty_gen = if type_args.is_empty() { String::new() } else { format!("<{}>", type_args.join(", ")) };
    let mut where_parts: Vec<String> = Vec::new();
    let existing_where = render(where_tokens).trim().trim_end_matches(',').trim().to_string();
    if !existing_where.is_empty() {
        where_parts.push(existing_where);
    }
    for tp in &type_params {
        where_parts.push(format!("{tp}: Default"));
    }
    let where_clause = if where_parts.is_empty() { String::new() } else { format!(" where {}", where_parts.join(", ")) };
    Some(format!("impl{impl_gen} Default for {name}{ty_gen}{where_clause} {{ fn default() -> Self {{ {ctor} }} }}\n"))
}

/// The default of a type: an array's by `std::array::from_fn`, at any length.
fn default_of(ty: &[Token]) -> String {
    if let [open, inner @ .., close] = ty {
        if open.is("[") && close.is("]") {
            if let [item, _len] = crate::sugar::split_top(inner, ";").as_slice() {
                return format!("std::array::from_fn(|_| {})", default_of(item));
            }
        }
    }
    "Default::default()".into()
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

/// The message type a process receives, as Rust names it.
pub fn message_type(proc: &Proc) -> String {
    proc.mailbox.as_ref().map_or("danger_rt::NoMailbox".to_string(), |m| render(&m.message))
}

pub fn pid_module(program: &Program) -> String {
    let mut out = String::from("pub mod pid {\n    use super::*;\n");
    let mut base = String::from("0");
    for proc in &program.procs {
        let n = &proc.name;
        let m = message_type(proc);
        writeln!(out, "    pub fn count_{n}() -> usize {{ {} }}", instance_count(proc)).unwrap();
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
        Some(reply) => format!("let {name}: danger_rt::Pid<{}> = danger_rt::Pid::new(__from);", render(reply)),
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
        // Who holds it, for `m.held()` and `m.held_by(p)` (src/parser/holders.rs).
        writeln!(out, "let {name}__owner = {state}.g.{name}__owner;").unwrap();
    }
    for (name, ty) in &symbols.auxes {
        if is_copy_prim(ty) {
            writeln!(out, "let {name} = {state}.g.{name};").unwrap();
        } else if ty == "Int" || ty == "danger_rt::Int" {
            writeln!(out, "let {name} = {state}.g.{name}.clone();").unwrap();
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
pub fn target(tokens: &[Token], procs: &std::collections::BTreeMap<String, crate::sema::ProcSym>) -> String {
    let Some(first) = tokens.first() else { return String::new() };
    match procs.get(&first.text).map(|p| p.indexed) {
        Some(false) if tokens.len() == 1 => format!("pid::{}()", first.text),
        Some(true) if tokens.len() >= 4 && tokens[1].is("[") && closes_at_end(&tokens[1..]) => {
            format!("pid::{}(({}) as usize)", first.text, render(&tokens[2..tokens.len() - 1]))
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
        "pub struct __View<'a> {{\n{fields}}}\n\nimpl<'a> __View<'a> {{\n    pub fn of(__s: &'a __State) -> Self {{ __View {{ {inits}}} }}\n}}\n\n"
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
