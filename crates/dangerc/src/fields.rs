use std::collections::{BTreeMap, BTreeSet};

use crate::ast::Tokens;
use crate::diag::{Error, Result};
use crate::lexer::{render, Kind, Token};
use crate::rename::{group_end, unused_name};
use crate::sugar::{split_top, toks};

struct Field {
    name: String,
    attrs: Tokens,
    ty: Tokens,
    is_array: bool,
}

struct Struct {
    fields: Vec<Field>,
    start: usize,
    end: usize,
}

struct SharedStruct {
    is_array: bool,
    /// The `shared` item that holds each field.
    items: BTreeMap<String, String>,
}

fn prim(ty: &[Token]) -> Option<String> {
    let text = render(ty);
    let name = text
        .strip_prefix("Atomic < ")
        .and_then(|t| t.strip_suffix(" >"))
        .map(str::to_string);
    let name = name.or_else(|| text.strip_prefix("Atomic").map(str::to_lowercase))?;
    crate::parser::ATOMIC_PRIMS
        .contains(&name.as_str())
        .then_some(name)
}

/// Writes `Atomic<u64>` and `AtomicU64` as `u64`, alone or as an array's element: every `shared`
/// integer is atomic.
pub fn cell_type(ty: &[Token]) -> Tokens {
    let line = ty.first().map_or(0, |t| t.line);
    if let Some(prim) = prim(ty) {
        return toks(&prim, line);
    }
    let inner = ty.len() > 2 && ty[0].is("[") && group_end(ty, 0) == ty.len();
    if inner {
        if let [element, len] = &split_top(&ty[1..ty.len() - 1], ";")[..] {
            if let Some(prim) = prim(element) {
                let mut out = toks(&format!("[{prim};"), line);
                out.extend(len.iter().cloned());
                out.extend(toks("]", line));
                return out;
            }
        }
    }
    ty.to_vec()
}

/// Removes the `Mutex::new(..)`, `Atomic::new(..)` or `AtomicU64::new(..)` around a value: a
/// `shared` item's initializer is the value itself.
pub fn cell_value(init: &[Token]) -> Tokens {
    let mut out: Tokens = Vec::new();
    let mut i = 0;
    while i < init.len() {
        let t = &init[i];
        let wraps = t.is_ident()
            && (t.is("Mutex") || t.is("Atomic") || prim(std::slice::from_ref(t)).is_some())
            && init.get(i + 1).is_some_and(|n| n.is("::"))
            && init.get(i + 2).is_some_and(|n| n.is("new"))
            && init.get(i + 3).is_some_and(|n| n.is("("));
        if wraps {
            while out.len() >= 2
                && out[out.len() - 1].is("::")
                && matches!(out[out.len() - 2].text.as_str(), "std" | "sync" | "atomic")
            {
                out.truncate(out.len() - 2);
            }
            let end = group_end(init, i + 3);
            out.extend(cell_value(&init[i + 4..end - 1]));
            i = end;
        } else {
            out.push(t.clone());
            i += 1;
        }
    }
    out
}

/// Splits at commas outside brackets and type arguments.
fn split_fields(tokens: &[Token]) -> Vec<Tokens> {
    let mut parts = vec![Vec::new()];
    let mut depth = 0i32;
    for t in tokens {
        depth += match t.text.as_str() {
            _ if t.kind == Kind::Literal => 0,
            "(" | "[" | "{" | "<" => 1,
            ")" | "]" | "}" | ">" => -1,
            ">>" => -2,
            _ => 0,
        };
        if depth == 0 && t.is(",") {
            parts.push(Vec::new());
        } else {
            parts.last_mut().unwrap().push(t.clone());
        }
    }
    parts.retain(|p| !p.is_empty());
    parts
}

fn fields(name: &str, body: &[Token]) -> Result<Vec<Field>> {
    let mut out = Vec::new();
    for part in split_fields(body) {
        let mut at = 0;
        while part.get(at).is_some_and(|t| t.is("#")) {
            at = group_end(&part, at + 1);
        }
        let attrs = part[..at].to_vec();
        if part.get(at).is_some_and(|t| t.is("pub")) {
            at += 1;
            if part.get(at).is_some_and(|t| t.is("(")) {
                at = group_end(&part, at);
            }
        }
        let [field, colon, ty @ ..] = &part[at..] else {
            return Err(Error::at(
                part[0].line,
                format!("`{name}` is shared, so each of its fields needs a name and a type"),
            ));
        };
        if !colon.is(":") {
            return Err(Error::at(
                field.line,
                format!("`{name}` is shared, so each of its fields needs a name and a type"),
            ));
        }
        let cell = cell_type(ty);
        let is_array = cell[0].is("[");
        let atomic = render(&cell) != render(ty);
        if !atomic && !ty[0].is("Mutex") {
            return Err(Error::at(
                field.line,
                format!(
                    "`{name}` is shared, so its field `{}` must be an `Atomic<T>`, an array of them or a `Mutex<T>`, not `{}`: anything else could be accessed without an interleaving point",
                    field.text,
                    render(ty)
                ),
            ));
        }
        out.push(Field {
            name: field.text.clone(),
            attrs,
            ty: cell,
            is_array,
        });
    }
    Ok(out)
}

/// The value each field takes in `NAME { field: VALUE, .. }`.
fn literal(
    name: &str,
    tokens: &[Token],
    fields: &[Field],
    line: u32,
) -> Result<BTreeMap<String, Tokens>> {
    let whole = tokens.len() >= 3
        && tokens[0].is(name)
        && tokens[1].is("{")
        && group_end(tokens, 1) == tokens.len();
    if !whole {
        return Err(Error::at(
            line,
            format!(
                "a shared `{name}` starts as `{name} {{ field: value, .. }}`, not `{}`",
                render(tokens)
            ),
        ));
    }
    let mut values = BTreeMap::new();
    for part in split_top(&tokens[2..tokens.len() - 1], ",")
        .into_iter()
        .filter(|p| !p.is_empty())
    {
        if part.len() < 3 || !part[1].is(":") || !fields.iter().any(|f| part[0].is(&f.name)) {
            return Err(Error::at(
                part[0].line,
                format!(
                    "`{}` does not give a field of `{name}` its value",
                    render(&part)
                ),
            ));
        }
        values.insert(part[0].text.clone(), part[2..].to_vec());
    }
    match fields.iter().find(|f| !values.contains_key(&f.name)) {
        Some(missing) => Err(Error::at(
            line,
            format!("the initial `{name}` gives `{}` no value", missing.name),
        )),
        None => Ok(values),
    }
}

/// The initializer of each field's own `shared` item.
fn initializers(
    name: &str,
    init: &[Token],
    is_array: bool,
    fields: &[Field],
    line: u32,
) -> Result<BTreeMap<String, Tokens>> {
    if !is_array {
        return literal(name, init, fields, line);
    }
    let by_index = |head: &[Token], body: &[Token]| -> Result<BTreeMap<String, Tokens>> {
        let values = literal(name, body, fields, line)?;
        Ok(values
            .into_iter()
            .map(|(f, value)| (f, head.iter().cloned().chain(value).collect()))
            .collect())
    };
    if init.len() > 3 && init[0].is("|") && init[2].is("|") {
        return by_index(&init[..3], &init[3..]);
    }
    if !(init.len() > 2 && init[0].is("[") && group_end(init, 0) == init.len()) {
        return Err(Error::at(line, format!("a shared array of `{name}` starts as `|k| {name} {{ .. }}` or `[{name} {{ .. }}; N]`")));
    }
    let inner = &init[1..init.len() - 1];
    if let [element, _] = &split_top(inner, ";")[..] {
        return by_index(&toks("|_|", line), element);
    }
    let mut out: BTreeMap<String, Tokens> = fields
        .iter()
        .map(|f| (f.name.clone(), toks("[", line)))
        .collect();
    for element in split_top(inner, ",").iter().filter(|e| !e.is_empty()) {
        for (field, value) in literal(name, element, fields, line)? {
            let list = out.get_mut(&field).unwrap();
            list.extend(value);
            list.extend(toks(",", line));
        }
    }
    out.values_mut()
        .for_each(|list| list.extend(toks("]", line)));
    Ok(out)
}

/// Turns each `shared` item whose type is a struct into one `shared` item per field, and each
/// `q.head` or `q[i].head` into the item of that field. Both builds then see ordinary items.
pub fn flatten(tokens: Tokens) -> Result<Tokens> {
    let mut structs: BTreeMap<String, Struct> = BTreeMap::new();
    let mut shared: Vec<(usize, usize)> = Vec::new();
    let mut item = 0;
    let mut i = 0;
    while i < tokens.len() {
        let named = tokens.get(i + 1).is_some_and(Token::is_ident);
        if tokens[i].is("shared") && named && tokens.get(i + 2).is_some_and(|t| t.is(":")) {
            shared.push((item, i));
        }
        if tokens[i].is("struct") && named && tokens.get(i + 2).is_some_and(|t| t.is("{")) {
            let end = group_end(&tokens, i + 2);
            structs.insert(
                tokens[i + 1].text.clone(),
                Struct {
                    fields: Vec::new(),
                    start: item,
                    end,
                },
            );
            i = end;
            item = end;
            continue;
        }
        let open =
            tokens[i].kind == Kind::Punct && matches!(tokens[i].text.as_str(), "(" | "[" | "{");
        let ends = tokens[i].is(";") || tokens[i].is("{");
        i = if open { group_end(&tokens, i) } else { i + 1 };
        if ends {
            item = i;
        }
    }
    let mut names: BTreeSet<String> = tokens
        .iter()
        .filter(|t| t.is_ident())
        .map(|t| t.text.clone())
        .collect();
    let mut replaced: BTreeMap<usize, (usize, Tokens)> = BTreeMap::new();
    let mut flat: BTreeMap<String, SharedStruct> = BTreeMap::new();
    let mut used: BTreeSet<String> = BTreeSet::new();
    for (start, at) in shared {
        let end = at + split_top(&tokens[at..], ";")[0].len();
        let Some(eq) = split_top(&tokens[at + 3..end], "=")
            .first()
            .map(|ty| at + 3 + ty.len())
            .filter(|eq| *eq < end)
        else {
            continue;
        };
        let (ty, init) = (&tokens[at + 3..eq], &tokens[eq + 1..end]);
        let (element, len) = match ty {
            [name] => (name, None),
            [open, name, semi, len @ .., close]
                if open.is("[") && semi.is(";") && close.is("]") =>
            {
                (name, Some(len.to_vec()))
            }
            _ => continue,
        };
        let Some(s) = structs.get_mut(&element.text) else {
            continue;
        };
        let line = tokens[at].line;
        let name = tokens[at + 1].text.clone();
        if s.fields.is_empty() {
            if let Some(t) = tokens[s.start..s.end]
                .iter()
                .take_while(|t| !t.is("struct"))
                .find(|t| t.is("repr"))
            {
                return Err(Error::at(t.line, format!("`{}` is shared, so its fields are laid out one by one: write `#[align(N)]` on the fields that need it", element.text)));
            }
            let open = s.start
                + tokens[s.start..s.end]
                    .iter()
                    .position(|t| t.is("struct"))
                    .unwrap()
                + 2;
            s.fields = fields(&element.text, &tokens[open + 1..s.end - 1])?;
        }
        let attrs = &tokens[start..at];
        if attrs.iter().any(|t| t.is("align")) {
            return Err(Error::at(line, format!("`{name}` is a struct, whose fields are laid out one by one: write `#[align(N)]` on the fields of `{}` that need it", element.text)));
        }
        let mut values = initializers(&element.text, init, len.is_some(), &s.fields, line)?;
        let mut items = BTreeMap::new();
        let mut out = Vec::new();
        for f in &s.fields {
            if len.is_some() && f.is_array {
                return Err(Error::at(line, format!("`{name}` is an array of `{}`, whose field `{}` is an array too (prototype limit): use one array and compute the index", element.text, f.name)));
            }
            let base = format!("{name}_{}", f.name);
            let item = if names.contains(&base) {
                unused_name(&base, &mut names)
            } else {
                base
            };
            names.insert(item.clone());
            out.extend(attrs.iter().cloned());
            out.extend(f.attrs.iter().cloned());
            out.extend(toks(&format!("shared {item}:"), line));
            match &len {
                Some(len) => {
                    out.extend(toks("[", line));
                    out.extend(f.ty.iter().cloned());
                    out.extend(toks(";", line));
                    out.extend(len.iter().cloned());
                    out.extend(toks("]", line));
                }
                None => out.extend(f.ty.iter().cloned()),
            }
            out.extend(toks("=", line));
            out.extend(values.remove(&f.name).unwrap());
            out.extend(toks(";", line));
            items.insert(f.name.clone(), item);
        }
        used.insert(element.text.clone());
        flat.insert(
            name,
            SharedStruct {
                is_array: len.is_some(),
                items,
            },
        );
        replaced.insert(start, (end + 1, out));
    }
    if flat.is_empty() {
        return Ok(tokens);
    }
    for name in &used {
        replaced.insert(structs[name].start, (structs[name].end, Vec::new()));
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        if let Some((end, with)) = replaced.remove(&i) {
            out.extend(with);
            i = end;
        } else {
            out.push(tokens[i].clone());
            i += 1;
        }
    }
    if let Some(t) = out.iter().find(|t| t.is_ident() && used.contains(&t.text)) {
        return Err(Error::at(t.line, format!("`{0}` is the type of a `shared` item, so nothing else may use it (prototype limit): an operation names a field, as `load q.head`", t.text)));
    }
    places(&out, &flat)
}

fn places(tokens: &[Token], flat: &BTreeMap<String, SharedStruct>) -> Result<Tokens> {
    let mut out: Tokens = Vec::new();
    let mut braces: Vec<bool> = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "(" | "[" | "{" => braces.push(t.is("{")),
                ")" | "]" | "}" => drop(braces.pop()),
                _ => {}
            }
        }
        let after_dot = i > 0
            && matches!(tokens[i - 1].text.as_str(), "." | "::")
            && !(i > 1 && tokens[i - 2].is("old") && tokens[i - 1].is("."));
        let Some(s) = flat.get(&t.text).filter(|_| t.is_ident() && !after_dot) else {
            out.push(t.clone());
            i += 1;
            continue;
        };
        let names_a_field = tokens.get(i + 1).is_some_and(|n| n.is(":"))
            && braces.last() == Some(&true)
            && i > 0
            && matches!(tokens[i - 1].text.as_str(), "{" | ",");
        if names_a_field {
            out.push(t.clone());
            i += 1;
            continue;
        }
        let fields: Vec<&str> = s.items.keys().map(String::as_str).collect();
        let refuse = || {
            let example = format!(
                "{}{}.{}",
                t.text,
                if s.is_array { "[i]" } else { "" },
                fields[0]
            );
            Error::at(
                t.line,
                format!(
                    "shared `{}` is a struct: name one of its fields ({}), as `{example}`",
                    t.text,
                    fields.join(", ")
                ),
            )
        };
        let mut at = i + 1;
        let mut index = None;
        if s.is_array {
            if !tokens.get(at).is_some_and(|n| n.is("[")) {
                return Err(refuse());
            }
            let end = group_end(tokens, at);
            index = Some(places(&tokens[at + 1..end - 1], flat)?);
            at = end;
        }
        let item = tokens
            .get(at)
            .filter(|n| n.is("."))
            .and(tokens.get(at + 1))
            .and_then(|f| s.items.get(&f.text))
            .ok_or_else(refuse)?;
        out.push(Token {
            text: item.clone(),
            ..t.clone()
        });
        if let Some(index) = index {
            out.extend(toks("[", t.line));
            out.extend(index);
            out.extend(toks("]", t.line));
        }
        i = at + 2;
    }
    Ok(out)
}
