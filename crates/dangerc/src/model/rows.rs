//! Row-packed state encoding (`danger_rt::check::rows::Words` and `model_rows!`) code generation.

use std::fmt::Write;

use super::types;

/// What a model whose state writes as rows adds to its `Model` impl. See `danger_rt::check::rows`.
pub(super) const ROWS_IMPL: &str = "    type State = __State;\n\n    fn rows() -> Option<danger_rt::check::rows::Rows<__State>> {\n        Some(danger_rt::check::rows::Rows::of())\n    }\n\n";

/// The fields of a struct that `code` declares, as names and Rust types.
fn struct_fields(code: &str, name: &str) -> Option<Vec<(String, String)>> {
    let start = code.find(&format!("pub struct {name} {{\n"))?;
    let body = &code[start..];
    let open = body.find('\n')? + 1;
    let close = open + body[open - 1..].find("\n}\n")?;
    let body = &body[open..close];
    let mut fields = Vec::new();
    for line in body.lines() {
        let line = strip_comments(line);
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let rest = line.strip_prefix("pub ")?;
        let (field, ty) = rest.split_once(':')?;
        fields.push((field.trim().to_owned(), ty.trim().trim_end_matches(',').trim().to_owned()));
    }
    Some(fields)
}

fn strip_comments(line: &str) -> String {
    if line.trim_start().starts_with("//") {
        return String::new();
    }
    let mut out = String::new();
    let mut rest = line;
    while let Some(at) = rest.find("/*") {
        out.push_str(&rest[..at]);
        match rest[at..].find("*/") {
            Some(end) => rest = &rest[at + end + 2..],
            None => return out,
        }
    }
    out.push_str(rest);
    out
}

/// Whether `ty` is made only of numbers, flags, chars, arrays, tuples, `Vec`, `Option`, `Box` and
/// `BTreeSet` of them, a `Pending`, the message enum and the declared types `names`, which is what
/// `Words` writes.
pub(super) fn row_type(ty: &str, names: &types::Names) -> bool {
    let text = strip_comments(ty);
    let mut tokens = Vec::new();
    let mut word = String::new();
    for c in text.chars() {
        if c.is_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        if !word.is_empty() {
            tokens.push(std::mem::take(&mut word));
        }
        if !c.is_whitespace() {
            tokens.push(c.to_string());
        }
    }
    if !word.is_empty() {
        tokens.push(word);
    }
    let mut at = 0;
    row_type_at(&tokens, &mut at, 0, names) && at == tokens.len()
}

fn row_type_at(tokens: &[String], at: &mut usize, depth: usize, names: &types::Names) -> bool {
    const NAMES: [&str; 21] = [
        "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "bool", "char", "Int", "Vec", "Option", "Box", "BTreeSet", "Pending", "__Message",
    ];
    const PATHS: [&str; 3] = ["std", "collections", "danger_rt"];
    let next = |at: &mut usize| -> Option<&str> {
        let token = tokens.get(*at)?;
        *at += 1;
        Some(token.as_str())
    };
    if depth > 32 {
        return false;
    }
    match next(at) {
        Some("[") => {
            if !row_type_at(tokens, at, depth + 1, names) || next(at) != Some(";") {
                return false;
            }
            let mut open = 1;
            while open > 0 {
                match next(at) {
                    Some("[") => open += 1,
                    Some("]") => open -= 1,
                    Some(_) => {}
                    None => return false,
                }
            }
            true
        }
        Some("(") => loop {
            if tokens.get(*at).map(String::as_str) == Some(")") {
                *at += 1;
                return true;
            }
            if !row_type_at(tokens, at, depth + 1, names) {
                return false;
            }
            match next(at) {
                Some(",") => {}
                Some(")") => return true,
                _ => return false,
            }
        },
        Some(mut name) => {
            while PATHS.contains(&name) {
                if next(at) != Some(":") || next(at) != Some(":") {
                    return false;
                }
                let Some(more) = next(at) else { return false };
                name = more;
            }
            if names.contains(name) {
                return true;
            }
            if !NAMES.contains(&name) {
                return false;
            }
            if tokens.get(*at).map(String::as_str) != Some("<") {
                return true;
            }
            *at += 1;
            loop {
                if !row_type_at(tokens, at, depth + 1, names) {
                    return false;
                }
                match next(at) {
                    Some(",") => {}
                    Some(">") => return true,
                    _ => return false,
                }
            }
        }
        None => false,
    }
}

/// The `Words` of every generated state type, when all of their fields are of a `row_type`.
pub(super) fn rows_code(code: &str, message_types: &[String], names: &types::Names) -> Option<String> {
    if !message_types.iter().all(|t| row_type(t, names)) {
        return None;
    }
    let state = struct_fields(code, "__State")?;
    let globals = struct_fields(code, "__Globals")?;
    let all_rows = |fields: &[(String, String)]| fields.iter().all(|(_, ty)| row_type(ty, names));
    if !all_rows(&globals) {
        return None;
    }
    let mut procs = Vec::new();
    for (name, ty) in &state {
        match (name.as_str(), ty.as_str()) {
            ("g", "__Globals") | ("net", "danger_rt::Net<__Message>") => {}
            _ => {
                let locals = ty.strip_prefix("Vec<")?.strip_suffix('>')?;
                let fields = struct_fields(code, locals)?;
                if !all_rows(&fields) {
                    return None;
                }
                procs.push((name.clone(), locals.to_owned(), fields));
            }
        }
    }
    let names = |fields: &[(String, String)]| fields.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>().join(", ");
    let mut out = String::new();
    let locals: Vec<String> = procs.iter().map(|(p, l, f)| format!("    {p}: {l} {{ {} }},", names(f))).collect();
    if !message_types.is_empty() {
        let tags: String = (0..message_types.len()).map(|k| format!("__Message::__{k}(m) => {{ out.push({k}); m.put(out); }} ")).collect();
        let takes: String = (0..message_types.len()).map(|k| format!("{k} => Some(__Message::__{k}(danger_rt::check::rows::Words::take(input)?)), ")).collect();
        writeln!(
            out,
            "impl danger_rt::check::rows::Words for __Message {{\n    #[allow(unused_variables)]\n    fn put(&self, out: &mut Vec<u64>) {{ use danger_rt::check::rows::Words; match self {{ {tags}}} }}\n    #[allow(unused_variables, unreachable_code)]\n    fn take(input: &mut danger_rt::check::rows::Take<'_>) -> Option<Self> {{ match input.word()? {{ {takes}_ => None }} }}\n}}\n"
        )
        .unwrap();
        writeln!(out, "danger_rt::model_rows!(__State, __Globals {{ {} }}, {{\n{}\n}});\n", names(&globals), locals.join("\n")).unwrap();
    } else {
        writeln!(out, "danger_rt::model_rows!(__State, no_net, __Globals {{ {} }}, {{\n{}\n}});\n", names(&globals), locals.join("\n")).unwrap();
    }
    Some(out)
}

