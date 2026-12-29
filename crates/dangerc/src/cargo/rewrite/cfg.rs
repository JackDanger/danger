use super::super::cfg::Cfg;
use super::super::tokens::{Kind, Tokens};

/// A macro error, where the fork will report it if it compiles that code.
pub(super) fn compile_error(message: &str) -> String {
    format!("compile_error! {{ {message:?} }}")
}

pub(super) fn is_attribute_start(tokens: &Tokens, index: usize) -> bool {
    tokens.kind(index) == Some(Kind::OuterDoc) || (tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'[')))
}

/// The index after a run of outer attributes and doc comments that starts at `index`.
pub(super) fn run_end(tokens: &Tokens, mut index: usize) -> usize {
    loop {
        if tokens.kind(index) == Some(Kind::OuterDoc) {
            index += 1;
        } else if tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'[')) {
            index = tokens.partner[index + 1] + 1;
        } else {
            return index;
        }
    }
}

/// The last token of what ends at the first `;` at this level, or, unless `semicolon_only`, at
/// the first braced group.
pub(super) fn end_of(tokens: &Tokens, mut index: usize, semicolon_only: bool) -> Option<usize> {
    while index < tokens.len() {
        match tokens.kind(index) {
            Some(Kind::Punct(b';')) => return Some(index),
            Some(Kind::Open(b'{')) if !semicolon_only => return Some(tokens.partner[index]),
            Some(Kind::Open(_)) => index = tokens.partner[index] + 1,
            Some(Kind::Close(_)) => return None,
            _ => index += 1,
        }
    }
    None
}

/// The last token of the item that starts at `index`, if an item starts there.
pub(super) fn item_end(tokens: &Tokens, mut index: usize) -> Option<usize> {
    if tokens.is_ident(index, "pub") {
        index += 1;
        if tokens.kind(index) == Some(Kind::Open(b'(')) {
            index = tokens.partner[index] + 1;
        }
    }
    loop {
        let word = tokens.spelling(index);
        let is_qualifier = tokens.kind(index) == Some(Kind::Ident)
            && match word {
                "default" | "unsafe" | "async" => tokens.kind(index + 1) == Some(Kind::Ident),
                "const" => matches!(tokens.spelling(index + 1), "fn" | "unsafe" | "async" | "extern"),
                "extern" => !tokens.is_ident(index + 1, "crate"),
                _ => false,
            };
        if !is_qualifier {
            break;
        }
        index += 1;
        if word == "extern" && tokens.kind(index) == Some(Kind::Literal) {
            index += 1;
        }
    }
    if tokens.kind(index) == Some(Kind::Open(b'{')) {
        return Some(tokens.partner[index]);
    }
    if tokens.kind(index) != Some(Kind::Ident) {
        return None;
    }
    match tokens.spelling(index) {
        "fn" | "struct" | "enum" | "trait" | "impl" | "mod" => end_of(tokens, index, false),
        "union" | "auto" if tokens.kind(index + 1) == Some(Kind::Ident) => end_of(tokens, index, false),
        "const" | "static" | "type" | "use" | "extern" => end_of(tokens, index, true),
        _ => {
            let (_, after) = tokens.path(index)?;
            if !tokens.is_punct(after, b'!') {
                return None;
            }
            let mut open = after + 1;
            if tokens.kind(open) == Some(Kind::Ident) {
                open += 1;
            }
            match tokens.kind(open) {
                Some(Kind::Open(bracket)) => {
                    let close = tokens.partner[open];
                    Some(if bracket != b'{' && tokens.is_punct(close + 1, b';') { close + 1 } else { close })
                }
                _ => None,
            }
        }
    }
}

/// One attribute of a run: its text, its path, and its argument group if it has one.
pub(super) struct Attribute {
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) path: Vec<String>,
    pub(super) arguments: Option<(usize, usize)>,
}

pub(super) fn attributes(tokens: &Tokens, first: usize, after: usize) -> Vec<Attribute> {
    let mut found = Vec::new();
    let mut index = first;
    while index < after {
        if tokens.kind(index) == Some(Kind::OuterDoc) {
            found.push(Attribute { start: tokens.list[index].start, end: tokens.list[index].end, path: vec!["doc".to_string()], arguments: None });
            index += 1;
        } else if tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'[')) {
            let close = tokens.partner[index + 1];
            let (path, arguments) = match tokens.path(index + 2) {
                Some((segments, next)) if next < close => {
                    let arguments = match tokens.kind(next) {
                        Some(Kind::Open(_)) => Some((next, tokens.partner[next])),
                        _ => None,
                    };
                    (segments.iter().map(|segment| segment.to_string()).collect(), arguments)
                }
                Some((segments, _)) => (segments.iter().map(|segment| segment.to_string()).collect(), None),
                None => (Vec::new(), None),
            };
            found.push(Attribute { start: tokens.list[index].start, end: tokens.list[close].end, path, arguments });
            index = close + 1;
        } else {
            index += 1;
        }
    }
    found
}

pub(super) fn is_named(path: &[String], name: &str) -> bool {
    path.len() == 1 && path[0] == name
}

/// The attribute `#[..]` at `hash`, with each `cfg_attr` in it applied: the attributes it stands
/// for, one after another, or nothing.
pub(super) fn normalize_attribute(tokens: &Tokens, hash: usize, cfg: &Cfg) -> Result<String, String> {
    let close = tokens.partner[hash + 1];
    if !(tokens.is_ident(hash + 2, "cfg_attr") && tokens.kind(hash + 3) == Some(Kind::Open(b'('))) {
        return Ok(tokens.slice(hash, close).to_string());
    }
    let group = hash + 3;
    let end = tokens.partner[group];
    let (holds, mut at) = cfg.predicate(tokens, group + 1, end)?;
    if !holds {
        return Ok(String::new());
    }
    let mut normalized = Vec::new();
    while tokens.is_punct(at, b',') && at + 1 < end {
        let start = at + 1;
        at = start;
        while at < end && !tokens.is_punct(at, b',') {
            at = match tokens.kind(at) {
                Some(Kind::Open(_)) => tokens.partner[at] + 1,
                _ => at + 1,
            };
        }
        if at == start {
            continue;
        }
        let inner = format!("#[{}]", &tokens.text[tokens.list[start].start..tokens.list[at - 1].end]);
        let inner_tokens = Tokens::lex(&inner)?;
        normalized.push(normalize_attribute(&inner_tokens, 0, cfg)?);
    }
    Ok(normalized.join("\n"))
}

/// The run's text with every `cfg_attr` applied.
pub(super) fn normalize_run(tokens: &Tokens, first: usize, after: usize, cfg: &Cfg) -> Result<String, String> {
    let mut parts = Vec::new();
    let mut index = first;
    while index < after {
        if tokens.kind(index) == Some(Kind::OuterDoc) {
            parts.push(tokens.spelling(index).to_string());
            index += 1;
        } else {
            parts.push(normalize_attribute(tokens, index, cfg)?);
            index = tokens.partner[index + 1] + 1;
        }
    }
    Ok(parts.into_iter().filter(|part| !part.is_empty()).collect::<Vec<_>>().join("\n"))
}

pub(super) fn apply(text: &str, mut edits: Vec<(usize, usize, String)>) -> String {
    edits.sort_by_key(|edit| edit.0);
    let mut out = String::with_capacity(text.len());
    let mut cursor = 0;
    for (start, end, replacement) in edits {
        if start < cursor {
            continue;
        }
        out.push_str(&text[cursor..start]);
        out.push_str(&replacement);
        cursor = end;
    }
    out.push_str(&text[cursor..]);
    out
}

/// Configures the elements of the tokens from `from` up to `to`, split by commas at this level:
/// one whose attributes include a `cfg` that fails is taken out, and each `cfg_attr` is applied.
pub(super) fn configure_group(tokens: &Tokens, from: usize, to: usize, cfg: &Cfg, edits: &mut Vec<(usize, usize, String)>) -> Result<(), String> {
    let mut at = from;
    while at < to {
        let element = at;
        let mut disabled = false;
        let mut index = at;
        while index < to {
            if tokens.kind(index) == Some(Kind::OuterDoc) {
                index += 1;
            } else if tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'[')) {
                let close = tokens.partner[index + 1];
                if tokens.is_ident(index + 2, "cfg") && tokens.kind(index + 3) == Some(Kind::Open(b'(')) {
                    let group = index + 3;
                    if !cfg.holds(tokens, group + 1, tokens.partner[group])? {
                        disabled = true;
                    }
                }
                index = close + 1;
            } else {
                break;
            }
        }
        let mut end = index;
        while end < to && !tokens.is_punct(end, b',') {
            end = match tokens.kind(end) {
                Some(Kind::Open(_)) => tokens.partner[end] + 1,
                _ => end + 1,
            };
        }
        if disabled {
            let last = if end < to { end } else { end - 1 };
            edits.push((tokens.list[element].start, tokens.list[last].end, String::new()));
        } else {
            let mut index = element;
            while index < end {
                if tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'[')) {
                    let close = tokens.partner[index + 1];
                    if tokens.is_ident(index + 2, "cfg_attr") {
                        edits.push((tokens.list[index].start, tokens.list[close].end, normalize_attribute(tokens, index, cfg)?));
                    }
                    index = close + 1;
                } else if let Some(Kind::Open(_)) = tokens.kind(index) {
                    let close = tokens.partner[index];
                    configure_group(tokens, index + 1, close, cfg, edits)?;
                    index = close + 1;
                } else {
                    index += 1;
                }
            }
        }
        at = end + 1;
    }
    Ok(())
}

/// The item as rustc gives it to a derive: `cfg` and `cfg_attr` evaluated throughout.
pub fn configure(text: &str, cfg: &Cfg) -> Result<String, String> {
    let tokens = Tokens::lex(text)?;
    let mut edits = Vec::new();
    configure_group(&tokens, 0, tokens.len(), cfg, &mut edits)?;
    Ok(apply(text, edits))
}

/// The item with the derive entries that `dropped` lists taken out of its own attributes, or
/// with every derive taken out.
pub(super) fn without_derives(text: &str, dropped: Option<&[Vec<String>]>) -> Result<String, String> {
    let tokens = Tokens::lex(text)?;
    let mut edits = Vec::new();
    for attribute in attributes(&tokens, 0, run_end(&tokens, 0)) {
        let Some((open, close)) = attribute.arguments.filter(|_| is_named(&attribute.path, "derive")) else { continue };
        let mut kept = Vec::new();
        for (segments, text) in derive_entries(&tokens, open, close) {
            let is_dropped = dropped.is_none_or(|list| list.iter().any(|path| path.iter().map(String::as_str).eq(segments.iter().copied())));
            if !is_dropped {
                kept.push(text);
            }
        }
        let replacement = if kept.is_empty() { String::new() } else { format!("#[derive({})]", kept.join(", ")) };
        edits.push((attribute.start, attribute.end, replacement));
    }
    Ok(apply(text, edits))
}

/// The entries of a `derive(..)` group: each path's segments and text.
pub(super) fn derive_entries<'a>(tokens: &Tokens<'a>, open: usize, close: usize) -> Vec<(Vec<&'a str>, String)> {
    let mut entries = Vec::new();
    let mut at = open + 1;
    while at < close {
        match tokens.path(at) {
            Some((segments, next)) if next <= close => {
                entries.push((segments.clone(), tokens.slice(at, next - 1).to_string()));
                at = next;
            }
            _ => at += 1,
        }
        while at < close && !tokens.is_punct(at, b',') {
            at += 1;
        }
        at += 1;
    }
    entries
}

/// The item without the derive helper attributes that `helpers` names, anywhere in it.
pub(super) fn strip_helpers(text: &str, helpers: &[String]) -> Result<String, String> {
    if helpers.is_empty() {
        return Ok(text.to_string());
    }
    let tokens = Tokens::lex(text)?;
    let mut edits = Vec::new();
    for index in 0..tokens.len() {
        if tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'[')) && tokens.kind(index + 2) == Some(Kind::Ident) {
            let name = tokens.spelling(index + 2);
            let next = tokens.kind(index + 3);
            if helpers.iter().any(|helper| helper == name) && matches!(next, Some(Kind::Open(_)) | Some(Kind::Close(b'[')) | Some(Kind::Punct(b'='))) {
                edits.push((tokens.list[index].start, tokens.list[tokens.partner[index + 1]].end, String::new()));
            }
        }
    }
    Ok(apply(text, edits))
}

