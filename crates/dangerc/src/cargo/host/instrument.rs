//! Source instrumentation for discovering proc-macro exports via the probe attribute crate.

use std::path::Path;

use super::super::tokens::{Kind, Tokens};
use super::{MacroDef, MacroKind};

/// Rewrites `#[proc_macro]`, `#[proc_macro_attribute]`, `#[proc_macro_derive(..)]` (and
/// `#[cfg_attr(..., proc_macro*)]`) at top level and inside `macro_rules!` transcribers to invoke
/// Danger's probe attribute crate `::__danger_pm`. When `is_root` is set, also inserts
/// `extern crate __danger_pm;` after inner attributes so Edition 2015..2024 crates resolve it.
pub fn instrument_proc_macro_attrs(text: &str, is_root: bool) -> Result<String, String> {
    let tokens = Tokens::lex(text)?;
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut insert_at = 0;
    let mut index = 0;
    if is_root {
        while index < tokens.len() {
            if tokens.kind(index) == Some(Kind::InnerDoc) {
                insert_at = tokens.list[index].end;
                index += 1;
            } else if tokens.is_punct(index, b'#')
                && tokens.is_punct(index + 1, b'!')
                && tokens.kind(index + 2) == Some(Kind::Open(b'['))
            {
                let close = tokens.partner[index + 2];
                insert_at = tokens.list[close].end;
                index = close + 1;
            } else {
                break;
            }
        }
    }
    scan_proc_macro_attrs(&tokens, index, tokens.len(), false, &mut edits);
    if is_root {
        edits.push((
            insert_at,
            insert_at,
            "\n#[allow(unused_extern_crates)] extern crate __danger_pm;\n".to_string(),
        ));
    }
    if edits.is_empty() {
        return Ok(text.to_string());
    }
    edits.sort_by_key(|edit| (edit.0, edit.1));
    let mut out = String::with_capacity(text.len() + 64);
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
    Ok(out)
}

fn probe_attr_name(word: &str) -> Option<&'static str> {
    match word {
        "proc_macro" => Some("bang"),
        "proc_macro_attribute" => Some("attribute"),
        "proc_macro_derive" => Some("derive"),
        _ => None,
    }
}

fn rewrite_attr_body(tokens: &Tokens, from: usize, to: usize, edits: &mut Vec<(usize, usize, String)>) {
    if from >= to || tokens.kind(from) != Some(Kind::Ident) {
        return;
    }
    let word = tokens.spelling(from);
    if let Some(probe) = probe_attr_name(word) {
        if from + 1 == to || tokens.kind(from + 1) == Some(Kind::Open(b'(')) {
            edits.push((tokens.list[from].start, tokens.list[from].end, format!("::__danger_pm::{probe}")));
            return;
        }
    }
    if word == "cfg_attr" && tokens.kind(from + 1) == Some(Kind::Open(b'(')) {
        let open = from + 1;
        let close = tokens.partner[open];
        if close < to {
            // Skip the cfg predicate up to the first top-level comma, then rewrite each attribute.
            let mut at = open + 1;
            while at < close && !tokens.is_punct(at, b',') {
                at = match tokens.kind(at) {
                    Some(Kind::Open(_)) => tokens.partner[at] + 1,
                    _ => at + 1,
                };
            }
            while tokens.is_punct(at, b',') && at + 1 < close {
                let start = at + 1;
                at = start;
                while at < close && !tokens.is_punct(at, b',') {
                    at = match tokens.kind(at) {
                        Some(Kind::Open(_)) => tokens.partner[at] + 1,
                        _ => at + 1,
                    };
                }
                if start < at {
                    rewrite_attr_body(tokens, start, at, edits);
                }
            }
        }
    }
}

fn scan_proc_macro_rules(tokens: &Tokens, open: usize, close: usize, edits: &mut Vec<(usize, usize, String)>) {
    let mut at = open + 1;
    while at < close {
        let Some(Kind::Open(_)) = tokens.kind(at) else {
            break;
        };
        at = tokens.partner[at] + 1;
        if !(tokens.is_punct(at, b'=') && tokens.is_punct(at + 1, b'>')) {
            break;
        }
        at += 2;
        let Some(Kind::Open(_)) = tokens.kind(at) else {
            break;
        };
        let body_close = tokens.partner[at];
        scan_proc_macro_attrs(tokens, at + 1, body_close, true, edits);
        at = body_close + 1;
        if tokens.is_punct(at, b';') {
            at += 1;
        }
    }
}

fn scan_proc_macro_attrs(
    tokens: &Tokens,
    from: usize,
    to: usize,
    in_macro: bool,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut index = from;
    while index < to {
        if tokens.is_ident(index, "macro_rules") && tokens.is_punct(index + 1, b'!') {
            let mut at = index + 2;
            if tokens.kind(at) == Some(Kind::Ident) {
                at += 1;
            }
            if let Some(Kind::Open(_)) = tokens.kind(at) {
                let close = tokens.partner[at];
                scan_proc_macro_rules(tokens, at, close, edits);
                index = close + 1;
                continue;
            }
        }
        if tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'[')) {
            let close = tokens.partner[index + 1];
            rewrite_attr_body(tokens, index + 2, close, edits);
            index = close + 1;
            continue;
        }
        if let Some(Kind::Open(_)) = tokens.kind(index) {
            let close = tokens.partner[index];
            if in_macro {
                scan_proc_macro_attrs(tokens, index + 1, close, true, edits);
            }
            index = close + 1;
            continue;
        }
        index += 1;
    }
}

pub(super) fn instrument_package_sources(dir: &Path, root: &Path, top: bool) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let path = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?.path();
        let name = path.file_name().and_then(|name| name.to_str()).unwrap_or("");
        if top && matches!(name, "tests" | "benches" | "examples" | "build.rs" | "target") {
            continue;
        }
        if path.is_dir() {
            instrument_package_sources(&path, root, false)?;
        } else if name.ends_with(".rs") {
            let is_root = path == root;
            let text = std::fs::read_to_string(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
            if is_root || text.contains("proc_macro") {
                let rewritten = instrument_proc_macro_attrs(&text, is_root).map_err(|e| format!("{}: {e}", path.display()))?;
                if rewritten != text {
                    std::fs::write(&path, rewritten).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
                }
            }
        }
    }
    Ok(())
}

pub fn parse_exports_tsv(text: &str) -> Result<Vec<MacroDef>, String> {
    let mut definitions = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let mut parts = line.splitn(4, '\t');
        let kind = match parts.next() {
            Some("derive") => MacroKind::Derive,
            Some("attribute") => MacroKind::Attribute,
            Some("bang") => MacroKind::Bang,
            other => return Err(format!("unexpected proc-macro export kind: {other:?}")),
        };
        let name = parts.next().ok_or("malformed proc-macro export line")?.to_string();
        let function = parts.next().ok_or("malformed proc-macro export line")?.to_string();
        let helpers: Vec<String> = parts
            .next()
            .unwrap_or("")
            .split(',')
            .filter(|s| !s.is_empty())
            .map(String::from)
            .collect();
        let def = MacroDef { kind, name, function, helpers };
        if !definitions.contains(&def) {
            definitions.push(def);
        }
    }
    Ok(definitions)
}
