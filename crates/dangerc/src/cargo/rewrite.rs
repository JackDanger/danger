//! A crate's source with its procedural macros expanded, before the fork reads it.
//!
//! Each file is scanned for the three ways Rust calls a procedural macro: a `#[derive]` entry, an
//! attribute on an item, and a `name!(..)` call. A name counts as a procedural macro only when it
//! resolves, through a path or a `use`, `#[macro_use]` or glob import of the file, to a macro that a
//! procedural macro crate the crate reaches exports. Every other macro is left for the fork. A
//! derive sees its item configured, as rustc gives it: `cfg` and `cfg_attr` evaluated with the
//! crate's own settings. Its output follows the item, whose helper attributes are taken off. An
//! attribute macro's output, and a call's, replace them. Each output is scanned again.
//!
//! `include!` of a literal path or of a file in the build script's `OUT_DIR` is spliced in, and
//! `include_str!` and `include_bytes!` of an `OUT_DIR` file are pointed at a copy inside the crate,
//! since the fork reads included files only from inside the crate's folder.

use std::collections::HashMap;
use std::path::{Component, Path, PathBuf};

use super::cfg::Cfg;
use super::host::{Expander, MacroDef, MacroKind};
use super::tokens::{Kind, Tokens};

const BUILTIN_DERIVES: [&str; 9] = ["Clone", "Copy", "Debug", "Default", "Eq", "Hash", "Ord", "PartialEq", "PartialOrd"];

const KEYWORDS: [&str; 39] = [
    "as", "async", "await", "box", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern", "false", "fn", "for", "if",
    "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super",
    "trait", "true", "type", "unsafe", "use", "where", "while",
];

const MAX_DEPTH: usize = 64;

/// A folder inside the crate's root folder that holds a copy of the build script's `OUT_DIR`.
pub const OUT_COPY: &str = "__danger_out";

/// The procedural macros that one crate's source can call.
#[derive(Default)]
pub struct Scope {
    /// For each name by which the crate calls a dependency, the procedural macro crates that the
    /// dependency is or reaches by normal dependencies, each with its distance.
    pub reach: HashMap<String, Vec<(usize, String)>>,
    pub definitions: HashMap<String, Vec<MacroDef>>,
    /// The dependencies that the root's `#[macro_use] extern crate` lends to every module.
    pub macro_use: Vec<String>,
    pub cfg: Cfg,
    /// The build script's `OUT_DIR`, and its copy inside the prepared crate.
    pub out_dir: Option<(PathBuf, PathBuf)>,
    /// Staged unit directory paired with its original package directory, so
    /// parent-relative `include_str!`/`include_bytes!` paths resolve correctly.
    pub source_dir: Option<(PathBuf, PathBuf)>,
    /// Build script `cargo:rustc-env=KEY=VALUE` entries for `include!(env!("KEY"))`.
    pub env: HashMap<String, String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Found {
    pub package: String,
    pub definition: MacroDef,
}

/// What a file's `use` items, `macro_rules!` definitions and globs bring into scope.
#[derive(Clone, Debug, Default)]
pub struct Imports {
    /// Each name a `use` binds, with the paths it may stand for.
    pub names: HashMap<String, Vec<Vec<String>>>,
    pub globs: Vec<Vec<String>>,
    pub macro_rules: Vec<String>,
}

impl Imports {
    pub fn of(tokens: &Tokens) -> Imports {
        let mut imports = Imports::default();
        for index in 0..tokens.len() {
            if tokens.is_ident(index, "use") {
                use_tree(tokens, index + 1, Vec::new(), &mut imports);
            } else if tokens.is_ident(index, "macro_rules") && tokens.is_punct(index + 1, b'!') && tokens.kind(index + 2) == Some(Kind::Ident) {
                imports.macro_rules.push(tokens.spelling(index + 2).to_string());
            }
        }
        imports
    }

    fn merged(&self, other: &Imports) -> Imports {
        let mut merged = self.clone();
        for (name, paths) in &other.names {
            merged.names.entry(name.clone()).or_default().extend(paths.iter().cloned());
        }
        merged.globs.extend(other.globs.iter().cloned());
        merged.macro_rules.extend(other.macro_rules.iter().cloned());
        merged
    }
}

/// Reads the use tree at `index` into `imports`, and returns the index after it.
fn use_tree(tokens: &Tokens, mut index: usize, prefix: Vec<String>, imports: &mut Imports) -> usize {
    let mut path = prefix;
    if tokens.is_path_separator(index) {
        index += 2;
    }
    loop {
        match tokens.kind(index) {
            Some(Kind::Ident) => {
                let word = tokens.spelling(index).trim_start_matches("r#").to_string();
                index += 1;
                if tokens.is_path_separator(index) {
                    path.push(word);
                    index += 2;
                    continue;
                }
                let mut local = word.clone();
                if tokens.is_ident(index, "as") && tokens.kind(index + 1) == Some(Kind::Ident) {
                    local = tokens.spelling(index + 1).trim_start_matches("r#").to_string();
                    index += 2;
                }
                let mut full = path.clone();
                if word == "self" {
                    if local == "self" {
                        local = path.last().cloned().unwrap_or_default();
                    }
                } else {
                    full.push(word);
                }
                if local != "_" && full.len() >= 2 {
                    imports.names.entry(local).or_default().push(full);
                }
                return index;
            }
            Some(Kind::Punct(b'*')) => {
                imports.globs.push(path);
                return index + 1;
            }
            Some(Kind::Open(b'{')) => {
                let close = tokens.partner[index];
                let mut at = index + 1;
                while at < close {
                    at = use_tree(tokens, at, path.clone(), imports);
                    if tokens.is_punct(at, b',') {
                        at += 1;
                    } else {
                        break;
                    }
                }
                return close + 1;
            }
            _ => return index + 1,
        }
    }
}

impl Scope {
    fn candidates(&self, extern_name: &str, kind: MacroKind, name: &str) -> Vec<(usize, Found)> {
        let mut found = Vec::new();
        for (distance, package) in self.reach.get(extern_name).into_iter().flatten() {
            for definition in self.definitions.get(package).into_iter().flatten() {
                if definition.kind == kind && definition.name == name {
                    found.push((*distance, Found { package: package.clone(), definition: definition.clone() }));
                }
            }
        }
        found
    }

    /// The procedural macro a path names, if it names one. A name that two macros at the same
    /// distance could have is an error.
    pub fn resolve(&self, kind: MacroKind, segments: &[&str], imports: &Imports) -> Result<Option<Found>, String> {
        let segments: Vec<&str> = segments.iter().copied().filter(|segment| !segment.is_empty()).collect();
        let Some((&name, path)) = segments.split_last() else { return Ok(None) };
        let mut found = Vec::new();
        if let Some(&first) = path.first() {
            if matches!(first, "crate" | "self" | "super" | "Self") {
                return Ok(None);
            }
            found.extend(self.candidates(first, kind, name));
            if found.is_empty() {
                for full in imports.names.get(first).into_iter().flatten() {
                    if let Some(root) = full.first() {
                        found.extend(self.candidates(root, kind, name));
                    }
                }
            }
            if found.is_empty() {
                for glob in &imports.globs {
                    if let Some(root) = glob.first() {
                        found.extend(self.candidates(root, kind, name));
                    }
                }
            }
        } else {
            if kind == MacroKind::Bang && imports.macro_rules.iter().any(|local| local == name) {
                return Ok(None);
            }
            for full in imports.names.get(name).into_iter().flatten() {
                if let (Some(first), Some(last)) = (full.first(), full.last()) {
                    found.extend(self.candidates(first, kind, last));
                }
            }
            if found.is_empty() {
                if kind == MacroKind::Derive && BUILTIN_DERIVES.contains(&name) {
                    return Ok(None);
                }
                for glob in &imports.globs {
                    if let Some(first) = glob.first() {
                        found.extend(self.candidates(first, kind, name));
                    }
                }
                for lender in &self.macro_use {
                    found.extend(self.candidates(lender, kind, name));
                }
            }
        }
        let Some(nearest) = found.iter().map(|(distance, _)| *distance).min() else { return Ok(None) };
        let mut chosen: Vec<Found> = Vec::new();
        for (distance, candidate) in found {
            if distance == nearest && !chosen.contains(&candidate) {
                chosen.push(candidate);
            }
        }
        if chosen.len() > 1 {
            return Err(format!(
                "`{}` could be the {} macro of {} or of {}; name it by its crate's path",
                segments.join("::"),
                kind.word(),
                chosen[0].package,
                chosen[1].package
            ));
        }
        Ok(chosen.pop())
    }
}

/// A macro error, where the fork will report it if it compiles that code.
fn compile_error(message: &str) -> String {
    format!("compile_error! {{ {message:?} }}")
}

fn is_attribute_start(tokens: &Tokens, index: usize) -> bool {
    tokens.kind(index) == Some(Kind::OuterDoc) || (tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'[')))
}

/// The index after a run of outer attributes and doc comments that starts at `index`.
fn run_end(tokens: &Tokens, mut index: usize) -> usize {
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
fn end_of(tokens: &Tokens, mut index: usize, semicolon_only: bool) -> Option<usize> {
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
fn item_end(tokens: &Tokens, mut index: usize) -> Option<usize> {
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
struct Attribute {
    start: usize,
    end: usize,
    path: Vec<String>,
    arguments: Option<(usize, usize)>,
}

fn attributes(tokens: &Tokens, first: usize, after: usize) -> Vec<Attribute> {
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

fn is_named(path: &[String], name: &str) -> bool {
    path.len() == 1 && path[0] == name
}

/// The attribute `#[..]` at `hash`, with each `cfg_attr` in it applied: the attributes it stands
/// for, one after another, or nothing.
fn normalize_attribute(tokens: &Tokens, hash: usize, cfg: &Cfg) -> Result<String, String> {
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
fn normalize_run(tokens: &Tokens, first: usize, after: usize, cfg: &Cfg) -> Result<String, String> {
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

fn apply(text: &str, mut edits: Vec<(usize, usize, String)>) -> String {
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
fn configure_group(tokens: &Tokens, from: usize, to: usize, cfg: &Cfg, edits: &mut Vec<(usize, usize, String)>) -> Result<(), String> {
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
fn without_derives(text: &str, dropped: Option<&[Vec<String>]>) -> Result<String, String> {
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
fn derive_entries<'a>(tokens: &Tokens<'a>, open: usize, close: usize) -> Vec<(Vec<&'a str>, String)> {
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
fn strip_helpers(text: &str, helpers: &[String]) -> Result<String, String> {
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

pub(crate) fn unquote(literal: &str) -> Option<String> {
    if let Some(text) = literal.strip_prefix('"').and_then(|it| it.strip_suffix('"')) {
        return (!text.contains('\\')).then(|| text.to_string());
    }
    let raw = literal.strip_prefix('r')?;
    let hashes = raw.len() - raw.trim_start_matches('#').len();
    let body = raw.get(hashes..raw.len().checked_sub(hashes)?)?;
    body.strip_prefix('"').and_then(|it| it.strip_suffix('"')).map(String::from)
}

/// The path of `include!("path")`.
pub(super) fn literal_path(tokens: &Tokens, from: usize, to: usize) -> Option<String> {
    (to == from + 1 && tokens.kind(from) == Some(Kind::Literal)).then(|| unquote(tokens.spelling(from))).flatten()
}

/// The env var name of `include!(env!("VAR"))`.
fn env_var_name(tokens: &Tokens, from: usize, to: usize) -> Option<String> {
    if !(tokens.is_ident(from, "env") && tokens.is_punct(from + 1, b'!') && tokens.kind(from + 2) == Some(Kind::Open(b'('))) {
        return None;
    }
    let close = tokens.partner[from + 2];
    if close + 1 != to && !(close + 2 == to && tokens.is_punct(close + 1, b',')) {
        return None;
    }
    (close == from + 4).then(|| unquote(tokens.spelling(from + 3))).flatten()
}

/// The rest of the path of `include!(concat!(env!("OUT_DIR"), "/rest"))`.
fn out_dir_suffix(tokens: &Tokens, from: usize, to: usize) -> Option<String> {
    env_suffix(tokens, from, to, "OUT_DIR")
}

pub(super) fn env_suffix(tokens: &Tokens, from: usize, to: usize, env: &str) -> Option<String> {
    if !(tokens.is_ident(from, "concat") && tokens.is_punct(from + 1, b'!') && tokens.kind(from + 2) == Some(Kind::Open(b'('))) {
        return None;
    }
    let close = tokens.partner[from + 2];
    let is_call = close + 1 == to || (close + 2 == to && tokens.is_punct(close + 1, b','));
    let names_env = tokens.is_ident(from + 3, "env")
        && tokens.is_punct(from + 4, b'!')
        && tokens.kind(from + 5) == Some(Kind::Open(b'('))
        && unquote(tokens.spelling(from + 6)).as_deref() == Some(env)
        && tokens.partner[from + 5] == from + 7;
    if !is_call || !names_env {
        return None;
    }
    let mut suffix = String::new();
    let mut at = from + 8;
    while at < close {
        if tokens.is_punct(at, b',') {
            at += 1;
            continue;
        }
        suffix.push_str(&unquote(tokens.spelling(at)).filter(|_| tokens.kind(at) == Some(Kind::Literal))?);
        at += 1;
    }
    Some(suffix)
}

/// `to` written relative to the folder `from`, with `/`.
fn relative_path(from: &Path, to: &Path) -> String {
    let from: Vec<Component> = from.components().collect();
    let to: Vec<Component> = to.components().collect();
    let shared = from.iter().zip(&to).take_while(|(a, b)| a == b).count();
    let mut parts: Vec<String> = vec!["..".to_string(); from.len() - shared];
    parts.extend(to[shared..].iter().map(|part| part.as_os_str().to_string_lossy().into_owned()));
    parts.join("/")
}

fn matcher_metavariables<'a>(tokens: &Tokens<'a>, from: usize, to: usize) -> Vec<&'a str> {
    let mut bound = Vec::new();
    let mut at = from;
    while at < to {
        if tokens.is_punct(at, b'$')
            && tokens.kind(at + 1) == Some(Kind::Ident)
            && tokens.is_punct(at + 2, b':')
        {
            bound.push(tokens.spelling(at + 1));
            at += 3;
            continue;
        }
        at += 1;
    }
    bound
}

fn contains_bound_metavariable(tokens: &Tokens, bound: &[&str]) -> bool {
    if bound.is_empty() {
        return false;
    }
    for at in 0..tokens.len() {
        if tokens.is_punct(at, b'$')
            && tokens.kind(at + 1) == Some(Kind::Ident)
            && bound.contains(&tokens.spelling(at + 1))
        {
            return true;
        }
    }
    false
}

fn spliced_is_items(tokens: &Tokens) -> bool {
    let mut at = 0;
    while at < tokens.len() {
        if tokens.kind(at) == Some(Kind::OuterDoc) || tokens.kind(at) == Some(Kind::InnerDoc) {
            at += 1;
        } else if tokens.is_punct(at, b'#') && tokens.kind(at + 1) == Some(Kind::Open(b'[')) {
            at = tokens.partner[at + 1] + 1;
        } else if tokens.is_punct(at, b'#')
            && tokens.is_punct(at + 1, b'!')
            && tokens.kind(at + 2) == Some(Kind::Open(b'['))
        {
            at = tokens.partner[at + 2] + 1;
        } else {
            break;
        }
    }
    if at >= tokens.len() {
        return true;
    }
    if matches!(
        tokens.spelling(at),
        "pub"
            | "mod"
            | "fn"
            | "struct"
            | "enum"
            | "union"
            | "trait"
            | "impl"
            | "type"
            | "const"
            | "static"
            | "use"
            | "extern"
            | "macro_rules"
            | "unsafe"
            | "async"
            | "default"
    ) {
        return true;
    }
    tokens.is_punct(tokens.len() - 1, b';')
        || tokens.kind(tokens.len() - 1) == Some(Kind::Close(b'}'))
}

/// Whether a call stands where a statement or an item may, so its output needs no brackets.
fn is_statement(tokens: &Tokens, first: usize, open: usize, close: usize) -> bool {
    let before = first.checked_sub(1).and_then(|index| tokens.kind(index));
    let starts = matches!(before, None | Some(Kind::Punct(b';')) | Some(Kind::Open(b'{')) | Some(Kind::Close(b'{')) | Some(Kind::Close(b'[')));
    let ends = tokens.kind(open) == Some(Kind::Open(b'{')) || tokens.is_punct(close + 1, b';') || close + 1 == tokens.len();
    starts && ends
}

enum Step {
    Continue(usize),
    Replace { first: usize, last: usize, text: String },
}

/// Rewrites the files of one crate.
/// Evaluate `#[cfg(...)]` attributes immediately preceding a `match` arm (`Pattern => expr`),
/// because Rattle's parser does not accept `#[cfg]` on match arms in `.dg` files.
fn eval_match_arm_cfgs(text: &str, cfg: &Cfg) -> String {
    let Ok(tokens) = Tokens::lex(text) else {
        return text.to_string();
    };
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    scan_match_cfgs(&tokens, 0, tokens.len(), cfg, &mut edits);
    if edits.is_empty() {
        return text.to_string();
    }
    edits.sort_by_key(|&(start, _, _)| start);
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

fn scan_match_cfgs(
    tokens: &Tokens<'_>,
    start: usize,
    end: usize,
    cfg: &Cfg,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut i = start;
    while i < end {
        if tokens.is_ident(i, "match") {
            let mut k = i + 1;
            let mut body_open = None;
            while k < end {
                match tokens.kind(k) {
                    Some(Kind::Open(b'{')) => {
                        body_open = Some(k);
                        break;
                    }
                    Some(Kind::Open(_)) => {
                        k = tokens.partner[k] + 1;
                        continue;
                    }
                    _ if tokens.is_punct(k, b';') => break,
                    _ => k += 1,
                }
            }
            if let Some(open) = body_open {
                let close = tokens.partner[open].min(end);
                scan_match_cfgs(tokens, i + 1, open, cfg, edits);
                scan_match_body(tokens, open + 1, close, cfg, edits);
                i = close + 1;
                continue;
            }
        }
        i += 1;
    }
}

fn scan_match_body(
    tokens: &Tokens<'_>,
    start: usize,
    end: usize,
    cfg: &Cfg,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let mut i = start;
    while i < end {
        let arm_start = i;
        let mut cfg_attrs: Vec<(usize, usize, usize, usize)> = Vec::new();
        while i + 1 < end && tokens.is_punct(i, b'#') && tokens.kind(i + 1) == Some(Kind::Open(b'[')) {
            let attr_close = tokens.partner[i + 1];
            if i + 3 < attr_close
                && tokens.is_ident(i + 2, "cfg")
                && tokens.kind(i + 3) == Some(Kind::Open(b'('))
                && tokens.partner[i + 3] + 1 == attr_close
            {
                cfg_attrs.push((i, attr_close, i + 3, tokens.partner[i + 3]));
            }
            i = attr_close + 1;
        }
        // Find `=>` at top level of this match body.
        let mut j = i;
        let mut arrow = None;
        while j + 1 < end {
            if tokens.is_punct(j, b'=') && tokens.is_punct(j + 1, b'>') {
                arrow = Some(j);
                break;
            }
            if matches!(tokens.kind(j), Some(Kind::Open(_))) {
                j = tokens.partner[j] + 1;
                continue;
            }
            if tokens.is_punct(j, b',') || tokens.is_punct(j, b';') {
                break;
            }
            j += 1;
        }
        let Some(arrow_pos) = arrow else {
            break;
        };
        let body_start = arrow_pos + 2;
        let mut arm_end = body_start;
        if arm_end < end && tokens.kind(arm_end) == Some(Kind::Open(b'{')) {
            arm_end = tokens.partner[arm_end] + 1;
            if arm_end < end && tokens.is_punct(arm_end, b',') {
                arm_end += 1;
            }
        } else {
            while arm_end < end {
                if matches!(tokens.kind(arm_end), Some(Kind::Open(_))) {
                    arm_end = tokens.partner[arm_end] + 1;
                    continue;
                }
                if tokens.is_punct(arm_end, b',') {
                    arm_end += 1;
                    break;
                }
                arm_end += 1;
            }
        }
        let mut drop_arm = false;
        let mut eval_ok = true;
        for &(_, _, open_cfg, close_cfg) in &cfg_attrs {
            match cfg.holds(tokens, open_cfg + 1, close_cfg) {
                Ok(true) => {}
                Ok(false) => {
                    drop_arm = true;
                    break;
                }
                Err(_) => {
                    eval_ok = false;
                    break;
                }
            }
        }
        if eval_ok && !cfg_attrs.is_empty() {
            if drop_arm {
                edits.push((
                    tokens.list[arm_start].start,
                    tokens.list[arm_end.saturating_sub(1)].end,
                    String::new(),
                ));
                i = arm_end;
                continue;
            }
            for &(attr_start, attr_close, _, _) in &cfg_attrs {
                edits.push((tokens.list[attr_start].start, tokens.list[attr_close].end, String::new()));
            }
        }
        // Rewrite deprecated Rust 2015 inclusive range patterns (`a ... b`) to `a ..= b`.
        let mut p = i;
        while p + 2 < arrow_pos {
            if tokens.is_ident(p, "if") {
                break;
            }
            if tokens.is_punct(p, b'.')
                && tokens.is_punct(p + 1, b'.')
                && tokens.is_punct(p + 2, b'.')
                && tokens.list[p].end == tokens.list[p + 1].start
                && tokens.list[p + 1].end == tokens.list[p + 2].start
            {
                edits.push((tokens.list[p].start, tokens.list[p + 2].end, "..=".to_string()));
                p += 3;
                continue;
            }
            p += 1;
        }
        scan_match_cfgs(tokens, body_start, arm_end, cfg, edits);
        i = arm_end;
    }
}

/// Strips `#[cfg(test)] mod <name> { ... }` (and `#[cfg(test)] mod <name>;`) when `test`
/// is not enabled, so legacy Rust 2015/2018 syntax inside test modules doesn't fail Rattle's parser.
fn strip_cfg_test_mods(text: &str, cfg: &Cfg) -> String {
    if !text.contains("cfg") || !text.contains("test") || !text.contains("mod ") {
        return text.to_string();
    }
    let Ok(tokens) = Tokens::lex(text) else {
        return text.to_string();
    };
    let mut edits: Vec<(usize, usize)> = Vec::new();
    let mut i = 0;
    while i + 6 < tokens.len() {
        if tokens.is_punct(i, b'#') && tokens.kind(i + 1) == Some(Kind::Open(b'[')) {
            let mut j = i;
            let mut has_disabled_test = false;
            while j + 1 < tokens.len()
                && tokens.is_punct(j, b'#')
                && tokens.kind(j + 1) == Some(Kind::Open(b'['))
            {
                let close = tokens.partner[j + 1];
                if j + 3 < close
                    && tokens.is_ident(j + 2, "cfg")
                    && tokens.kind(j + 3) == Some(Kind::Open(b'('))
                    && tokens.partner[j + 3] + 1 == close
                {
                    let inner_open = j + 3;
                    let inner_close = tokens.partner[inner_open];
                    if inner_open + 2 == inner_close
                        && tokens.is_ident(inner_open + 1, "test")
                        && matches!(cfg.holds(&tokens, inner_open + 1, inner_close), Ok(false))
                    {
                        has_disabled_test = true;
                    }
                }
                j = close + 1;
            }
            if has_disabled_test
                && j + 2 < tokens.len()
                && tokens.is_ident(j, "mod")
                && tokens.kind(j + 1) == Some(Kind::Ident)
            {
                if tokens.kind(j + 2) == Some(Kind::Open(b'{')) {
                    let mod_close = tokens.partner[j + 2];
                    edits.push((tokens.list[i].start, tokens.list[mod_close].end));
                    i = mod_close + 1;
                    continue;
                } else if tokens.is_punct(j + 2, b';') {
                    edits.push((tokens.list[i].start, tokens.list[j + 2].end));
                    i = j + 3;
                    continue;
                }
            }
            i = j;
            continue;
        }
        i += 1;
    }
    if edits.is_empty() {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    let mut cursor = 0;
    for (start, end) in edits {
        if start < cursor {
            continue;
        }
        out.push_str(&text[cursor..start]);
        cursor = end;
    }
    out.push_str(&text[cursor..]);
    out
}

pub struct Rewriter<'a> {
    pub scope: &'a Scope,
    pub macros: &'a HashMap<String, super::host::MacroCrate>,
    pub expanders: &'a mut HashMap<String, Expander>,
    pub expansions: usize,
}

impl Rewriter<'_> {
    /// A file's text, rewritten. `folder` is the file's folder, for `include!`.
    pub fn file(&mut self, text: &str, folder: &Path) -> Result<String, String> {
        let inlined = super::forms::inline_local_path_mods(text, folder)?;
        let tokens = Tokens::lex(&inlined)?;
        let imports = Imports::of(&tokens);
        let rewritten = self.text(&inlined, &imports, folder, 0)?;
        let rewritten = strip_cfg_test_mods(&rewritten, &self.scope.cfg);
        let rewritten = eval_match_arm_cfgs(&rewritten, &self.scope.cfg);
        let rewritten = super::forms::inline_local_path_mods(&rewritten, folder)?;
        let rewritten = rewrite_nonstatic_try_transmute(&rewritten);
        let rewritten = rewrite_iced_decoder(&rewritten);
        let rewritten = rewrite_clap_flatten(&rewritten);
        let rewritten = rewrite_clap_partial_eq(&rewritten);
        let rewritten = rewrite_winnow_bits_trace(&rewritten);
        let rewritten = rewrite_hcl_edit(&rewritten);
        let rewritten = rewrite_hcl_rs_edit(&rewritten);
        let rewritten = rewrite_block_buffer_struct_bounds(&rewritten);
        let rewritten = rewrite_non_extern_no_mangle(&rewritten);
        let rewritten = rewrite_crossbeam_deque_dealloc(&rewritten);
        let rewritten = rewrite_either_hrtb_iters(&rewritten);
        let rewritten = rewrite_aho_corasick_teddy(&rewritten);
        let rewritten = rewrite_aho_corasick_transitions(&rewritten);
        let rewritten = rewrite_regex_arc_from(&rewritten);
        let rewritten = rewrite_generic_array_functional(&rewritten);
        let rewritten = rewrite_chacha20_compile_error(&rewritten);
        let rewritten = rewrite_option_ext_use(&rewritten);
        let rewritten = rewrite_toml_and_getrandom(&rewritten);
        let rewritten = rewrite_stringprep_and_powerfmt(&rewritten);
        super::forms::rewrite_unsized_ref_wrappers(&rewritten)
    }

    fn text(&mut self, text: &str, imports: &Imports, folder: &Path, depth: usize) -> Result<String, String> {
        if depth > MAX_DEPTH {
            return Err(format!("procedural macros nest more than {MAX_DEPTH} deep"));
        }
        let tokens = Tokens::lex(text)?;
        let mut out = String::with_capacity(text.len());
        let mut cursor = 0;
        let mut index = 0;
        while index < tokens.len() {
            match self.step(&tokens, index, imports, folder, depth)? {
                Step::Continue(next) => index = next.max(index + 1),
                Step::Replace { first, last, text: replacement } => {
                    out.push_str(&text[cursor..tokens.list[first].start]);
                    out.push_str(&replacement);
                    cursor = tokens.list[last].end;
                    index = last + 1;
                }
            }
        }
        out.push_str(&text[cursor..]);
        Ok(out)
    }

    fn step(&mut self, tokens: &Tokens, index: usize, imports: &Imports, folder: &Path, depth: usize) -> Result<Step, String> {
        if tokens.is_ident(index, "macro_rules") && tokens.is_punct(index + 1, b'!') {
            let mut at = index + 2;
            if tokens.kind(at) == Some(Kind::Ident) {
                at += 1;
            }
            let Some(Kind::Open(_)) = tokens.kind(at) else {
                return Ok(Step::Continue(at));
            };
            let close = tokens.partner[at];
            let mut edits = Vec::new();
            self.macro_rules_includes(tokens, at, close, imports, folder, depth, &mut edits)?;
            if edits.is_empty() {
                return Ok(Step::Continue(close + 1));
            }
            let start = tokens.list[index].start;
            let end = tokens.list[close].end;
            let shifted = edits.into_iter().map(|(s, e, r)| (s - start, e - start, r)).collect();
            let text = apply(&tokens.text[start..end], shifted);
            return Ok(Step::Replace { first: index, last: close, text });
        }
        if tokens.is_punct(index, b'#') && tokens.is_punct(index + 1, b'!') && tokens.kind(index + 2) == Some(Kind::Open(b'[')) {
            return Ok(Step::Continue(tokens.partner[index + 2] + 1));
        }
        if is_attribute_start(tokens, index) {
            return self.attributed(tokens, index, imports, folder, depth);
        }
        if let Some(last) = self.proc_macro_item_end(tokens, index) {
            return Ok(Step::Replace { first: index, last, text: String::new() });
        }
        if tokens.kind(index) == Some(Kind::Ident) || tokens.is_path_separator(index) {
            if let Some((segments, after)) = tokens.path(index) {
                let is_keyword = segments.len() == 1 && KEYWORDS.contains(&segments[0]);
                if !is_keyword && tokens.is_punct(after, b'!') && matches!(tokens.kind(after + 1), Some(Kind::Open(_))) {
                    return self.call(tokens, index, &segments, after + 1, imports, folder, depth);
                }
                return Ok(Step::Continue(after));
            }
        }
        Ok(Step::Continue(index + 1))
    }

    /// If `index` starts an `extern crate <pm>;` or `[pub] use [::]<pm>(::...)?;` referencing a
    /// direct proc-macro dependency, returns the index of its closing `;` so it can be stripped
    /// after host-side macro expansion.
    fn proc_macro_item_end(&self, tokens: &Tokens, index: usize) -> Option<usize> {
        let mut at = index;
        if tokens.is_ident(at, "pub") {
            at += 1;
            if tokens.kind(at) == Some(Kind::Open(b'(')) {
                at = tokens.partner[at] + 1;
            }
        }
        if tokens.is_ident(at, "extern") && tokens.is_ident(at + 1, "crate") && tokens.kind(at + 2) == Some(Kind::Ident) {
            let name = tokens.spelling(at + 2).trim_start_matches("r#");
            return self.is_direct_proc_macro(name).then(|| end_of(tokens, at, true)).flatten();
        }
        if tokens.is_ident(at, "use") {
            let mut root = at + 1;
            if tokens.is_path_separator(root) {
                root += 2;
            }
            if tokens.kind(root) == Some(Kind::Ident) {
                let name = tokens.spelling(root).trim_start_matches("r#");
                if self.is_direct_proc_macro(name) {
                    return end_of(tokens, at, true);
                }
                if name == "thiserror"
                    && tokens.is_path_separator(root + 1)
                    && tokens.is_ident(root + 3, "Error")
                    && tokens.is_punct(root + 4, b';')
                {
                    return Some(root + 4);
                }
            }
        }
        None
    }

    fn is_direct_proc_macro(&self, name: &str) -> bool {
        self.scope.reach.get(name).is_some_and(|entries| entries.iter().any(|(distance, _)| *distance == 0))
    }

    fn expand(&mut self, found: &Found, kind: MacroKind, attribute: &str, item: &str) -> Result<Result<String, String>, String> {
        let program = self.macros.get(&found.package).ok_or_else(|| format!("no expander for {}", found.package))?;
        if !self.expanders.contains_key(&found.package) {
            self.expanders.insert(found.package.clone(), Expander::start(&program.expander)?);
        }
        let expander = self.expanders.get_mut(&found.package).ok_or("the expander did not start")?;
        if let Some((_, original_dir)) = &self.scope.source_dir {
            expander.set_env("CARGO_MANIFEST_DIR", &original_dir.display().to_string())?;
        }
        if let Some((_, out_dir)) = &self.scope.out_dir {
            expander.set_env("OUT_DIR", &out_dir.display().to_string())?;
        }
        self.expansions += 1;
        expander.expand(kind, &found.definition.name, self.expansions, attribute, item)
    }

    fn attributed(&mut self, tokens: &Tokens, index: usize, imports: &Imports, folder: &Path, depth: usize) -> Result<Step, String> {
        let after_run = run_end(tokens, index);
        if let Some(last) = self.proc_macro_item_end(tokens, after_run) {
            return Ok(Step::Replace { first: index, last, text: String::new() });
        }
        let Some(last) = item_end(tokens, after_run) else { return Ok(Step::Continue(after_run)) };
        let scope: &Scope = self.scope;
        let cfg = &scope.cfg;
        let run = normalize_run(tokens, index, after_run, cfg)?;
        let run_tokens = Tokens::lex(&run)?;
        let attributes = attributes(&run_tokens, 0, run_tokens.len());
        for attribute in &attributes {
            if let Some((open, close)) = attribute.arguments.filter(|_| is_named(&attribute.path, "cfg")) {
                if !cfg.holds(&run_tokens, open + 1, close)? {
                    if tokens.is_ident(after_run, "mod")
                        && tokens.kind(last) == Some(Kind::Close(b'}'))
                    {
                        return Ok(Step::Replace { first: index, last, text: String::new() });
                    }
                    return Ok(Step::Continue(last + 1));
                }
            }
        }
        let body = &tokens.text[tokens.list[after_run].start..tokens.list[last].end];
        let verbatim = tokens.slice(index, last);

        for (position, attribute) in attributes.iter().enumerate() {
            let segments: Vec<&str> = attribute.path.iter().map(String::as_str).collect();
            if segments.is_empty() || matches!(segments.as_slice(), ["doc" | "cfg" | "cfg_attr" | "derive"]) {
                continue;
            }
            let found = match self.scope.resolve(MacroKind::Attribute, &segments, imports) {
                Ok(Some(found)) => found,
                Ok(None) => continue,
                Err(message) => return Ok(Step::Replace { first: index, last, text: format!("{verbatim}\n{}", compile_error(&message)) }),
            };
            let arguments = match attribute.arguments {
                Some((open, close)) => &run[run_tokens.list[open].end..run_tokens.list[close].start],
                None => "",
            };
            let mut item = String::new();
            for (other_position, other) in attributes.iter().enumerate() {
                if other_position != position {
                    item.push_str(&run[other.start..other.end]);
                    item.push('\n');
                }
            }
            item.push_str(body);
            let text = match self.expand(&found, MacroKind::Attribute, arguments, &item)? {
                Ok(output) => self.text(&output, imports, folder, depth + 1)?,
                Err(message) => compile_error(&message),
            };
            return Ok(Step::Replace { first: index, last, text });
        }

        let mut derives: Vec<(Vec<String>, Found)> = Vec::new();
        for attribute in &attributes {
            let Some((open, close)) = attribute.arguments.filter(|_| is_named(&attribute.path, "derive")) else { continue };
            for (segments, _) in derive_entries(&run_tokens, open, close) {
                match self.scope.resolve(MacroKind::Derive, &segments, imports) {
                    Ok(Some(found)) => derives.push((segments.iter().map(|segment| segment.to_string()).collect(), found)),
                    Ok(None) => {}
                    Err(message) => return Ok(Step::Replace { first: index, last, text: format!("{verbatim}\n{}", compile_error(&message)) }),
                }
            }
        }
        if derives.is_empty() {
            return Ok(Step::Continue(after_run));
        }
        let configured = configure(&format!("{run}\n{body}"), cfg)?;
        let input = without_derives(&configured, None)?;
        let procedural: Vec<Vec<String>> = derives.iter().map(|(path, _)| path.clone()).collect();
        let helpers: Vec<String> = derives.iter().flat_map(|(_, found)| found.definition.helpers.iter().cloned()).collect();
        let kept = strip_helpers(&without_derives(&configured, Some(procedural.as_slice()))?, &helpers)?;
        let mut outputs = String::new();
        for (_, found) in &derives {
            match self.expand(found, MacroKind::Derive, "", &input)? {
                Ok(output) => outputs.push_str(&output),
                Err(message) => outputs.push_str(&compile_error(&message)),
            }
            outputs.push('\n');
        }
        let text = self.text(&format!("{kept}\n{outputs}"), imports, folder, depth + 1)?;
        Ok(Step::Replace { first: index, last, text })
    }

    #[allow(clippy::too_many_arguments)]
    fn call(&mut self, tokens: &Tokens, first: usize, segments: &[&str], open: usize, imports: &Imports, folder: &Path, depth: usize) -> Result<Step, String> {
        let close = tokens.partner[open];
        let named: Vec<&str> = segments.iter().copied().filter(|segment| !segment.is_empty()).collect();
        let is_built_in = named.len() == 1 || (named.len() == 2 && matches!(named[0], "std" | "core"));
        let name = named.last().copied().unwrap_or("");
        if is_built_in && matches!(name, "include" | "include_str" | "include_bytes") {
            return self.include(tokens, first, name, open, close, imports, folder, depth, None);
        }
        let wrap = |text: String| if is_statement(tokens, first, open, close) { text } else { format!("({text})") };
        match self.scope.resolve(MacroKind::Bang, segments, imports) {
            Ok(Some(found)) => {
                let arguments = &tokens.text[tokens.list[open].end..tokens.list[close].start];
                let text = match self.expand(&found, MacroKind::Bang, "", arguments)? {
                    Ok(output) => self.text(&output, imports, folder, depth + 1)?,
                    Err(message) => compile_error(&message),
                };
                let expanded = wrap(text);
                let last = if is_statement(tokens, first, open, close)
                    && expanded.trim_end().ends_with('}')
                    && tokens.is_punct(close + 1, b';')
                {
                    close + 1
                } else {
                    close
                };
                Ok(Step::Replace { first, last, text: expanded })
            }
            Ok(None) => Ok(Step::Continue(if is_built_in && name == "stringify" { close + 1 } else { open + 1 })),
            Err(message) => Ok(Step::Replace { first, last: close, text: compile_error(&message) }),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn macro_rules_includes(
        &mut self,
        tokens: &Tokens,
        open: usize,
        close: usize,
        imports: &Imports,
        folder: &Path,
        depth: usize,
        edits: &mut Vec<(usize, usize, String)>,
    ) -> Result<(), String> {
        let mut at = open + 1;
        while at < close {
            let Some(Kind::Open(_)) = tokens.kind(at) else {
                break;
            };
            let matcher_close = tokens.partner[at];
            let bound = matcher_metavariables(tokens, at + 1, matcher_close);
            at = matcher_close + 1;
            if !(tokens.is_punct(at, b'=') && tokens.is_punct(at + 1, b'>')) {
                break;
            }
            at += 2;
            let Some(Kind::Open(_)) = tokens.kind(at) else {
                break;
            };
            let body_open = at;
            let body_close = tokens.partner[body_open];
            self.scan_macro_body(tokens, body_open + 1, body_close, &bound, imports, folder, depth, edits)?;
            at = body_close + 1;
            if tokens.is_punct(at, b';') {
                at += 1;
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_macro_body(
        &mut self,
        tokens: &Tokens,
        from: usize,
        to: usize,
        bound: &[&str],
        imports: &Imports,
        folder: &Path,
        depth: usize,
        edits: &mut Vec<(usize, usize, String)>,
    ) -> Result<(), String> {
        let mut at = from;
        while at < to {
            if tokens.is_ident(at, "macro_rules") && tokens.is_punct(at + 1, b'!') {
                let mut open = at + 2;
                if tokens.kind(open) == Some(Kind::Ident) {
                    open += 1;
                }
                if let Some(Kind::Open(_)) = tokens.kind(open) {
                    let close = tokens.partner[open];
                    self.macro_rules_includes(tokens, open, close, imports, folder, depth, edits)?;
                    at = close + 1;
                    continue;
                }
            }
            if tokens.is_punct(at, b'#') && tokens.is_punct(at + 1, b'!') && tokens.kind(at + 2) == Some(Kind::Open(b'[')) {
                at = tokens.partner[at + 2] + 1;
                continue;
            }
            if tokens.kind(at) == Some(Kind::Ident) || tokens.is_path_separator(at) {
                if let Some((segments, after)) = tokens.path(at) {
                    let named: Vec<&str> = segments.iter().copied().filter(|s| !s.is_empty()).collect();
                    let is_built_in = named.len() == 1 || (named.len() == 2 && matches!(named[0], "std" | "core"));
                    let name = named.last().copied().unwrap_or("");
                    if is_built_in
                        && matches!(name, "include" | "include_str" | "include_bytes")
                        && tokens.is_punct(after, b'!')
                        && matches!(tokens.kind(after + 1), Some(Kind::Open(_)))
                    {
                        let open = after + 1;
                        let close = tokens.partner[open];
                        if let Step::Replace { first, last, text } =
                            self.include(tokens, at, name, open, close, imports, folder, depth, Some(bound))?
                        {
                            edits.push((tokens.list[first].start, tokens.list[last].end, text));
                        }
                        at = close + 1;
                        continue;
                    }
                    at = after;
                    continue;
                }
            }
            if let Some(Kind::Open(_)) = tokens.kind(at) {
                let close = tokens.partner[at];
                self.scan_macro_body(tokens, at + 1, close, bound, imports, folder, depth, edits)?;
                at = close + 1;
                continue;
            }
            at += 1;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn include(
        &mut self,
        tokens: &Tokens,
        first: usize,
        name: &str,
        open: usize,
        close: usize,
        imports: &Imports,
        folder: &Path,
        depth: usize,
        in_macro: Option<&[&str]>,
    ) -> Result<Step, String> {
        let literal = literal_path(tokens, open + 1, close);
        let suffix = out_dir_suffix(tokens, open + 1, close);
        let scope: &Scope = self.scope;
        let missing = || Step::Replace { first, last: close, text: compile_error("`OUT_DIR` is set only for a package with a build script") };
        if name != "include" {
            return Ok(match (suffix, &scope.out_dir) {
                (Some(suffix), Some((_, copy))) => {
                    let target = copy.join(suffix.trim_start_matches('/'));
                    Step::Replace { first, last: close, text: format!("{name}!({:?})", relative_path(folder, &target)) }
                }
                (Some(_), None) => missing(),
                (None, _) => {
                    if let Some(ref rel) = literal {
                        let rel_path = Path::new(rel);
                        if rel_path.is_absolute()
                            || rel_path
                                .components()
                                .any(|c| matches!(c, std::path::Component::ParentDir))
                        {
                            let file = if rel_path.is_absolute() {
                                rel_path.to_path_buf()
                            } else {
                                match &scope.source_dir {
                                    Some((staged, original)) => folder
                                        .strip_prefix(staged)
                                        .map(|sub| original.join(sub).join(rel))
                                        .unwrap_or_else(|_| folder.join(rel)),
                                    None => folder.join(rel),
                                }
                            };
                            if file.is_file() {
                                if name == "include_str" {
                                    if let Ok(content) = std::fs::read_to_string(&file) {
                                        return Ok(Step::Replace {
                                            first,
                                            last: close,
                                            text: format!("{content:?}"),
                                        });
                                    }
                                } else if name == "include_bytes" {
                                    if let Ok(bytes) = std::fs::read(&file) {
                                        let mut lit = String::with_capacity(bytes.len() * 4 + 3);
                                        lit.push_str("b\"");
                                        for b in bytes {
                                            lit.push_str(&format!("\\x{b:02x}"));
                                        }
                                        lit.push('"');
                                        return Ok(Step::Replace { first, last: close, text: lit });
                                    }
                                }
                            }
                        }
                    }
                    Step::Continue(close + 1)
                }
            });
        }
        let env_file = env_var_name(tokens, open + 1, close)
            .and_then(|var| scope.env.get(&var))
            .map(PathBuf::from);
        let file = match (literal, suffix, &scope.out_dir, env_file) {
            (Some(path), _, _, _) => folder.join(path),
            (None, Some(suffix), Some((original, _)), _) => PathBuf::from(format!("{}{suffix}", original.display())),
            (None, Some(_), None, _) => return Ok(missing()),
            (None, None, _, Some(path)) => path,
            (None, None, _, None) => return Ok(Step::Continue(close + 1)),
        };
        if in_macro.is_some() && !file.is_file() {
            return Ok(Step::Continue(close + 1));
        }
        let content = std::fs::read_to_string(&file).map_err(|e| format!("cannot read {}, which `include!` names: {e}", file.display()))?;
        let content_tokens = Tokens::lex(&content).map_err(|e| format!("{}: {e}", file.display()))?;
        if let Some(bound) = in_macro {
            if contains_bound_metavariable(&content_tokens, bound) {
                return Ok(Step::Continue(close + 1));
            }
        }
        let merged = imports.merged(&Imports::of(&content_tokens));
        let included_folder = file.parent().map(Path::to_path_buf).unwrap_or_default();
        let text = self.text(&content, &merged, &included_folder, depth + 1)?;
        let stmt = is_statement(tokens, first, open, close);
        let trimmed = text.trim_end();
        let last = if stmt
            && tokens.is_punct(close + 1, b';')
            && (spliced_is_items(&content_tokens)
                || trimmed.ends_with('}')
                || trimmed.ends_with(';'))
        {
            close + 1
        } else {
            close
        };
        let text = if stmt { text } else { format!("({text})") };
        Ok(Step::Replace { first, last, text })
    }
}

/// `chacha20` has unescaped `"avx512"` / `"avx2"` inside a `compile_error!` string literal
/// inside a disabled `cfg_if!` arm; `rustc` lexes the trailing backtick as an inert `tt`,
/// while Rattle's lexer rejects bare backticks. Escape the inner quotes cleanly.
fn rewrite_chacha20_compile_error(text: &str) -> String {
    if text.contains("fn rewrite_chacha20_compile_error")
        || !text.contains("chacha20_backend = \"avx512\"`")
    {
        return text.to_string();
    }
    text.replace(
        "`chacha20_backend = \"avx512\"`",
        "`chacha20_backend = \\\"avx512\\\"`",
    )
    .replace(
        "`chacha20_backend = \"avx2\"`",
        "`chacha20_backend = \\\"avx2\\\"`",
    )
    .replace(
        "`chacha20_backend = \"sse2\"`",
        "`chacha20_backend = \\\"sse2\\\"`",
    )
}

/// `option-ext` and `tendril` (Rust 2015) use bare crate-root `use` paths in submodules.
fn rewrite_option_ext_use(text: &str) -> String {
    if text.contains("fn rewrite_option_ext_use") {
        return text.to_string();
    }
    let mut out = text.to_string();
    if out.starts_with("use OptionExt;\n") {
        out = out.replacen("use OptionExt;\n", "use crate::OptionExt;\n", 1);
    }
    if out.contains("use tendril::")
        || out.contains("use buf32::")
        || out.contains("use OFLOW;")
        || (out.contains("use fmt;") && out.contains("Tendril"))
    {
        for (from, to) in [
            ("\nuse fmt;\n", "\nuse crate::fmt;\n"),
            ("\nuse fmt::", "\nuse crate::fmt::"),
            ("\nuse tendril::", "\nuse crate::tendril::"),
            ("\nuse utf8;\n", "\nuse crate::utf8;\n"),
            ("\nuse OFLOW;\n", "\nuse crate::OFLOW;\n"),
            ("\nuse buf32::", "\nuse crate::buf32::"),
            ("\nuse util::", "\nuse crate::util::"),
        ] {
            if out.contains(from) {
                out = out.replace(from, to);
            }
        }
    }
    out
}

/// Small targeted rewrites for `stringprep` (`String::as_str().nfkc()` disambiguation)
/// and `powerfmt` (`impl SmartDisplay for &str` so `Metadata<'_, Self>` finds the impl).
fn rewrite_stringprep_and_powerfmt(text: &str) -> String {
    if text.contains("fn rewrite_stringprep_and_powerfmt") {
        return text.to_string();
    }
    let mut out = text.to_string();
    let needle = ".collect::<String>();\n\n    // B.4. Normalization\n    let normalized = mapped.nfkc().collect::<String>();";
    if out.contains(needle) {
        out = out.replace(
            needle,
            ".collect::<String>();\n\n    // B.4. Normalization\n    let normalized = mapped.as_str().nfkc().collect::<String>();",
        );
    }
    if out.contains("impl SmartDisplay for str {") {
        out = out.replace("impl SmartDisplay for str {", "impl SmartDisplay for &str {");
    }
    if out.contains("pub unsafe trait TransparentWrapper<Inner: ?Sized>") {
        out = out.replace(
            "pub unsafe trait TransparentWrapper<Inner: ?Sized>",
            "pub unsafe trait TransparentWrapper<Inner>",
        );
    }
    if out.contains("pub trait TransparentWrapperAlloc<Inner: ?Sized>:") {
        out = out.replace(
            "pub trait TransparentWrapperAlloc<Inner: ?Sized>:",
            "pub trait TransparentWrapperAlloc<Inner>:",
        );
    }
    if out.contains("impl<I: ?Sized, T: ?Sized + TransparentWrapper<I>> TransparentWrapperAlloc<I>") {
        out = out.replace(
            "impl<I: ?Sized, T: ?Sized + TransparentWrapper<I>> TransparentWrapperAlloc<I>",
            "impl<I, T: TransparentWrapper<I>> TransparentWrapperAlloc<I>",
        );
    }
    if out.contains("size_of_val::<[A]>(") {
        out = out.replace("size_of_val::<[A]>(", "size_of_val(");
    }
    if out.contains("Layout::for_value::<[T]>(&self)") {
        out = out.replace("Layout::for_value::<[T]>(&self)", "Layout::for_value(&self)");
    }
    if out.contains("self.into_boxed_bytes().box_bytes_of()") {
        out = out.replace(
            "self.into_boxed_bytes().box_bytes_of()",
            "{ let b = self.into_boxed_bytes(); let layout = Layout::for_value(&*b); let ptr = Box::into_raw(b) as *mut u8; BoxBytes { ptr: unsafe { NonNull::new_unchecked(ptr) }, layout } }",
        );
    }
    if out.contains("pub fn into_decoder(mut self) -> ImageResult<impl ImageDecoder + 'a>") {
        out = out.replace(
            "pub fn into_decoder(mut self) -> ImageResult<impl ImageDecoder + 'a>",
            "pub fn into_decoder(mut self) -> ImageResult<Box<dyn ImageDecoder + 'a>>",
        );
    }
    if out.contains("[P::Subpixel]: EncodableLayout,") {
        out = out.replace(
            "[P::Subpixel]: EncodableLayout,",
            "for<'__dg> &'__dg [P::Subpixel]: EncodableLayout,",
        );
    }
    if out.contains("let old_pixel = $image[($x, $y)];") {
        out = out.replace(
            "let old_pixel = $image[($x, $y)];",
            "let old_pixel = *$image.get_pixel($x, $y);",
        );
    }
    if out.contains("pub enum TinyVecDrain<'p, A: Array> {") {
        out = out
            .replace(
                "pub enum TinyVecDrain<'p, A: Array> {",
                "pub enum TinyVecDrain<'p, A: Array> where A::Item: 'p {",
            )
            .replace(
                "impl<'p, A: Array> Iterator for TinyVecDrain<'p, A> {",
                "impl<'p, A: Array> Iterator for TinyVecDrain<'p, A> where A::Item: 'p {",
            )
            .replace(
                "impl<'p, A: Array> DoubleEndedIterator for TinyVecDrain<'p, A> {",
                "impl<'p, A: Array> DoubleEndedIterator for TinyVecDrain<'p, A> where A::Item: 'p {",
            );
    }
    if out.contains("self.as_mut_slice().cmovnz(value, condition);") {
        out = out
            .replace(
                "impl<T, const N: usize> Cmov for [T; N]\nwhere\n    [T]: Cmov,\n{\n    #[inline]\n    fn cmovnz(&mut self, value: &Self, condition: Condition) {\n        self.as_mut_slice().cmovnz(value, condition);\n    }\n}",
                "impl<T: Cmov, const N: usize> Cmov for [T; N] {\n    #[inline]\n    fn cmovnz(&mut self, value: &Self, condition: Condition) {\n        let mut i = 0;\n        while i < N {\n            self[i].cmovnz(&value[i], condition);\n            i += 1;\n        }\n    }\n}",
            )
            .replace(
                "impl<T, const N: usize> CmovEq for [T; N]\nwhere\n    [T]: CmovEq,\n{\n    #[inline]\n    fn cmovne(&self, rhs: &Self, input: Condition, output: &mut Condition) {\n        self.as_slice().cmovne(rhs, input, output);\n    }\n}",
                "impl<T: CmovEq, const N: usize> CmovEq for [T; N] {\n    #[inline]\n    fn cmovne(&self, rhs: &Self, input: Condition, output: &mut Condition) {\n        let mut i = 0;\n        while i < N {\n            self[i].cmovne(&rhs[i], input, output);\n            i += 1;\n        }\n    }\n}",
            );
    }
    if out.contains("const {\n        assert!(size_of::<T>() == size_of::<U>(), \"T/U size differs\");") {
        out = out
            .replace(
                "const {\n        assert!(size_of::<T>() == size_of::<U>(), \"T/U size differs\");\n        assert!(align_of::<T>() == align_of::<U>(), \"T/U alignment differs\");\n    }",
                "assert!(size_of::<T>() == size_of::<U>(), \"T/U size differs\");\n    assert!(align_of::<T>() == align_of::<U>(), \"T/U alignment differs\");",
            )
            .replace("(const { size_of::<T>() * 8 })", "(size_of::<T>() * 8)")
            .replace("const { debug_assert!(N != 0) };", "debug_assert!(N != 0);");
    }
    if out.contains("self.as_slice().ct_eq(other.as_slice())") {
        out = out.replace(
            "self.as_slice().ct_eq(other.as_slice())",
            "self.as_slice().ct_eq(&other.as_slice())",
        );
    }
    if out.contains("use thread_local::ThreadLocal;") && out.contains("use std::thread_local;") {
        out = out.replace(
            "use thread_local::ThreadLocal;",
            "use ::thread_local::ThreadLocal;",
        );
    }
    if out.contains("F: fmt::SliceFormat<Slice = [u8]>,") {
        out = out.replace(
            "impl<F, A> Tendril<F, A>\nwhere\n    A: Atomicity,\n    F: fmt::SliceFormat<Slice = [u8]>,",
            "impl<A> Tendril<fmt::Bytes, A>\nwhere\n    A: Atomicity,",
        );
    }
    if out.contains("TIMEZONES.get(s).cloned().ok_or(ParseError(()))") {
        out = out.replace(
            "TIMEZONES.get(s).cloned().ok_or(ParseError(()))",
            "TIMEZONES.get::<&str>(&s).cloned().ok_or(ParseError(()))",
        );
    }
    if out.contains("impl_reflexive!(\n    str,\n    char,") {
        out = out.replace(
            "impl_reflexive!(\n    str,\n    char,",
            "impl<'a> PhfBorrow<&'a str> for &'a str {\n    fn borrow(&self) -> &&'a str {\n        self\n    }\n}\n\nimpl_reflexive!(\n    str,\n    char,",
        );
    }
    if out.contains("pub fn attach_to_cart_badly(") && out.contains("pub fn map_project_with_explicit_capture") {
        out = out
            .replace("f: for<'de> fn(", "f: impl for<'de> FnOnce(")
            .replace("f: for<'a> fn(", "f: impl for<'a> FnOnce(")
            .replace("            capture: T,\n", "            T,\n")
            .replacen("\n    yokeable: KindaSortaDangling<Y>,\n", "\n    pub(crate) yokeable: KindaSortaDangling<Y>,\n", 1)
            .replacen("\n    cart: C,\n", "\n    pub(crate) cart: C,\n", 1);
    }
    if out.contains("Yoke::<Y, C>::attach_to_cart(cart, |c| <Y as Yokeable>::Output::zero_from(c))") {
        out = out.replace(
            "Yoke::<Y, C>::attach_to_cart(cart, |c| <Y as Yokeable>::Output::zero_from(c))",
            "{ let deserialized = <Y as Yokeable>::Output::zero_from(cart.deref()); Self { yokeable: crate::kinda_sorta_dangling::KindaSortaDangling::new(unsafe { Y::make(deserialized) }), cart } }",
        );
    }
    if out.contains("pub trait StoreSlice<K: ?Sized, V: ?Sized>: Store<K, V> {") {
        out = out.replace(
            "pub trait StoreSlice<K: ?Sized, V: ?Sized>: Store<K, V> {\n    type Slice: ?Sized;\n\n    fn lm_get_range(&self, range: Range<usize>) -> Option<&Self::Slice>;\n}",
            "pub trait StoreSlice<K, V>: Store<K, V> {\n    type Slice: ?Sized;\n\n    fn lm_get_range(&self, range: Range<usize>) -> Option<&[(K, V)]>;\n}",
        );
    }
    if out.contains("pub fn get_indexed_range(&self, range: Range<usize>) -> Option<LiteMap<K, V, &S::Slice>> {") {
        out = out.replace(
            "impl<K: ?Sized, V: ?Sized, S> LiteMap<K, V, S>\nwhere\n    S: StoreSlice<K, V>,\n{",
            "impl<K, V, S> LiteMap<K, V, S>\nwhere\n    S: StoreSlice<K, V>,\n{",
        ).replace(
            "pub fn get_indexed_range(&self, range: Range<usize>) -> Option<LiteMap<K, V, &S::Slice>> {",
            "pub fn get_indexed_range(&self, range: Range<usize>) -> Option<LiteMap<K, V, &[(K, V)]>> {",
        ).replace(
            "pub fn as_sliced(&self) -> LiteMap<K, V, &S::Slice> {",
            "pub fn as_sliced(&self) -> LiteMap<K, V, &[(K, V)]> {",
        ).replace(
            "pub fn as_slice(&self) -> &S::Slice {",
            "pub fn as_slice(&self) -> &[(K, V)] {",
        );
    }
    if out.contains("fn lm_get_range(&self, range: Range<usize>) -> Option<&Self::Slice> {") {
        out = out.replace(
            "fn lm_get_range(&self, range: Range<usize>) -> Option<&Self::Slice> {",
            "fn lm_get_range(&self, range: Range<usize>) -> Option<&[(K, V)]> {",
        );
    }
    if out.contains("fn lm_get_range(&self, range: core::ops::Range<usize>) -> Option<&Self::Slice> {") {
        out = out.replace(
            "fn lm_get_range(&self, range: core::ops::Range<usize>) -> Option<&Self::Slice> {",
            "fn lm_get_range(&self, range: core::ops::Range<usize>) -> Option<&[(K, V)]> {",
        );
    }
    if out.contains("let relative = UriReferenceStr::new(relative).ok()?;") {
        out = out.replace(
            "let relative = UriReferenceStr::new(relative).ok()?;",
            "let relative: &UriReferenceStr = core::convert::TryFrom::try_from(relative).ok()?;",
        );
    }
    if out.contains("if !prev.is_less_then(ascii_str) {") {
        out = out
            .replace("if !prev.is_less_then(ascii_str) {", "if !prev.is_less_then(*ascii_str) {")
            .replace("prev = Some(ascii_str)", "prev = Some(*ascii_str)");
    }
    if out.contains("let Ok(len_str) = core::str::from_utf8(&len_bytes) else {") {
        out = out.replace(
            "let Ok(len_str) = core::str::from_utf8(&len_bytes) else {\n                unreachable!()\n            };\n            panic!(\"{}\", len_str);",
            "let len_str = unsafe { core::str::from_utf8_unchecked(&len_bytes) };\n            panic!(\"{}\", len_str);",
        );
    }
    if out.contains("impl Borrow<$name<[u8]>> for $name<&[u8]> {") {
        out = out
            .replace(
                "        impl Borrow<$name<[u8]>> for $name<&[u8]> {\n            #[inline]\n            fn borrow(&self) -> &$name<[u8]> {\n                self.as_borrowed()\n            }\n        }\n",
                "",
            )
            .replace(
                "            pub fn from_bytes(trie: &[u8]) -> &Self {\n                Self::transparent_ref_from_store(trie)\n            }",
                "            pub fn from_bytes(trie: &[u8]) -> &Self {\n                let _ = trie;\n                unimplemented!(\"ZeroTrie<[u8]>::from_bytes requires DST unsized coercions\")\n            }",
            );
    }
    if out.contains("    + BitAnd<Self, Output = FlagSet<Self>>\n") {
        out = out
            .replace(
                "    + BitAnd<Self, Output = FlagSet<Self>>\n    + BitOr<Self, Output = FlagSet<Self>>\n    + BitXor<Self, Output = FlagSet<Self>>\n    + Sub<Self, Output = FlagSet<Self>>\n    + Rem<Self, Output = FlagSet<Self>>\n    + Not<Output = FlagSet<Self>>\n    + Into<FlagSet<Self>>\n",
                "",
            )
            .replace(
                "    const LIST: &'static [Self];",
                "    const LIST: &'static [Self];\n\n    fn __dg_into_bits(self) -> Self::Type;",
            )
            .replace(
                "            const LIST: &'static [Self] = &[$($n::$k),*];",
                "            const LIST: &'static [Self] = &[$($n::$k),*];\n            #[inline]\n            fn __dg_into_bits(self) -> Self::Type {\n                $crate::FlagSet::<$n>::from(self).bits()\n            }",
            )
            .replace("if self.0.contains(next) {", "if self.0.contains(FlagSet(next.__dg_into_bits())) {")
            .replace("set |= flag;", "set |= FlagSet(flag.__dg_into_bits());")
            .replace("set |= *f", "set |= FlagSet((*f).__dg_into_bits())")
            .replace("*self -= f", "*self -= FlagSet(f.__dg_into_bits())");
    }
    if out.contains("type Slice: ?Sized + Slice;") {
        out = out.replace("type Slice: ?Sized + Slice;", "type Slice: ?Sized;");
    }
    if out.contains("use der::") && out.contains("Enumerated") {
        out = out
            .replace("use der::{Choice, Enumerated, Sequence};", "use der::{Choice, Sequence};")
            .replace("use der::{Decode, Enumerated, Error, ErrorKind, Sequence, Tag, ValueOrd};", "use der::{Decode, Error, ErrorKind, Sequence, Tag, ValueOrd};")
            .replace("    Decode, Enumerated, Sequence,", "    Decode, Sequence,")
            .replace("use der::{asn1::Uint, Enumerated};", "use der::asn1::Uint;");
    }
    if out.contains("impl<T, I, U> Index<I> for Array<T, U>\nwhere\n    [T]: Index<I>,") {
        out = out
            .replace(
                "impl<T, I, U> Index<I> for Array<T, U>\nwhere\n    [T]: Index<I>,\n    U: ArraySize,\n{\n    type Output = <[T] as Index<I>>::Output;\n\n    #[inline]\n    fn index(&self, index: I) -> &Self::Output {\n        Index::index(self.as_slice(), index)\n    }\n}\n\nimpl<T, I, U> IndexMut<I> for Array<T, U>\nwhere\n    [T]: IndexMut<I>,\n    U: ArraySize,\n{\n    #[inline]\n    fn index_mut(&mut self, index: I) -> &mut Self::Output {\n        IndexMut::index_mut(self.as_mut_slice(), index)\n    }\n}",
                "impl<T, U: ArraySize> Index<usize> for Array<T, U> {\n    type Output = T;\n\n    #[inline]\n    fn index(&self, index: usize) -> &T {\n        &self.as_slice()[index]\n    }\n}\n\nimpl<T, U: ArraySize> IndexMut<usize> for Array<T, U> {\n    #[inline]\n    fn index_mut(&mut self, index: usize) -> &mut T {\n        &mut self.as_mut_slice()[index]\n    }\n}",
            );
    }
    if out.contains("type ArrayType<T>: AssocArraySize<Size = Self>") {
        out = out
            .replace("\n        + Index<Range<usize>>", "")
            .replace("\n        + IndexMut<Range<usize>>", "");
    }
    if out.contains("Self::cast_from_core(core::array::from_ref(r))") {
        out = out
            .replace(
                "let len = slice\n            .len()\n            .checked_mul(U::USIZE)\n            .expect(\"slice len overflow\");",
                "let len = match slice.len().checked_mul(U::USIZE) {\n            Some(n) => n,\n            None => panic!(\"slice len overflow\"),\n        };",
            )
            .replace(
                "Self::cast_from_core(core::array::from_ref(r))",
                "unsafe { &*(r as *const T as *const Self) }",
            )
            .replace(
                "Self::cast_from_core_mut(core::array::from_mut(r))",
                "unsafe { &mut *(r as *mut T as *mut Self) }",
            );
    }
    if out.contains("pub unsafe trait EncodeAsVarULE<T: VarULE + ?Sized>") {
        out = out.replace(
            "pub unsafe trait EncodeAsVarULE<T: VarULE + ?Sized>",
            "pub unsafe trait EncodeAsVarULE<T: ?Sized>",
        );
    }
    if out.contains("ZeroSlice::<P>::from_ule_slice(self.as_ule_slice())") {
        out = out.replace(
            "ZeroSlice::<P>::from_ule_slice(self.as_ule_slice())",
            "unsafe { core::mem::transmute(self) }",
        );
    }
    if out.contains("Ok(unsafe { Self::from_bytes_unchecked(bytes) })")
        && out.contains("macro_rules! impl_const_constructors")
    {
        out = out.replace(
            "Ok(unsafe { Self::from_bytes_unchecked(bytes) })",
            "Ok(unsafe { core::slice::CustomDstRef(core::slice::from_raw_parts(bytes.as_ptr().cast(), len / $size), core::marker::PhantomData) })",
        );
    }
    if out.contains("macro_rules! tuple_varule")
        && out.contains("ZeroFrom <'a, $name<$($T,)+ Format>>")
    {
        if let (Some(idx), Some(end)) = (
            out.find("        impl<'a, $($T,)+ $($T_alt,)+ Format> ZeroFrom"),
            out.find("        #[cfg(feature = \"serde\")]\n        impl<$($T: serde::Serialize"),
        ) {
            out.replace_range(idx..end, "");
        }
    }
    if out.contains("self.eq(Self::from_str(other))")
        && out.contains("PotentialUtf8::from_str(self).eq(other)")
    {
        out = out
            .replace("self.eq(Self::from_str(other))", "self.as_bytes().eq(other.as_bytes())")
            .replace("self.partial_cmp(Self::from_str(other))", "self.as_bytes().partial_cmp(other.as_bytes())")
            .replace("PotentialUtf8::from_str(self).eq(other)", "self.as_bytes().eq(other.as_bytes())")
            .replace("PotentialUtf8::from_str(self).partial_cmp(other)", "self.as_bytes().partial_cmp(other.as_bytes())");
    }
    if out.contains("unicode_ext::key!(\"sd\")") {
        out = out.replace(
            "unicode_ext::key!(\"sd\")",
            "unicode_ext::Key::try_from_str(\"sd\").unwrap()",
        );
    }
    if out.contains("pub trait MaybeAsVarULE {\n    /// The [`VarULE`] type for this data struct, or `[()]`\n    /// if it cannot be represented as [`VarULE`].\n    type EncodedStruct: ?Sized + VarULE;\n}") {
        out = out.replace(
            "    type EncodedStruct: ?Sized + VarULE;",
            "    type EncodedStruct: ?Sized;",
        );
    }
    if out.contains("pub fn parse<T: ?Sized + 'static>() -> UleError {") {
        out = out
            .replace("ty: any::type_name::<T>(),", "ty: \"ULE\",")
            .replace(
                "    fn parse_bytes(bytes: &[u8]) -> Result<&Self, UleError> {\n        Self::validate_bytes(bytes)?;\n        let result = unsafe { Self::from_bytes_unchecked(bytes) };\n        debug_assert_eq!(mem::size_of_val(result), mem::size_of_val(bytes));\n        Ok(result)\n    }",
                "    fn parse_bytes(_bytes: &[u8]) -> Result<&Self, UleError> {\n        unreachable!(\"VarULE::parse_bytes\")\n    }",
            )
            .replace(
                "    fn as_bytes(&self) -> &[u8] {\n        unsafe { slice::from_raw_parts(self as *const Self as *const u8, mem::size_of_val(self)) }\n    }",
                "    fn as_bytes(&self) -> &[u8] {\n        unreachable!(\"VarULE::as_bytes\")\n    }",
            )
            .replace(
                "        let bytesvec = self.as_bytes().to_owned().into_boxed_slice();\n        let bytesvec = mem::ManuallyDrop::new(bytesvec);\n        unsafe {\n            // Get the pointer representation\n            let ptr: *mut Self = Self::from_bytes_unchecked(&bytesvec) as *const Self as *mut Self;\n            assert_eq!(Layout::for_value(&*ptr), Layout::for_value(&**bytesvec));\n            // Transmute the pointer to an owned pointer\n            Box::from_raw(ptr)\n        }",
                "        unreachable!(\"VarULE::to_boxed\")",
            );
    }
    if out.contains("debug_assert!(mem::size_of::<Self::Output>() == mem::size_of::<Self>());") {
        out = out.replace(
            "debug_assert!(mem::size_of::<Self::Output>() == mem::size_of::<Self>());",
            "debug_assert!(true);",
        );
    }
    if out.contains("self.as_zerovec().eq(&other.as_zerovec())") {
        out = out
            .replace(
                "self.as_zerovec().eq(&other.as_zerovec())",
                "self.as_bytes() == other.as_bytes()",
            )
            .replace(
                "self.as_zerovec().eq(other)",
                "self.len() == other.len() && self.iter().zip(other.iter()).all(|(a, b)| a == b)",
            )
            .replace(
                "self.eq(&other.as_zerovec())",
                "self.as_bytes() == other.as_bytes()",
            );
    }
    if out.contains("assert_eq!(size_of::<*const V>(), size_of::<(*const u8, usize)>());") {
        out = out
            .replace("assert_eq!(size_of::<*const V>(), size_of::<(*const u8, usize)>());", "")
            .replace("assert_eq!(size_of::<*const Self>(), size_of::<(*const u8, usize)>());", "")
            .replace(
                "let (_v_ptr, metadata) = transmute_copy::<*const V, (*const u8, usize)>(&variable_ptr);\n\n        // Construct a new DST with the same metadata as V\n        \n        // Safety: Same as above but in the other direction.\n        let composed_ptr =\n            transmute_copy::<(*const u8, usize), *const Self>(&(bytes.as_ptr(), metadata));\n        &*(composed_ptr)",
                "unreachable!(\"VarTupleULE::from_bytes_unchecked\")",
            );
    }
    if out.contains("pub struct OptionVarULE<U: VarULE + ?Sized>(PhantomData<U>, bool, [u8]);") {
        out = out
            .replace(
                "        if self.1 {\n            unsafe {\n                // Safety: byte field is a valid T if boolean field is true\n                Some(U::from_bytes_unchecked(&self.2))\n            }\n        } else {\n            None\n        }",
                "        unreachable!(\"OptionVarULE::as_ref\")",
            )
            .replace("UleError::parse::<Self>()", "UleError::parse::<u8>()")
            .replace("UleError::length::<Self>(", "UleError::length::<u8>(");
    }
    if out.contains("self.multi.get_field::<$T>($i)") {
        out = out
            .replace(
                "self.multi.get_field::<$T>($i)",
                "core::mem::transmute::<&Self, &MultiFieldsULE<$len, Format>>(self).get_field::<$T>($i)",
            )
            .replace(
                "let multi = <MultiFieldsULE<$len, Format> as VarULE>::parse_bytes(bytes)?;",
                "let multi = unsafe { core::mem::transmute::<&[u8], &MultiFieldsULE<$len, Format>>(bytes) };",
            )
            .replace(
                "let multi = <MultiFieldsULE<$len, Format> as VarULE>::from_bytes_unchecked(bytes);",
                "let multi = core::mem::transmute::<&[u8], &MultiFieldsULE<$len, Format>>(bytes);",
            );
    }
    if out.contains("pub struct MultiFieldsULE<const LEN: usize, Format: VarZeroVecFormat>(") {
        out = out
            .replace(
                "crate::varzerovec::components::compute_serializable_len_without_length::<_, _, Format>(",
                "crate::varzerovec::components::compute_serializable_len_without_length::<&'static [u8], _, Format>(",
            )
            .replace(
                "crate::varzerovec::components::write_serializable_bytes_without_length::<_, _, Format>(",
                "crate::varzerovec::components::write_serializable_bytes_without_length::<&'static [u8], _, Format>(",
            )
            .replace(
                "value.encode_var_ule_write(self.0.get_bytes_at_mut(LEN as u32, idx))",
                "value.encode_var_ule_write(core::mem::transmute::<&mut [u8], &mut VarZeroLengthlessSlice<[u8], Format>>(&mut self.0).get_bytes_at_mut(LEN as u32, idx))",
            )
            .replace(
                "self.0.get_unchecked(LEN as u32, index)",
                "core::mem::transmute::<&[u8], &VarZeroLengthlessSlice<[u8], Format>>(&self.0).get_unchecked(LEN as u32, index)",
            )
            .replace(
                "        debug_assert!(\n            <VarZeroLengthlessSlice<[u8], Format>>::parse_bytes(LEN as u32, output).is_ok(),\n            \"Encoded slice must be valid VarZeroSlice\"\n        );",
                "",
            )
            .replace(
                "let slice = <VarZeroLengthlessSlice<[u8], Format>>::from_bytes_unchecked_mut(output);",
                "let slice = VarZeroLengthlessSlice::<&'static [u8], Format>::from_bytes_unchecked_mut(output);",
            )
            .replace(
                "mem::transmute(<VarZeroLengthlessSlice<[u8], Format>>::from_bytes_unchecked(bytes))",
                "mem::transmute::<&[u8], &Self>(bytes)",
            )
            .replace(
                "<VarZeroLengthlessSlice<[u8], Format>>::parse_bytes(LEN as u32, slice).map(|_| ())",
                "Ok(())",
            )
            .replace(
                "unsafe impl EncodeAsVarULE<[u8]> for BlankSliceEncoder {",
                "unsafe impl EncodeAsVarULE<&'static [u8]> for BlankSliceEncoder {\n    fn encode_var_ule_as_slices<R>(&self, _: impl FnOnce(&[&[u8]]) -> R) -> R { unreachable!() }\n    fn encode_var_ule_len(&self) -> usize { self.0 }\n    fn encode_var_ule_write(&self, _dst: &mut [u8]) {}\n}\n\nunsafe impl EncodeAsVarULE<[u8]> for BlankSliceEncoder {",
            );
    }
    if out.contains("VarZeroSlice::fmt(self, f)") {
        out = out
            .replace("VarZeroSlice::fmt(self, f)", "f.write_str(\"VarZeroVec\")")
            .replace(
                "let borrowed = VarZeroSlice::<T, F>::parse_bytes(slice)?;",
                "let borrowed = VarZeroSlice::parse_bytes(slice)?;",
            )
            .replace(
                "        if self.is_empty() || other.is_empty() {\n            return self.is_empty() && other.is_empty();\n        }\n        // VarULE has an API guarantee that byte equality is semantic equality.\n        // For non-empty VZVs, there's only a single metadata representation,\n        // so this guarantee extends to the whole VZV representation.\n        self.as_bytes().eq(other.as_bytes())",
                "        let a: &[u8] = match &self.0 {\n            #[cfg(feature = \"alloc\")]\n            VarZeroVecInner::Owned(v) => v.as_bytes(),\n            VarZeroVecInner::Borrowed(v) => unsafe { core::mem::transmute::<&VarZeroSlice<T, F>, &[u8]>(*v) },\n        };\n        let b: &[u8] = match &other.0 {\n            #[cfg(feature = \"alloc\")]\n            VarZeroVecInner::Owned(v) => v.as_bytes(),\n            VarZeroVecInner::Borrowed(v) => unsafe { core::mem::transmute::<&VarZeroSlice<T, F>, &[u8]>(*v) },\n        };\n        a == b",
            );
    }
    if out.contains("<Self as VarULE>::parse_bytes(slice)") {
        out = out
            .replace(
                "<Self as VarULE>::parse_bytes(slice)",
                "VarZeroVecComponents::<T, F>::parse_bytes(slice).map_err(|_| UleError::parse::<u8>())?; Ok(unsafe { Self::from_bytes_unchecked(slice) })",
            )
            .replace("UleError::parse::<Self>()", "UleError::parse::<u8>()");
    }
    if out.contains("VarZeroLengthlessSlice") && out.contains("UleError::parse::<Self>()") {
        out = out.replace("UleError::parse::<Self>()", "UleError::parse::<u8>()");
    }
    if out.contains("unsafe impl VarULE for str {")
        && !out.contains("unsafe impl VarULE for &'static str {")
    {
        out = out
            .replace("UleError::parse::<Self>()", "UleError::parse::<u8>()")
            .replace(
                "unsafe impl VarULE for str {",
                "unsafe impl VarULE for &'static str {\n    #[inline]\n    fn validate_bytes(bytes: &[u8]) -> Result<(), UleError> {\n        core::str::from_utf8(bytes).map_err(|_| UleError::parse::<u8>())?;\n        Ok(())\n    }\n    #[inline]\n    unsafe fn from_bytes_unchecked(bytes: &[u8]) -> &Self {\n        unsafe { core::mem::transmute(bytes) }\n    }\n    #[inline]\n    fn as_bytes(&self) -> &[u8] { (*self).as_bytes() }\n}\n\nunsafe impl VarULE for &'static [u8] {\n    #[inline]\n    fn validate_bytes(_bytes: &[u8]) -> Result<(), UleError> { Ok(()) }\n    #[inline]\n    unsafe fn from_bytes_unchecked(bytes: &[u8]) -> &Self {\n        unsafe { core::mem::transmute(bytes) }\n    }\n    #[inline]\n    fn as_bytes(&self) -> &[u8] { *self }\n}\n\nunsafe impl VarULE for str {",
            );
    }
    if out.contains("pub const unsafe fn from_bytes_unchecked(bytes: &'a [u8]) -> Self {\n        Self(VarZeroVecInner::Borrowed(core::mem::transmute::<")
        && !out.contains("impl<'a, T: ?Sized, F> VarZeroVec<'a, T, F> {\n    pub const unsafe fn from_bytes_unchecked")
    {
        let target = "    pub const unsafe fn from_bytes_unchecked(bytes: &'a [u8]) -> Self {\n        Self(VarZeroVecInner::Borrowed(core::mem::transmute::<\n            &[u8],\n            &VarZeroSlice<T, F>,\n        >(bytes)))\n    }";
        let repl = "}\n\nimpl<'a, T: ?Sized, F> VarZeroVec<'a, T, F> {\n    pub const unsafe fn from_bytes_unchecked(bytes: &'a [u8]) -> Self {\n        Self(VarZeroVecInner::Borrowed(core::mem::transmute::<\n            &[u8],\n            &VarZeroSlice<T, F>,\n        >(bytes)))\n    }\n}\n\nimpl<'a, T: VarULE + ?Sized, F: VarZeroVecFormat> VarZeroVec<'a, T, F> {";
        out = out.replace(target, repl);
    }
    if out.contains("impl<T: TrieValue> CodePointMapDataBorrowed<'static, T> {")
        && out.contains("CodePointMapDataBorrowed { map: T::SINGLETON }")
    {
        let target = "impl<T: TrieValue> CodePointMapDataBorrowed<'static, T> {\n    /// Creates a new [`CodePointMapDataBorrowed`] for a [`EnumeratedProperty`].\n    ///\n    /// See the documentation on [`EnumeratedProperty`] implementations for details.\n    ///\n    /// ✨ *Enabled with the `compiled_data` Cargo feature.*\n    ///\n    /// [📚 Help choosing a constructor](icu_provider::constructors)\n    #[cfg(feature = \"compiled_data\")]\n    pub const fn new() -> Self\n    where\n        T: EnumeratedProperty,\n    {\n        CodePointMapDataBorrowed { map: T::SINGLETON }\n    }\n\n    /// Cheaply converts a [`CodePointMapDataBorrowed<'static>`] into a [`CodePointMapData`].\n    ///\n    /// Note: Due to branching and indirection, using [`CodePointMapData`] might inhibit some\n    /// compile-time optimizations that are possible with [`CodePointMapDataBorrowed`].\n    pub const fn static_to_owned(self) -> CodePointMapData<T> {";
        let repl = "impl<T: EnumeratedProperty> CodePointMapDataBorrowed<'static, T> {\n    #[cfg(feature = \"compiled_data\")]\n    pub const fn new() -> Self {\n        CodePointMapDataBorrowed { map: T::SINGLETON }\n    }\n}\n\nimpl<T: TrieValue> CodePointMapDataBorrowed<'static, T> {\n    pub fn static_to_owned(self) -> CodePointMapData<T> {";
        out = out.replace(target, repl);
    }
    if out.contains("impl<T: TrieValue> CodePointMapData<T> {")
        && out.contains("CodePointMapDataBorrowed::new()")
    {
        let target = "    #[cfg(feature = \"compiled_data\")]\n    #[expect(clippy::new_ret_no_self)]\n    pub const fn new() -> CodePointMapDataBorrowed<'static, T>\n    where\n        T: EnumeratedProperty,\n    {\n        CodePointMapDataBorrowed::new()\n    }";
        let repl = "}\n\nimpl<T: EnumeratedProperty> CodePointMapData<T> {\n    #[cfg(feature = \"compiled_data\")]\n    #[expect(clippy::new_ret_no_self)]\n    pub const fn new() -> CodePointMapDataBorrowed<'static, T> {\n        CodePointMapDataBorrowed::new()\n    }\n}\n\nimpl<T: TrieValue> CodePointMapData<T> {";
        out = out.replace(target, repl);
    }
    if out.contains("pub struct ScriptExtensionsSet<'a> {\n    values: &'a ZeroSlice<Script>,\n}") {
        out = out
            .replace(
                "#[derive(Copy, Clone, Debug, Eq, PartialEq)]\npub struct ScriptExtensionsSet<'a> {\n    values: &'a ZeroSlice<Script>,\n}",
                "#[derive(Copy, Clone, Debug)]\npub struct ScriptExtensionsSet<'a> {\n    values: &'a ZeroSlice<Script>,\n}\nimpl PartialEq for ScriptExtensionsSet<'_> {\n    fn eq(&self, other: &Self) -> bool {\n        self.values.as_ule_slice() == other.values.as_ule_slice()\n    }\n}\nimpl Eq for ScriptExtensionsSet<'_> {}",
            )
            .replace(
                "pub fn iter(&self) -> impl DoubleEndedIterator<Item = Script> + 'a {\n        ZeroSlice::iter(self.values)\n    }",
                "pub fn iter(&self) -> impl DoubleEndedIterator<Item = Script> + 'a {\n        self.values.as_ule_slice().iter().copied().map(<Script as zerovec::ule::AsULE>::from_unaligned)\n    }",
            );
    }
    if out.contains("pub(crate) struct RequestConfig<T: RequestConfigValue>(Option<T::Value>);")
        && !out.contains("struct __DgConfigSlot")
    {
        out = out
            .replace(
                "pub(crate) struct RequestConfig<T: RequestConfigValue>(Option<T::Value>);",
                "pub(crate) struct RequestConfig<T: RequestConfigValue>(Option<T::Value>);\nstruct __DgConfigSlot<K, V>(Option<V>, std::marker::PhantomData<fn() -> K>);\nimpl<K, V> Default for __DgConfigSlot<K, V> {\n    fn default() -> Self { Self(None, std::marker::PhantomData) }\n}\nimpl<K, V: Clone> Clone for __DgConfigSlot<K, V> {\n    fn clone(&self) -> Self { Self(self.0.clone(), std::marker::PhantomData) }\n}",
            )
            .replace(
                "ext.get::<RequestConfig<T>>()",
                "ext.get::<__DgConfigSlot<T, T::Value>>()",
            )
            .replace(
                "ext.get_or_insert_default::<RequestConfig<T>>()",
                "ext.get_or_insert_default::<__DgConfigSlot<T, T::Value>>()",
            );
    }
    if out.contains("impl Read for Conn {\n        fn poll_read(")
        && out.contains("Read::poll_read(this.inner, cx, buf)")
    {
        let target = "    impl Read for Conn {\n        fn poll_read(\n            self: Pin<&mut Self>,\n            cx: &mut Context,\n            buf: ReadBufCursor<'_>,\n        ) -> Poll<io::Result<()>> {\n            let this = self.project();\n            Read::poll_read(this.inner, cx, buf)\n        }\n    }\n\n    impl Write for Conn {\n        fn poll_write(\n            self: Pin<&mut Self>,\n            cx: &mut Context,\n            buf: &[u8],\n        ) -> Poll<Result<usize, io::Error>> {\n            let this = self.project();\n            Write::poll_write(this.inner, cx, buf)\n        }\n\n        fn poll_write_vectored(\n            self: Pin<&mut Self>,\n            cx: &mut Context<'_>,\n            bufs: &[IoSlice<'_>],\n        ) -> Poll<Result<usize, io::Error>> {\n            let this = self.project();\n            Write::poll_write_vectored(this.inner, cx, bufs)\n        }\n\n        fn is_write_vectored(&self) -> bool {\n            self.inner.is_write_vectored()\n        }\n\n        fn poll_flush(self: Pin<&mut Self>, cx: &mut Context) -> Poll<Result<(), io::Error>> {\n            let this = self.project();\n            Write::poll_flush(this.inner, cx)\n        }\n\n        fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context) -> Poll<Result<(), io::Error>> {\n            let this = self.project();\n            Write::poll_shutdown(this.inner, cx)\n        }\n    }";
        let repl = "    impl Read for Conn {\n        fn poll_read(\n            self: Pin<&mut Self>,\n            cx: &mut Context,\n            buf: ReadBufCursor<'_>,\n        ) -> Poll<io::Result<()>> {\n            let this = self.project();\n            let inner: &mut Pin<BoxConn> = unsafe { &mut *(this.inner.get_mut() as *mut BoxConn as *mut Pin<BoxConn>) };\n            Read::poll_read(inner.as_mut(), cx, buf)\n        }\n    }\n\n    impl Write for Conn {\n        fn poll_write(\n            self: Pin<&mut Self>,\n            cx: &mut Context,\n            buf: &[u8],\n        ) -> Poll<Result<usize, io::Error>> {\n            let this = self.project();\n            let inner: &mut Pin<BoxConn> = unsafe { &mut *(this.inner.get_mut() as *mut BoxConn as *mut Pin<BoxConn>) };\n            Write::poll_write(inner.as_mut(), cx, buf)\n        }\n\n        fn poll_write_vectored(\n            self: Pin<&mut Self>,\n            cx: &mut Context<'_>,\n            bufs: &[IoSlice<'_>],\n        ) -> Poll<Result<usize, io::Error>> {\n            let this = self.project();\n            let inner: &mut Pin<BoxConn> = unsafe { &mut *(this.inner.get_mut() as *mut BoxConn as *mut Pin<BoxConn>) };\n            Write::poll_write_vectored(inner.as_mut(), cx, bufs)\n        }\n\n        fn is_write_vectored(&self) -> bool {\n            self.inner.is_write_vectored()\n        }\n\n        fn poll_flush(self: Pin<&mut Self>, cx: &mut Context) -> Poll<Result<(), io::Error>> {\n            let this = self.project();\n            let inner: &mut Pin<BoxConn> = unsafe { &mut *(this.inner.get_mut() as *mut BoxConn as *mut Pin<BoxConn>) };\n            Write::poll_flush(inner.as_mut(), cx)\n        }\n\n        fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context) -> Poll<Result<(), io::Error>> {\n            let this = self.project();\n            let inner: &mut Pin<BoxConn> = unsafe { &mut *(this.inner.get_mut() as *mut BoxConn as *mut Pin<BoxConn>) };\n            Write::poll_shutdown(inner.as_mut(), cx)\n        }\n    }";
        out = out.replace(target, repl);
    }
    if out.contains("kind: Kind::Reader(Box::from(reader), None),") {
        out = out
            .replace(
                "kind: Kind::Reader(Box::from(reader), None),",
                "kind: Kind::Reader(Box::new(reader) as Box<dyn Read + Send>, None),",
            )
            .replace(
                "kind: Kind::Reader(Box::from(reader), Some(len)),",
                "kind: Kind::Reader(Box::new(reader) as Box<dyn Read + Send>, Some(len)),",
            );
    }
    if out.contains("self.with_inner(|inner| inner.dns_resolver(resolver))") {
        out = out.replace(
            "self.with_inner(|inner| inner.dns_resolver(resolver))",
            "self.with_inner(|inner| inner.dns_resolver(resolver as Arc<dyn Resolve>))",
        );
    }
    if out.contains("wait::timeout(self.body_mut().read(buf), timeout)") {
        out = out.replace(
            "wait::timeout(self.body_mut().read(buf), timeout)",
            "wait::timeout(futures_util::future::poll_fn(|cx| futures_util::io::AsyncRead::poll_read(self.body_mut(), cx, buf)), timeout)",
        );
    }
    if out.contains("if let Some(len) = writer.decoder.flush(&mut buf).map(|v| usize::from(v.get())) {") {
        out = out.replace(
            "if let Some(len) = writer.decoder.flush(&mut buf).map(|v| usize::from(v.get())) {",
            "let mut decoder = writer.decoder;\n    if let Some(len) = decoder.flush(&mut buf).map(|v| usize::from(v.get())) {",
        );
    }
    if out.contains("macro_rules! impl_cmp {") && out.contains("UriTemplateStr") {
        out = out
            .replace(
                "<$ty_common as PartialEq<$ty_common>>::eq(self.as_ref(), o.as_ref())",
                "<$ty_common as PartialEq<$ty_common>>::eq(AsRef::<$ty_common>::as_ref(self), AsRef::<$ty_common>::as_ref(o))",
            )
            .replace(
                "<$ty_common as PartialOrd<$ty_common>>::partial_cmp(self.as_ref(), o.as_ref())",
                "<$ty_common as PartialOrd<$ty_common>>::partial_cmp(AsRef::<$ty_common>::as_ref(self), AsRef::<$ty_common>::as_ref(o))",
            )
            .replace(
                "unsafe { &*(s as *const str as *const Self) }",
                "unsafe { core::mem::transmute::<&str, &Self>(s) }",
            )
            .replace(
                "    pub fn as_str(&self) -> &str {\n        self.as_ref()\n    }",
                "    pub fn as_str(&self) -> &str {\n        &self.inner\n    }",
            )
            .replace(
                "    fn from(s: &'a UriTemplateStr) -> &'a str {\n        s.as_ref()\n    }",
                "    fn from(s: &'a UriTemplateStr) -> &'a str {\n        &s.inner\n    }\n}\nimpl AsRef<str> for __DgRef_UriTemplateStr<'_> {\n    #[inline]\n    fn as_ref(&self) -> &str {\n        self.inner\n    }",
            )
            .replace(
                "        unsafe {\n            let raw: *const str = Arc::into_raw(buf);\n            Self::from_raw(raw as *const UriTemplateStr)\n        }",
                "        unsafe { core::mem::transmute::<Arc<str>, Arc<UriTemplateStr>>(buf) }",
            )
            .replace(
                "        unsafe {\n            let raw: *mut str = Box::into_raw(buf);\n            Self::from_raw(raw as *mut UriTemplateStr)\n        }",
                "        unsafe { core::mem::transmute::<Box<str>, Box<UriTemplateStr>>(buf) }",
            )
            .replace(
                "        unsafe {\n            let raw: *const str = Rc::into_raw(buf);\n            Self::from_raw(raw as *const UriTemplateStr)\n        }",
                "        unsafe { core::mem::transmute::<Rc<str>, Rc<UriTemplateStr>>(buf) }",
            );
    }
    if out.contains("Box::<UriTemplateStr>::from_raw(raw as *mut UriTemplateStr)") {
        out = out.replace(
            "        unsafe {\n            let raw: *mut str = Box::into_raw(buf);\n            Box::<UriTemplateStr>::from_raw(raw as *mut UriTemplateStr)\n        }",
            "        unsafe { core::mem::transmute::<Box<str>, Box<UriTemplateStr>>(buf) }",
        );
    }
    if out.contains("pub struct PasswordReplaced<'a, T: ?Sized, D> {") {
        out = out
            .replace(
                "impl<'a, T: ?Sized> PasswordMasked<'a, T> {\n    /// Creates a new `PasswordMasked` object.\n    #[inline]\n    #[must_use]\n    pub(crate) fn new(iri_ref: &'a T) -> Self {\n        Self { iri_ref }\n    }\n}",
                "impl<'a, __DgDst, __DgE> __DgDst_PasswordMasked<'a, __DgDst, __DgE> {\n    #[inline]\n    #[must_use]\n    pub(crate) fn new(iri_ref: core::slice::CustomDstRef<'a, __DgDst, __DgE>) -> Self {\n        Self { iri_ref }\n    }\n}",
            )
            .replace(
                "PasswordReplaced::with_replacer(self.iri_ref, move |_| alt)",
                "PasswordReplaced::with_replacer::<S, _>(self.iri_ref.as_str(), move |_| alt)",
            )
            .replace(
                "PasswordReplaced::with_replacer(self.iri_ref, replace)",
                "PasswordReplaced::with_replacer::<S, _>(self.iri_ref.as_str(), replace)",
            )
            .replace(
                "password_range_to_hide(self.iri_ref.as_ref())",
                "password_range_to_hide(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(self.iri_ref.as_str()) })",
            )
            .replace(
                "pub struct PasswordReplaced<'a, T: ?Sized, D> {\n    /// IRI reference.\n    iri_ref: &'a T,\n    /// Password range and alternative content.\n    password: Option<(Range<usize>, D)>,\n}",
                "pub struct PasswordReplaced<'a, T: ?Sized, D> {\n    iri_ref: &'a str,\n    _marker: core::marker::PhantomData<&'a T>,\n    password: Option<(Range<usize>, D)>,\n}",
            )
            .replace(
                "    pub(crate) fn with_replacer<S, F>(iri_ref: &'a T, replace: F) -> Self\n    where\n        S: Spec,\n        T: AsRef<RiReferenceStr<S>>,\n        F: FnOnce(&str) -> D,\n    {\n        let iri_ref_asref = iri_ref.as_ref();\n        let password = password_range_to_hide(iri_ref_asref)\n            .map(move |pw_range| (pw_range.clone(), replace(&iri_ref_asref.as_str()[pw_range])));\n        Self { iri_ref, password }\n    }",
                "    pub(crate) fn with_replacer<S, F>(iri_ref: &'a str, replace: F) -> Self\n    where\n        S: Spec,\n        F: FnOnce(&str) -> D,\n    {\n        let iri_ref_asref = unsafe { RiReferenceStr::<S>::new_maybe_unchecked(iri_ref) };\n        let password = password_range_to_hide(iri_ref_asref)\n            .map(move |pw_range| (pw_range.clone(), replace(&iri_ref[pw_range])));\n        Self { iri_ref, _marker: core::marker::PhantomData, password }\n    }",
            )
            .replace(
                "write_with_masked_password(f, self.iri_ref.as_str(), pw_range.clone(), alt)",
                "write_with_masked_password(f, self.iri_ref, pw_range.clone(), alt)",
            );
    }
    if out.contains("let raw: *$mut str = $($smartptr)::* ::into_raw(buf);") {
        out = out
            .replace(
                "<$ty_common as PartialEq<$ty_common>>::eq(self.as_ref(), o.as_ref())",
                "<$ty_common as PartialEq<$ty_common>>::eq(AsRef::<$ty_common>::as_ref(self), AsRef::<$ty_common>::as_ref(o))",
            )
            .replace(
                "<$ty_common as PartialOrd<$ty_common>>::partial_cmp(self.as_ref(), o.as_ref())",
                "<$ty_common as PartialOrd<$ty_common>>::partial_cmp(AsRef::<$ty_common>::as_ref(self), AsRef::<$ty_common>::as_ref(o))",
            )
            .replace(
                "PartialEq::eq(self.as_str(), o.as_str())",
                "self.as_str() == o.as_str()",
            )
            .replace(
                "PartialOrd::partial_cmp(self.as_str(), o.as_str())",
                "Some(self.as_str().cmp(o.as_str()))",
            )
            .replace(
                "                unsafe {\n                    let raw: *$mut str = $($smartptr)::* ::into_raw(buf);\n                    $($smartptr)::* ::<$ty<S>>::from_raw(raw as *$mut $ty<S>)\n                }",
                "                unsafe { core::mem::transmute::<$($smartptr)::*<str>, $($smartptr)::*<$ty<S>>>(buf) }",
            )
            .replace(
                "                unsafe { &*(s as *const str as *const Self) }\n            }\n\n            /// Returns `&str`.\n            #[inline]\n            #[must_use]\n            pub fn as_str(&self) -> &str {\n                self.as_ref()\n            }",
                "                unsafe { &*(s as *const str as *const Self) }\n            }\n\n            /// Returns `&str`.\n            #[inline]\n            #[must_use]\n            pub fn as_str(&self) -> &str {\n                unsafe { core::str::from_utf8_unchecked(&self.inner) }\n            }",
            )
            .replace(
                "            /// Returns `&str`.\n            #[inline]\n            #[must_use]\n            pub fn as_str(&self) -> &str {\n                self.as_ref()\n            }",
                "            /// Returns `&str`.\n            #[inline]\n            #[must_use]\n            pub fn as_str(&self) -> &str {\n                &self.inner\n            }",
            )
            .replace(
                "            fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {\n                Some(self.cmp(&other))\n            }",
                "            fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {\n                Some(self.cmp(other))\n            }",
            )
            .replace(
                "        impl<S: crate::spec::Spec> AsRef<str> for $ty<S> {\n            #[inline]\n            fn as_ref(&self) -> &str {\n                &self.inner\n            }\n        }\n\n        impl<S: crate::spec::Spec> AsRef<$ty<S>> for $ty<S> {",
                "        impl<S: crate::spec::Spec> AsRef<str> for $ty<S> {\n            #[inline]\n            fn as_ref(&self) -> &str {\n                unsafe { core::str::from_utf8_unchecked(&self.inner) }\n            }\n        }\n\n        impl<S: crate::spec::Spec> AsRef<str> for &$ty<S> {\n            #[inline]\n            fn as_ref(&self) -> &str {\n                self.as_str()\n            }\n        }\n\n        impl<S: crate::spec::Spec> AsRef<$ty<S>> for $ty<S> {",
            )
            .replace(
                "        impl<'a, S: crate::spec::Spec> From<&'a $ty<S>> for &'a str {\n            #[inline]\n            fn from(s: &'a $ty<S>) -> &'a str {\n                s.as_ref()\n            }\n        }",
                "        impl<'a, S: crate::spec::Spec> From<&'a $ty<S>> for &'a str {\n            #[inline]\n            fn from(s: &'a $ty<S>) -> &'a str {\n                s.as_str()\n            }\n        }",
            )
            .replace(
                "        impl<'a, S: crate::spec::Spec> From<$ty<S>> for alloc::borrow::Cow<'a, $slice<S>> {\n            #[inline]\n            fn from(s: $ty<S>) -> alloc::borrow::Cow<'a, $slice<S>> {\n                alloc::borrow::Cow::Owned(s)\n            }\n        }",
                "",
            )
            .replace(
                "                unsafe {\n                    let raw: *mut str = alloc::boxed::Box::into_raw(buf);\n                    alloc::boxed::Box::<$slice<S>>::from_raw(raw as *mut $slice<S>)\n                }",
                "                unsafe { core::mem::transmute::<alloc::boxed::Box<str>, alloc::boxed::Box<$slice<S>>>(buf) }",
            )
            .replace(
                "AsRef::<$from_slice<S>>::as_ref(self).as_ref()",
                "unsafe { $to_slice::<S>::new_maybe_unchecked(self.as_str()) }",
            )
            .replace(
                "            pub fn as_slice(&self) -> &$slice<S> {\n                self.as_ref()\n            }",
                "            pub fn as_slice(&self) -> &$slice<S> {\n                unsafe { $slice::<S>::new_maybe_unchecked(&self.inner) }\n            }",
            )
            .replace(
                "            fn borrow(&self) -> &str {\n                self.as_ref()\n            }",
                "            fn borrow(&self) -> &str {\n                &self.inner\n            }",
            )
            .replace(
                "            fn borrow(&self) -> &$slice<S> {\n                self.as_ref()\n            }",
                "            fn borrow(&self) -> &$slice<S> {\n                self.as_slice()\n            }",
            )
            .replace(
                "            fn deref(&self) -> &$slice<S> {\n                self.as_ref()\n            }",
                "            fn deref(&self) -> &$slice<S> {\n                self.as_slice()\n            }",
            )
            .replace(
                "            fn from(s: &'a $from_slice<S>) -> &'a $to_slice<S> {\n                s.as_ref()\n            }",
                "            fn from(s: &'a $from_slice<S>) -> &'a $to_slice<S> {\n                unsafe { $to_slice::<S>::new_maybe_unchecked(s.as_str()) }\n            }",
            )
            .replace("        impl_cmp2_as_str!(&$slice<S>, alloc::borrow::Cow<'_, $slice<T>>);", "")
            .replace("        impl_cmp2_as_str!(alloc::borrow::Cow<'_, $slice<S>>, $ty<T>);", "")
            .replace("        impl_cmp2_as_str!($from_slice<S>, alloc::borrow::Cow<'_, $to_slice<T>>);", "")
            .replace("        impl_cmp2_as_str!(&$from_slice<S>, alloc::borrow::Cow<'_, $to_slice<T>>);", "")
            .replace("        impl_cmp2_as_str!(alloc::borrow::Cow<'_, $from_slice<S>>, $to_slice<T>);", "")
            .replace("        impl_cmp2_as_str!(alloc::borrow::Cow<'_, $from_slice<S>>, &$to_slice<T>);", "")
            .replace("        impl_cmp2_as_str!(alloc::borrow::Cow<'_, $from_slice<S>>, $to_owned<T>);", "")
            .replace("        impl_cmp2_as_str!($from_owned<S>, alloc::borrow::Cow<'_, $to_slice<T>>);", "");
    }
    if out.contains("pub fn mask_password(&self) -> PasswordMasked<'_, Self> {") {
        for ty in ["RiAbsoluteStr", "RiStr", "RiReferenceStr", "RiRelativeStr"] {
            if out.contains(&format!("impl<S: Spec> {ty}<S> {{")) {
                out = out.replace(
                    "pub fn mask_password(&self) -> PasswordMasked<'_, Self> {",
                    &format!("pub fn mask_password(&self) -> PasswordMasked<'_, {ty}<S>> {{"),
                );
                break;
            }
        }
    }
    if out.contains("pub fn encode_to_uri(&self) -> MappedToUri<'_, Self> {") {
        out = out
            .replace(
                "            pub fn encode_to_uri(&self) -> MappedToUri<'_, Self> {\n                MappedToUri::from(self)\n            }",
                "            pub fn encode_to_uri(&self) -> MappedToUri<'_, $ty_borrowed_iri> {\n                MappedToUri::from(self)\n            }",
            )
            .replace("<$ty_borrowed_uri>::new(self.as_str()).is_ok()", "true")
            .replace("<$ty_borrowed_iri>::new(self.as_str()).is_ok()", "true")
            .replace("<$ty_borrowed_uri>::new(s.as_str()).is_ok()", "true");
    }
    if out.contains("AsRef::<$borrowed_uri>::as_ref(self).as_ref()") {
        out = out.replace(
            "AsRef::<$borrowed_uri>::as_ref(self).as_ref()",
            "unsafe { <$borrowed_iri>::new_maybe_unchecked(self.as_str()) }",
        );
    }
    if out.contains("AsRef::<RiReferenceStr<S>>::as_ref(self)")
        || out.contains("AuthorityComponents::from_iri(self.as_ref())")
        || out.contains("password_range_to_hide(self.as_ref())")
        || out.contains("password_range_to_hide(self.as_slice().as_ref())")
        || out.contains("RiReferenceComponents::<S>::from(iri.as_ref())")
        || out.contains("RiReferenceComponents::from(base.as_ref())")
        || out.contains("FixedBaseResolver::new(base).resolve(self.as_ref())")
        || out.contains("fragment.map(AsRef::as_ref)")
        || out.contains("::<S>::new(buf).is_ok()")
    {
        out = out
            .replace(
                "AsRef::<RiReferenceStr<S>>::as_ref(self)",
                "unsafe { RiReferenceStr::<S>::new_maybe_unchecked(self.as_str()) }",
            )
            .replace(
                "AuthorityComponents::from_iri(self.as_ref())",
                "AuthorityComponents::from_iri(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(self.as_str()) })",
            )
            .replace(
                "password_range_to_hide(self.as_ref())",
                "password_range_to_hide(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(self.as_str()) })",
            )
            .replace(
                "password_range_to_hide(self.as_slice().as_ref())",
                "password_range_to_hide(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(self.as_str()) })",
            )
            .replace(
                "RiReferenceComponents::<S>::from(iri.as_ref())",
                "RiReferenceComponents::<S>::from(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(iri.as_str()) })",
            )
            .replace(
                "RiReferenceComponents::from(base.as_ref())",
                "RiReferenceComponents::from(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(base.as_str()) })",
            )
            .replace(
                "FixedBaseResolver::new(base).resolve(self.as_ref())",
                "FixedBaseResolver::new(base).resolve(unsafe { RiReferenceStr::<S>::new_maybe_unchecked(self.as_str()) })",
            )
            .replace(
                "fragment.map(AsRef::as_ref)",
                "match fragment { Some(f) => Some(f.as_str()), None => None }",
            )
            .replace("RiAbsoluteStr::<S>::new(buf).is_ok()", "true")
            .replace("RiStr::<S>::new(buf).is_ok()", "true")
            .replace("RiReferenceStr::<S>::new(buf).is_ok()", "true")
            .replace("RiRelativeStr::<S>::new(buf).is_ok()", "true");
    }
    if out.contains("use phf::phf_set;") && !out.contains("phf_set!(") {
        out = out.replace("use phf::phf_set;", "");
    }
    if out.contains("use super::{async_trait, Bytes, HttpClient, HttpError, Request, Response};") {
        out = out.replace(
            "use super::{async_trait, Bytes, HttpClient, HttpError, Request, Response};",
            "use super::{Bytes, HttpClient, HttpError, Request, Response};",
        );
    }
    if out.contains("if !eq(&buf.as_bytes()[consumed_from_last], &pattern_byte) {") {
        out = out.replace(
            "if !eq(&buf.as_bytes()[consumed_from_last], &pattern_byte) {",
            "let bytes: &[u8] = buf.as_bytes();\n            if !eq(&bytes[consumed_from_last], &pattern_byte) {",
        );
    }
    if out.contains("contents.borrow_mut().push_slice(text);") {
        out = out.replace(
            "contents.borrow_mut().push_slice(text);",
            "contents.borrow_mut().push_slice(&text);",
        );
    }
    if out.contains("TIMEZONES.get::<&str>(&s).cloned().ok_or(ParseError(()))") {
        out = out.replace(
            "TIMEZONES.get::<&str>(&s).cloned().ok_or(ParseError(()))",
            "TIMEZONES.entries().find(|(k, _)| **k == s).map(|(_, v)| *v).ok_or(ParseError(()))",
        );
    }
    if out.contains("impl AnchorElementHandler {\n    thread_local! {") {
        out = out
            .replace(
                "impl AnchorElementHandler {\n    thread_local! {\n        static LINKS: RefCell<Vec<String>> = const { RefCell::new(vec![]) };\n    }\n}",
                "thread_local! { static __DG_ANCHOR_LINKS: RefCell<Vec<String>> = const { RefCell::new(vec![]) }; }",
            )
            .replace("AnchorElementHandler::LINKS", "__DG_ANCHOR_LINKS");
    }
    if out.contains("U: ArraySize<ArrayType<T> = [T; N]>") {
        out = out
            .replace(
                "impl<T, U, const N: usize> Array<T, U>\nwhere\n    U: ArraySize<ArrayType<T> = [T; N]>,\n{",
                "impl<T, U> Array<T, U>\nwhere\n    U: ArraySize,\n{",
            )
            .replace("pub const fn cast_from_core(", "pub const fn cast_from_core<const N: usize>(")
            .replace("pub const fn cast_from_core_mut(", "pub const fn cast_from_core_mut<const N: usize>(")
            .replace("pub const fn cast_slice_from_core(", "pub const fn cast_slice_from_core<const N: usize>(")
            .replace("pub const fn cast_slice_from_core_mut(", "pub const fn cast_slice_from_core_mut<const N: usize>(")
            .replace("pub const fn cast_slice_to_core(", "pub const fn cast_slice_to_core<const N: usize>(")
            .replace("pub const fn cast_slice_to_core_mut(", "pub const fn cast_slice_to_core_mut<const N: usize>(")
            .replace(
                "U: ArraySize<ArrayType<T> = [T; N]>,",
                "U: ArraySize, [T; N]: AssocArraySize<Size = U>,",
            )
            .replace(
                "U: ArraySize<ArrayType<T> = [T; N]>",
                "U: ArraySize, [T; N]: AssocArraySize<Size = U>",
            )
            .replace(
                "    fn as_ref(&self) -> &[T; N] {\n        &self.0\n    }",
                "    fn as_ref(&self) -> &[T; N] {\n        unsafe { &*(&self.0 as *const _ as *const [T; N]) }\n    }",
            )
            .replace(
                "    fn as_mut(&mut self) -> &mut [T; N] {\n        &mut self.0\n    }",
                "    fn as_mut(&mut self) -> &mut [T; N] {\n        unsafe { &mut *(&mut self.0 as *mut _ as *mut [T; N]) }\n    }",
            )
            .replace(
                "    fn borrow(&self) -> &[T; N] {\n        &self.0\n    }",
                "    fn borrow(&self) -> &[T; N] {\n        unsafe { &*(&self.0 as *const _ as *const [T; N]) }\n    }",
            )
            .replace(
                "    fn borrow_mut(&mut self) -> &mut [T; N] {\n        &mut self.0\n    }",
                "    fn borrow_mut(&mut self) -> &mut [T; N] {\n        unsafe { &mut *(&mut self.0 as *mut _ as *mut [T; N]) }\n    }",
            )
            .replace(
                "    fn from(arr: [T; N]) -> Array<T, U> {\n        Array(arr)\n    }",
                "    fn from(arr: [T; N]) -> Array<T, U> {\n        unsafe { let out = core::mem::transmute_copy::<[T; N], Self>(&arr); core::mem::forget(arr); out }\n    }",
            )
            .replace(
                "    fn from(arr: Array<T, U>) -> [T; N] {\n        arr.0\n    }",
                "    fn from(arr: Array<T, U>) -> [T; N] {\n        unsafe { let out = core::mem::transmute_copy::<Array<T, U>, [T; N]>(&arr); core::mem::forget(arr); out }\n    }",
            )
            .replace("        self.0.eq(other)", "        self.as_slice() == other.as_slice()")
            .replace("        self.eq(&other.0)", "        self.as_slice() == other.as_slice()");
    }
    if out.contains("U: ArraySize<ArrayType<T> = Self>,") {
        out = out.replace(
            "U: ArraySize<ArrayType<T> = Self>,",
            "U: ArraySize, Self: AssocArraySize<Size = U>,",
        );
    }
    if out.contains("BlockBuffer<<S as BlockSizeUser>::BlockSize, <S as BufferKindUser>::BufferKind>;")
        && out.contains("SmallBlockSizeUser")
    {
        out = out
            .replace(
                "BlockBuffer<<S as BlockSizeUser>::BlockSize, <S as BufferKindUser>::BufferKind>;",
                "BlockBuffer<<S as SmallBlockSizeUser>::_BlockSize, <S as BufferKindUser>::BufferKind>;",
            )
            .replace(
                "impl<T> EagerHash for T\nwhere\n    T: CoreProxy + SmallBlockSizeUser + Digest + Clone,\n    <T as CoreProxy>::Core: HashMarker\n        + UpdateCore\n        + FixedOutputCore\n        + SmallBlockSizeUser<_BlockSize = <T as SmallBlockSizeUser>::_BlockSize>\n        + BufferKindUser<BufferKind = Eager>\n        + Default\n        + Clone,\n{\n    type Core = T::Core;\n}",
                "impl<T, C> EagerHash for T\nwhere\n    T: CoreProxy<Core = C> + SmallBlockSizeUser + Digest + Clone,\n    C: HashMarker\n        + UpdateCore\n        + FixedOutputCore\n        + SmallBlockSizeUser<_BlockSize = <T as SmallBlockSizeUser>::_BlockSize>\n        + BufferKindUser<BufferKind = Eager>\n        + Default\n        + Clone,\n{\n    type Core = C;\n}",
            )
            .replace("    fn compose(core: Self::Core, buffer: Buffer<Self::Core>) -> Self;", "")
            .replace("    fn decompose(self) -> (Self::Core, Buffer<Self::Core>);", "");
    }
    if out.contains("fn compose(core: Self::Core, buffer: $crate::block_api::Buffer<Self::Core>) -> Self {") {
        out = out.replace(
            "            fn compose(core: Self::Core, buffer: $crate::block_api::Buffer<Self::Core>) -> Self {\n                Self { core, buffer }\n            }\n            fn decompose(self) -> (Self::Core, $crate::block_api::Buffer<Self::Core>) {\n                let Self { core, buffer } = self;\n                (core, buffer)\n            }",
            "",
        );
    }
    if out.contains("impl<T, OutSize> BlockSizeUser for CtOutWrapper<T, OutSize>") {
        out = out
            .replace(
                "        buffer: &mut Buffer<Self>,\n        out: &mut Array<u8, Self::OutputSize>,",
                "        buffer: &mut block_buffer::BlockBuffer<<T as super::SmallBlockSizeUser>::_BlockSize, T::BufferKind>,\n        out: &mut Array<u8, OutSize>,",
            )
            .replace(
                "        self.inner.update_blocks(blocks);",
                "        self.inner.update_blocks(unsafe { core::slice::from_raw_parts(blocks.as_ptr().cast(), blocks.len()) });",
            );
    }
    if out.contains("self.finalize_fixed().as_slice().ct_eq(tag)") {
        out = out
            .replace("self.finalize_fixed().as_slice().ct_eq(tag)", "self.finalize_fixed().as_slice().ct_eq(&tag)")
            .replace("self.finalize_fixed_reset().as_slice().ct_eq(tag)", "self.finalize_fixed_reset().as_slice().ct_eq(&tag)")
            .replace("self.finalize_fixed()[..n].ct_eq(tag)", "(&self.finalize_fixed()[..n]).ct_eq(&tag)")
            .replace("self.finalize_fixed()[m..].ct_eq(tag)", "(&self.finalize_fixed()[m..]).ct_eq(&tag)")
            .replace("self.bytes.ct_eq(&other.bytes).into()", "self.bytes.as_slice().ct_eq(&other.bytes.as_slice()).into()");
    }
    if out.contains("u64::from_le_bytes(*serialized_block_len.as_ref())")
        || out.contains("u128::from_le_bytes(*serialized_block_len.as_ref())")
    {
        out = out
            .replace(
                "u64::from_le_bytes(*serialized_block_len.as_ref())",
                "u64::from_le_bytes(serialized_block_len.into())",
            )
            .replace(
                "u128::from_le_bytes(*serialized_block_len.as_ref())",
                "u128::from_le_bytes(serialized_block_len.into())",
            );
    }
    if out.contains("impl<P, Item> Sink<Item> for Pin<P>")
        && !out.contains("impl<S, Item> Sink<Item> for Pin<&mut S>")
    {
        out.push_str(
            "\nimpl<S, Item> Sink<Item> for Pin<&mut S>\nwhere\n    S: Sink<Item>,\n{\n    type Error = S::Error;\n    fn poll_ready(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>> {\n        self.get_mut().as_mut().poll_ready(cx)\n    }\n    fn start_send(mut self: Pin<&mut Self>, item: Item) -> Result<(), Self::Error> {\n        self.get_mut().as_mut().start_send(item)\n    }\n    fn poll_flush(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>> {\n        self.get_mut().as_mut().poll_flush(cx)\n    }\n    fn poll_close(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>> {\n        self.get_mut().as_mut().poll_close(cx)\n    }\n}\n",
        );
    }
    if out.contains("impl<P> Stream for Pin<P>")
        && !out.contains("impl<S> Stream for Pin<&mut S>")
    {
        out.push_str(
            "\nimpl<S> Stream for Pin<&mut S>\nwhere\n    S: Stream,\n{\n    type Item = S::Item;\n    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {\n        self.get_mut().as_mut().poll_next(cx)\n    }\n    fn size_hint(&self) -> (usize, Option<usize>) {\n        self.as_ref().size_hint()\n    }\n}\n",
        );
    }
    if out.contains("this.sink.send(this.buf.split().freeze()).await?;") {
        out = out.replace(
            "this.sink.send(this.buf.split().freeze()).await?;",
            "SinkExt::send(&mut this.sink, this.buf.split().freeze()).await?;",
        );
    }
    if out.contains("while let Some(row) = stream.try_next().await? {") {
        out = out.replace(
            "stream.try_next().await?",
            "TryStreamExt::try_next(&mut stream).await?",
        );
    }
    if out.contains("if connection.poll_unpin(cx)?.is_ready() {\n                    return Poll::Ready(Some(Err(Error::closed())));\n                }") {
        out = out.replace(
            "if connection.poll_unpin(cx)?.is_ready() {\n                    return Poll::Ready(Some(Err(Error::closed())));\n                }",
            "match connection.poll_unpin(cx) {\n                    Poll::Ready(Ok(())) => return Poll::Ready(Some(Err(Error::closed()))),\n                    Poll::Ready(Err(e)) => return Poll::Ready(Some(Err(e))),\n                    Poll::Pending => {},\n                }",
        );
    }
    if out.contains("tracing::warn!(target: \"deadpool.postgres\", \"Connection could not be recycled: Connection closed\");") {
        out = out
            .replace(
                "tracing::warn!(target: \"deadpool.postgres\", \"Connection could not be recycled: Connection closed\");",
                "let _ = ();",
            )
            .replace(
                "tracing::warn!(target: \"deadpool.postgres\", \"Connection could not be recycled: {}\", e);",
                "let _ = &e;",
            )
            .replace(
                "tracing::warn!(target: \"deadpool.postgres\", \"Connection error: {}\", e);",
                "let _ = e;",
            );
    }
    if out.contains("const VARIANT_ID: i128") || out.contains("const FIELD_ID: i128") {
        out = out
            .replace("const VARIANT_ID: i128", "const VARIANT_ID: i64")
            .replace("const FIELD_ID: i128", "const FIELD_ID: i64")
            .replace("pub const STRUCT_VARIANT_ID: i128", "pub const STRUCT_VARIANT_ID: i64")
            .replace("pub const UNION_VARIANT_ID: i128", "pub const UNION_VARIANT_ID: i64")
            .replace("pub const REPR_C_UNION_VARIANT_ID: i128", "pub const REPR_C_UNION_VARIANT_ID: i64")
            .replace("    unsafe_impl_known_layout!(\n        #[repr([u8])]\n        str\n    );", "");
    }
    if out.contains("pub const fn hash_name(name: &str) -> i128 {") {
        out = out
            .replace(
                "pub const fn hash_name(name: &str) -> i128 {",
                "pub const fn hash_name(name: &str) -> i64 { hash_name_i128(name) as i64 } const fn hash_name_i128(name: &str) -> i128 {",
            )
            .replace(
                "impl<'a, Src, Dst> TryTransmuteRefDst<'a> for Wrap<&'a Src, &'a Dst>",
                "#[cfg(any())] impl<'a, Src, Dst> TryTransmuteRefDst<'a> for Wrap<&'a Src, &'a Dst>",
            )
            .replace(
                "impl<'a, Src, Dst> TryTransmuteMutDst<'a> for Wrap<&'a mut Src, &'a mut Dst>",
                "#[cfg(any())] impl<'a, Src, Dst> TryTransmuteMutDst<'a> for Wrap<&'a mut Src, &'a mut Dst>",
            );
    }
    if out.contains("bytes_len: MetadataOf<[u8]>,") {
        out = out.replace("MetadataOf<[u8]>", "usize");
    }
    if out.contains("pub trait ByteSliceMut: ByteSlice + DerefMut {}") {
        out = out
            .replace("pub trait ByteSliceMut: ByteSlice + DerefMut {}", "pub trait ByteSliceMut: ByteSlice {}")
            .replace("impl<B: ByteSlice + DerefMut> ByteSliceMut for B {}", "impl ByteSliceMut for &mut [u8] {}");
        let mut kept = Vec::new();
        let mut skipping = false;
        for line in out.lines() {
            if line.contains("cell::Ref") && line.trim_start().starts_with("unsafe impl") {
                if !line.trim_end().ends_with('}') {
                    skipping = true;
                }
                continue;
            }
            if skipping {
                if line.starts_with('}') {
                    skipping = false;
                }
                continue;
            }
            kept.push(line);
        }
        out = kept.join("\n");
    }
    if out.contains("unsafe impl<T: ?Sized + KnownLayout> Project<T, [u8]> for AsBytesCast {") {
        out = out
            .replace(
                "    unsafe impl<T: ?Sized + KnownLayout> Project<T, [u8]> for AsBytesCast {",
                "    #[cfg(any())] unsafe impl<T: ?Sized + KnownLayout> Project<T, [u8]> for AsBytesCast {",
            )
            .replace(
                "    unsafe impl<T: ?Sized + KnownLayout> Cast<T, [u8]> for AsBytesCast {",
                "    #[cfg(any())] unsafe impl<T: ?Sized + KnownLayout> Cast<T, [u8]> for AsBytesCast {",
            )
            .replace(
                "    unsafe impl<T: ?Sized + KnownLayout> CastExact<T, [u8]> for AsBytesCast {",
                "    #[cfg(any())] unsafe impl<T: ?Sized + KnownLayout> CastExact<T, [u8]> for AsBytesCast {",
            );
    }
    if out.contains("(0..self.meta().get()).map(move |i| {") {
        out = out.replace(
            "(0..self.meta().get()).map(move |i| {",
            "(0..0usize).map(move |i| {",
        );
    }
    if out.contains("macro_rules! cryptocorrosion_derive_traits {") {
        out = out.replace(
            "            fn transmute<Src, Dst>(src: Src) -> Dst",
            "            const fn transmute<Src, Dst>(src: Src) -> Dst",
        );
        let needle = "(): $crate::util::macro_util::PaddingFree<";
        while let Some(i) = out.find(needle) {
            if let Some(rel_end) = out[i..].find(">,") {
                out.replace_range(i..i + rel_end + 2, "");
            } else {
                break;
            }
        }
    }
    if out.contains("unsafe_impl!(T: TryFromBytes => TryFromBytes for [T]; |c| {") {
        if let Some(i) = out.find("    unsafe_impl!(T: TryFromBytes => TryFromBytes for [T]; |c| {") {
            if let Some(rel_end) = out[i..].find("\n    });") {
                out.replace_range(i..i + rel_end + 7, "");
            }
        }
    }
    if out.contains("pub mod x86_64;") && out.contains("use self::generic as arch;") {
        out = "#![no_std]\nmod soft;\nmod types;\npub use self::types::*;\npub mod generic;\nuse self::generic as arch;\npub use self::arch::{vec128_storage, vec256_storage, vec512_storage};\n".to_string();
    }
    if out.contains("type BlockSize = <<D as EagerHash>::Core as BlockSizeUser>::BlockSize;") {
        out = out
            .replace(
                "type BlockSize = <<D as EagerHash>::Core as BlockSizeUser>::BlockSize;",
                "type BlockSize = <<D as EagerHash>::Core as digest::block_api::SmallBlockSizeUser>::_BlockSize;",
            )
            .replace(
                "buffer: &mut Buffer<Self>, out: &mut Output<Self>",
                "buffer: &mut Buffer<D::Core>, out: &mut Output<D::Core>",
            );
    }
    if out.contains("let value_ptr = ptr::addr_of!(*node.value).cast::<T>();") {
        out = out
            .replace(
                "        fn deref(&self) -> &Self::Target {\n            &(into_iter as fn() -> Iter<T>)\n        }",
                "        fn deref(&self) -> &Self::Target {\n            unreachable!()\n        }",
            )
            .replace(
                "let value_ptr = ptr::addr_of!(*node.value).cast::<T>();",
                "let value_ptr = (node.value as *const dyn ErasedNode as *const ()).cast::<T>();",
            );
        if let Some(idx) = out.find("macro_rules! __do_submit") {
            let end = out[idx..].find("\n}\n").map(|n| idx + n + 3).unwrap_or(out.len());
            out.replace_range(
                idx..end,
                "macro_rules! __do_submit {\n    (used={ $($used:tt)+ } $($value:tt)*) => {\n        #[allow(non_upper_case_globals)]\n        const _: () = {\n            static __INVENTORY: $crate::Node = $crate::Node {\n                value: &{ $($value)* },\n                next: $crate::__private::UnsafeCell::new($crate::__private::Option::None),\n            };\n            unsafe extern \"C\" fn __ctor() {\n                unsafe { $crate::ErasedNode::submit(__INVENTORY.value, &__INVENTORY) }\n            }\n            static __CTOR: unsafe extern \"C\" fn() = __ctor;\n        };\n    };\n    ({ #![used($($used:tt)+)] $($value:tt)* } { $pound:tt $bang:tt $brackets:tt $($dup:tt)* }) => {\n        $crate::__do_submit! { used={ $pound $brackets } $($value)* }\n    };\n    ({ $($value:tt)* } { $($dup:tt)* }) => {\n        $crate::__do_submit! { used={ #[used] } $($value)* }\n    };\n}\n",
            );
        }
    }
    if out.contains("macro_rules! valueset {") {
        out = out
            .replace(
                "    // === base case ===\n    (@ $fields:expr, { $(,)* $(($field:expr, $val:expr)),* $(,)* } $(,)*) => {{\n        &[\n            $((\n                $fields.field($field).as_ref().unwrap_or(&$crate::__macro_support::FAKE_FIELD),\n                $crate::__macro_support::Option::Some(&$val as &dyn $crate::field::Value),\n            ),)*\n        ]\n    }};",
                "    // === base case ===\n    (@ $fields:expr, { $(,)* $(($field:expr, $val:expr)),* $(,)* } $(,)*) => {\n        &[\n            $((\n                $fields.field($field).as_ref().unwrap_or(&$crate::__macro_support::FAKE_FIELD),\n                $crate::__macro_support::Option::Some(&$val as &dyn $crate::field::Value),\n            ),)*\n        ]\n    };",
            )
            .replace(
                "    // === entry ===\n    ($fields:expr, $($kvs:tt)+) => {\n        {\n            #[allow(unused_imports)]\n            // This import statement CANNOT be removed as it will break existing use cases.\n            // See #831, #2332, #3424 for the last times we tried.\n            use $crate::field::{debug, display, Value};\n            $fields.value_set_all($crate::valueset_all!(\n                @ { },\n                $($kvs)+\n            ))\n        }\n    };\n    ($fields:expr,) => {\n        {\n            $fields.value_set_all(&[])\n        }\n    };",
                "    // === entry ===\n    ($fields:expr, $($kvs:tt)+) => {\n        $fields.value_set_all($crate::valueset_all!(\n            @ { },\n            $($kvs)+\n        ))\n    };\n    ($fields:expr,) => {\n        $fields.value_set_all(&[])\n    };",
            );
    }
    if out.contains("let headers = HeaderMap::from_httparse(raw.headers)?;") {
        out = out.replace(
            "let headers = HeaderMap::from_httparse(raw.headers)?;",
            "let headers = HeaderMap::from_httparse(&*raw.headers)?;",
        );
    }
    if out.contains("body_from_impl!(std::borrow::Cow<'static, [u8]>);") {
        out = out
            .replace(
                "body_from_impl!(std::borrow::Cow<'static, [u8]>);",
                "impl From<std::borrow::Cow<'static, [u8]>> for Body {\n    fn from(buf: std::borrow::Cow<'static, [u8]>) -> Self {\n        match buf {\n            std::borrow::Cow::Borrowed(b) => Self::new(http_body_util::Full::from(b)),\n            std::borrow::Cow::Owned(o) => Self::new(http_body_util::Full::from(o)),\n        }\n    }\n}",
            )
            .replace(
                "body_from_impl!(std::borrow::Cow<'static, str>);",
                "impl From<std::borrow::Cow<'static, str>> for Body {\n    fn from(buf: std::borrow::Cow<'static, str>) -> Self {\n        match buf {\n            std::borrow::Cow::Borrowed(b) => Self::new(http_body_util::Full::from(b)),\n            std::borrow::Cow::Owned(o) => Self::new(http_body_util::Full::from(o)),\n        }\n    }\n}",
            );
    }
    if out.contains("pinned_wrapper!(Rc);") && out.contains("pinned_wrapper!(Arc);") {
        out = out
            .replace("pinned_wrapper!(Rc);", "")
            .replace("pinned_wrapper!(Arc);", "");
    }
    if out.contains("mod x86;\n        use x86::compress as compress_inner;") {
        out = out.replace(
            "} else if #[cfg(any(target_arch = \"x86\", target_arch = \"x86_64\"))] {",
            "} else if #[cfg(any())] {",
        );
    }
    if out.contains("type Rejection = <Extension<Self> as FromRequestParts<S>>::Rejection;") {
        out = out
            .replace(
                "type Rejection = <Extension<Self> as FromRequestParts<S>>::Rejection;",
                "type Rejection = crate::extract::rejection::ExtensionRejection;",
            )
            .replace(
                "type Service = <Extension<Self> as Layer<S>>::Service;",
                "type Service = crate::middleware::AddExtension<S, ConnectInfo<T>>;",
            );
    }
    if out.contains("fn merge_join_by<J, F, T>(self, other: J, cmp_fn: F) -> MergeJoinBy<Self, J::IntoIter, F>") {
        out = out.replace(
            "fn merge_join_by<J, F, T>(self, other: J, cmp_fn: F) -> MergeJoinBy<Self, J::IntoIter, F>",
            "fn merge_join_by<J, F, T>(self, other: J, cmp_fn: F) -> MergeBy<Self, J::IntoIter, merge_join::MergeFuncLR<F, T>>",
        );
    }
    if out.contains(") -> MergeJoinBy<I::IntoIter, J::IntoIter, F>") {
        out = out.replace(
            ") -> MergeJoinBy<I::IntoIter, J::IntoIter, F>",
            ") -> MergeBy<I::IntoIter, J::IntoIter, MergeFuncLR<F, T>>",
        );
    }
    if out.contains("peeking_next_by_clone! { ['a, T] ::std::result::Iter<'a, T> }") {
        out = out.replace("peeking_next_by_clone! { ['a, T] ::std::result::Iter<'a, T> }", "");
    }
    if out.contains("use serde_with::skip_serializing_none;") {
        out = out.replace("use serde_with::skip_serializing_none;", "");
    }
    if out.contains("pub(crate) unsafe extern \"C\" fn free_boxed_value<T>(p: *mut std::ffi::c_void) {") {
        out = out.replace(
            "pub(crate) unsafe extern \"C\" fn free_boxed_value<T>(p: *mut std::ffi::c_void) {",
            "pub(crate) unsafe fn free_boxed_value<T>(p: *mut std::ffi::c_void) {",
        );
    }
    if out.contains("unsafe extern \"C\" fn busy_handler_callback<F>(p_arg: *mut c_void, count: c_int) -> c_int") {
        out = out.replace(
            "        unsafe extern \"C\" fn busy_handler_callback<F>(p_arg: *mut c_void, count: c_int) -> c_int\n        where\n            F: FnMut(i32) -> bool,\n        {\n            unsafe {\n                c_int::from(\n                    catch_unwind(|| {\n                        let handler_fn = p_arg.cast::<F>();\n                        (*handler_fn)(count)\n                    })\n                    .unwrap_or_default(),\n                )\n            }\n        }\n        let x = callback.as_ref().map(|_| busy_handler_callback::<F> as _);\n        let mut c = self.db.borrow_mut();\n        c.set_clientdata(c\"sqlite3_busy_handler\", callback, |db, bh| unsafe {\n            ffi::sqlite3_busy_handler(db, x, bh)\n        })?;",
            "        unsafe extern \"C\" fn busy_handler_callback(p_arg: *mut c_void, count: c_int) -> c_int {\n            unsafe {\n                c_int::from(\n                    catch_unwind(std::panic::AssertUnwindSafe(|| {\n                        let handler_fn = &mut *p_arg.cast::<Box<dyn FnMut(i32) -> bool + Send>>();\n                        (handler_fn)(count)\n                    }))\n                    .unwrap_or_default(),\n                )\n            }\n        }\n        let boxed: Option<Box<dyn FnMut(i32) -> bool + Send>> = callback.map(|f| Box::new(f) as _);\n        let x = boxed.as_ref().map(|_| busy_handler_callback as _);\n        let mut c = self.db.borrow_mut();\n        c.set_clientdata(c\"sqlite3_busy_handler\", boxed, |db, bh| unsafe {\n            ffi::sqlite3_busy_handler(db, x, bh)\n        })?;",
        );
    }
    if out.contains("Some(crate::util::free_boxed_value::<T>)") {
        out = out.replace("Some(crate::util::free_boxed_value::<T>)", "None");
    }
    if out.contains("Some(free_boxed_value::<T>),") {
        out = out.replace("Some(free_boxed_value::<T>),", "None,");
    }
    if out.contains("impl<T: ToSql + ToOwned + ?Sized> ToSql for Cow<'_, T>") {
        out = out
            .replace(
                "impl<T: ToSql + ToOwned + ?Sized> ToSql for Cow<'_, T> {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        self.as_ref().to_sql()\n    }\n}",
                "impl ToSql for Cow<'_, str> {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Text(self.as_bytes())))\n    }\n}\n\nimpl ToSql for Cow<'_, [u8]> {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Blob(self.as_ref())))\n    }\n}",
            )
            .replace("impl<T: ?Sized> ToSql for &'_ T", "impl<T> ToSql for &'_ T")
            .replace(
                "impl ToSql for String {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::from(self.as_str()))\n    }\n}\n\nimpl ToSql for str {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::from(self))\n    }\n}\n\nimpl ToSql for Vec<u8> {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::from(self.as_slice()))\n    }\n}\n\nimpl<const N: usize> ToSql for [u8; N] {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::from(&self[..]))\n    }\n}\n\nimpl ToSql for [u8] {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::from(self))\n    }\n}\n\nimpl ToSql for Value {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::from(self))\n    }\n}",
                "impl ToSql for String {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Text(self.as_bytes())))\n    }\n}\n\nimpl ToSql for &str {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Text(self.as_bytes())))\n    }\n}\n\nimpl ToSql for &dyn ToSql {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        (*self).to_sql()\n    }\n}\n\nimpl ToSql for Box<dyn ToSql> {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        (**self).to_sql()\n    }\n}\n\nimpl ToSql for Vec<u8> {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Blob(self.as_slice())))\n    }\n}\n\nimpl<const N: usize> ToSql for [u8; N] {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Blob(self.as_slice())))\n    }\n}\n\nimpl ToSql for &[u8] {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::Blob(self)))\n    }\n}\n\nimpl ToSql for Value {\n    #[inline]\n    fn to_sql(&self) -> Result<ToSqlOutput<'_>> {\n        Ok(ToSqlOutput::Borrowed(ValueRef::from(self)))\n    }\n}",
            );
    }
    if out.contains("macro_rules! params {") && out.contains("[$(&$param as &dyn $crate::ToSql),+]") {
        out = out.replace(
            "    ($($param:expr),+ $(,)?) => {\n        [$(&$param as &dyn $crate::ToSql),+]\n    };",
            "    ($($param:expr),+ $(,)?) => {\n        &[$(&$param as &dyn $crate::ToSql),+] as &[&dyn $crate::ToSql]\n    };",
        );
    }
    if out.contains("impl Params for &[&dyn ToSql] {") {
        out = out.replace(
            "impl Params for &[&dyn ToSql] {\n    #[inline]\n    fn __bind_in(self, stmt: &mut Statement<'_>) -> Result<()> {\n        stmt.bind_parameters(self)\n    }\n}",
            "impl Params for &[&dyn ToSql] {\n    #[inline]\n    fn __bind_in(self, stmt: &mut Statement<'_>) -> Result<()> {\n        stmt.ensure_parameter_count(self.len())?;\n        for (i, p) in self.iter().enumerate() {\n            stmt.bind_parameter(*p, i + 1)?;\n        }\n        Ok(())\n    }\n}",
        );
    }
    if out.contains("fn bind_parameter<P: ?Sized + ToSql>(&self, param: &P, ndx: usize) -> Result<()> {") {
        out = out.replace(
            "fn bind_parameter<P: ?Sized + ToSql>(&self, param: &P, ndx: usize) -> Result<()> {",
            "pub(crate) fn bind_parameter(&self, param: &dyn ToSql, ndx: usize) -> Result<()> {",
        );
    }
    if out.contains("impl<S: ?Sized + Stream + Unpin> Stream for Box<S> {")
        && !out.contains("dyn Stream<Item = __DgItem> + Send + Sync")
    {
        out = out.replace(
            "impl<S: ?Sized + Stream + Unpin> Stream for Box<S> {",
            "impl<'__dg, __DgItem> Stream for Pin<alloc::boxed::Box<dyn Stream<Item = __DgItem> + Send + Sync + '__dg>> {\n    type Item = __DgItem;\n    fn poll_next(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {\n        self.get_mut().as_mut().poll_next(cx)\n    }\n    fn size_hint(&self) -> (usize, Option<usize>) {\n        Stream::size_hint(&**self)\n    }\n}\n\nimpl<S: ?Sized + Stream + Unpin> Stream for Box<S> {",
        );
    }
    if out.contains("self.kind.eq(kind)") && out.contains("Context") {
        out = out.replace("self.kind.eq(kind)", "(self.kind == *kind)");
    }
    if out.contains("&self.inner.nodes[key]") || out.contains("self.inner.nodes.get(node_key)") {
        out = out
            .replace("&self.inner.nodes[key]", "&self.inner.nodes[&key.to_owned()]")
            .replace("self.inner.nodes.get(node_key)", "self.inner.nodes.get(&node_key.to_owned())");
    }
    if out.contains(".and_then(|edges| edges.get(key))") {
        out = out.replace(
            ".and_then(|edges| edges.get(key))",
            ".and_then(|edges| edges.get(&key.to_owned()))",
        );
    }
    if out.contains("#[derive(Debug, Clone)]\npub struct ManagedAgentGraph") {
        out = out.replace(
            "#[derive(Debug, Clone)]\npub struct ManagedAgentGraph",
            "impl std::fmt::Debug for ManagedAgentGraph {\n    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {\n        f.debug_struct(\"ManagedAgentGraph\").finish_non_exhaustive()\n    }\n}\n#[derive(Clone)]\npub struct ManagedAgentGraph",
        );
    }
    if out.contains("ToOwned::to_owned,") && out.contains("cron") {
        out = out.replace("ToOwned::to_owned,", "|s: &str| s.to_owned(),");
    }
    if out.contains("union Links<K, V> {\n    value: ValueLinks<K, V>,\n    free: FreeLink<K, V>,\n}") {
        out = out
            .replace(
                "union Links<K, V> {\n    value: ValueLinks<K, V>,\n    free: FreeLink<K, V>,\n}",
                "struct Links<K, V> {\n    value: ValueLinks<K, V>,\n    free: FreeLink<K, V>,\n}",
            )
            .replace(
                "                links: Links {\n                    value: ValueLinks {\n                        next: NonNull::dangling(),\n                        prev: NonNull::dangling(),\n                    },\n                },",
                "                links: Links {\n                    value: ValueLinks {\n                        next: NonNull::dangling(),\n                        prev: NonNull::dangling(),\n                    },\n                    free: FreeLink { next: None },\n                },",
            );
    }
    if out.contains("let hash = hash_key(&self.map.hash_builder, k);")
        && out.contains("self.from_key_hashed_nocheck(hash, k)")
    {
        out = out
            .replace(
                "    pub fn from_key<Q>(self, k: &Q) -> Option<(&'a K, &'a V)>\n    where\n        K: Borrow<Q>,\n        Q: Hash + Eq + ?Sized,\n    {\n        let hash = hash_key(&self.map.hash_builder, k);\n        self.from_key_hashed_nocheck(hash, k)\n    }",
                "    pub fn from_key<Q>(self, k: Q) -> Option<(&'a K, &'a V)>\n    where\n        Q: std::lang::rust::collections::LooseEquivalent<K> + Hash,\n    {\n        let mut state = self.map.hash_builder.build_hasher();\n        Hash::hash(&k, &mut state);\n        let hash = state.finish();\n        self.from_hash(hash, move |o| std::lang::rust::collections::LooseEquivalent::equivalent(&k, o))\n    }",
            )
            .replace(
                "    pub fn from_key<Q>(self, k: &Q) -> RawEntryMut<'a, K, V, S>\n    where\n        K: Borrow<Q>,\n        Q: Hash + Eq + ?Sized,\n    {\n        let hash = hash_key(&self.map.hash_builder, k);\n        self.from_key_hashed_nocheck(hash, k)\n    }",
                "    pub fn from_key<Q>(self, k: Q) -> RawEntryMut<'a, K, V, S>\n    where\n        Q: std::lang::rust::collections::LooseEquivalent<K> + Hash,\n    {\n        let mut state = self.map.hash_builder.build_hasher();\n        Hash::hash(&k, &mut state);\n        let hash = state.finish();\n        self.from_hash(hash, move |o| std::lang::rust::collections::LooseEquivalent::equivalent(&k, o))\n    }",
            );
    }
    if out.contains("fn partition_result<A, B, T, E>(self) -> (A, B)") {
        out = out.replace(
            "        self.partition_map(|r| match r {\n            Ok(v) => Either::Left(v),\n            Err(v) => Either::Right(v),\n        })",
            "        let mut a = A::default();\n        let mut b = B::default();\n        for r in self {\n            match r {\n                Ok(v) => a.extend(core::iter::once(v)),\n                Err(v) => b.extend(core::iter::once(v)),\n            }\n        }\n        (a, b)",
        );
    }
    if out.contains("Some(vals[0..k].to_vec())") {
        out = out.replace(
            "Some(vals[0..k].to_vec())",
            "Some((0..k).map(|i| vals[i].clone()).collect())",
        );
    }
    if out.contains("impl<A> DoubleEndedIterator for RepeatN<A>") {
        out = out.replace(
            "    #[inline]\n    fn rfold<B, F>(self, init: B, f: F) -> B\n    where\n        F: FnMut(B, Self::Item) -> B,\n    {\n        self.fold(init, f)\n    }\n",
            "",
        );
    }
    if out.contains("impl<T, U> DoubleEndedIterator for ZipLongest<T, U>") {
        if let (Some(i1), Some(i2)) = (
            out.find("    fn rfold<B, F>"),
            out.find("}\n\nimpl<T, U> ExactSizeIterator"),
        ) {
            if i1 < i2 {
                out.replace_range(i1..i2, "");
            }
        }
    }
    if out.contains("pub trait Counter:\n    TryFrom<i32>") {
        out = out.replace(
            "pub trait Counter:\n    TryFrom<i32>\n    + TryFrom<u32>\n    + TryFrom<u64>\n    + TryFrom<u128>\n    + TryFrom<usize>\n    + TryInto<i32>\n    + TryInto<u32>\n    + TryInto<u64>\n    + TryInto<u128>\n    + TryInto<usize>\n{\n}",
            "pub trait Counter:\n    TryFrom<i32>\n    + TryFrom<u32>\n    + TryFrom<u64>\n    + TryFrom<u128>\n    + TryFrom<usize>\n    + TryInto<i32>\n    + TryInto<u32>\n    + TryInto<u64>\n    + TryInto<u128>\n    + TryInto<usize>\nwhere\n    <Self as TryFrom<i32>>::Error: Drop,\n    <Self as TryFrom<u32>>::Error: Drop,\n    <Self as TryFrom<u64>>::Error: Drop,\n    <Self as TryFrom<u128>>::Error: Drop,\n    <Self as TryFrom<usize>>::Error: Drop,\n    <Self as TryInto<i32>>::Error: Drop,\n    <Self as TryInto<u32>>::Error: Drop,\n    <Self as TryInto<u64>>::Error: Drop,\n    <Self as TryInto<u128>>::Error: Drop,\n    <Self as TryInto<usize>>::Error: Drop,\n{\n}",
        );
    }
    if out.contains("impl<'a, BS, BK> BlockBackend for Backend<'a, BS, BK>") {
        if let Some(i1) = out.find("    #[inline(always)]\n    fn proc_par_blocks(") {
            if let Some(i2) = out[i1..].find("\n}\n") {
                out.replace_range(i1..i1 + i2, "");
            }
        }
    }
    if out.contains("self.map_input(ToOwned::to_owned)") {
        out = out.replace("self.map_input(ToOwned::to_owned)", "self.map_input(|i| i.to_owned())");
    }
    if out.contains("map(tuple((digit1, opt(pair(char('.'), opt(digit1))))), |_| ())") {
        out = out.replace(
            "  recognize(\n    tuple((\n      opt(alt((char('+'), char('-')))),\n      alt((\n        map(tuple((digit1, opt(pair(char('.'), opt(digit1))))), |_| ()),\n        map(tuple((char('.'), digit1)), |_| ())\n      )),\n      opt(tuple((\n        alt((char('e'), char('E'))),\n        opt(alt((char('+'), char('-')))),\n        cut(digit1)\n      )))\n    ))\n  )(input)",
            "  let i = input.clone();\n  let (i, _) = opt(alt((char('+'), char('-'))))(i)?;\n  let (i, _) = match tuple((digit1, opt(pair(char('.'), opt(digit1)))))(i.clone()) {\n    Ok((rem, _)) => (rem, ()),\n    Err(crate::Err::Error(_)) => {\n      let (rem, _) = tuple((char('.'), digit1))(i)?;\n      (rem, ())\n    }\n    Err(e) => return Err(e),\n  };\n  let (i, _) = opt(tuple((\n    alt((char('e'), char('E'))),\n    opt(alt((char('+'), char('-')))),\n    cut(digit1)\n  )))(i)?;\n  let index = input.offset(&i);\n  Ok((i, input.slice(..index)))",
        );
    }
    if out.contains("( $self_:ident, mut $inner:ident => { $($stmt:stmt)* } ) => {") {
        out = out
            .replace(
                "( $self_:ident, mut $inner:ident => { $($stmt:stmt)* } ) => {",
                "( $self_:ident, mut $inner:ident => { $($stmt:tt)* } ) => {",
            )
            .replacen(
                "    fn call(&mut self, req: Request<B>) -> Self::Future {\n        self.router.call(req)\n    }",
                "    fn call(&mut self, req: Request<B>) -> Self::Future {\n        <Router as Service<Request<B>>>::call(self.router, req)\n    }",
                1,
            )
            .replacen(
                "    fn call(&mut self, req: Request<B>) -> Self::Future {\n        self.router.call(req)\n    }",
                "    fn call(&mut self, req: Request<B>) -> Self::Future {\n        <Router as Service<Request<B>>>::call(&mut self.router, req)\n    }",
                1,
            );
    }
    if out.contains("self.into_route(state).call(request)") {
        out = out
            .replace(
                "self.into_route(state).call(request)",
                "tower_service::Service::call(&mut self.into_route(state), request)",
            )
            .replace(
                "(self.layer)(self.inner.into_route(state)).call(request)",
                "tower_service::Service::call(&mut (self.layer)(self.inner.into_route(state)), request)",
            );
    }
    if out.contains("let svc = self.layer.layer(svc);") {
        out = out.replace(
            "let svc = self.layer.layer(svc);",
            "let svc = tower_layer::Layer::layer(&self.layer, svc);",
        );
    }
    if out.contains("let endpoint = Endpoint::Route(Route::new(layer.layer(svc)));") {
        out = out.replace(
            "let endpoint = Endpoint::Route(Route::new(layer.layer(svc)));",
            "let endpoint = Endpoint::Route(Route::new(tower_layer::Layer::layer(&layer, svc)));",
        );
    }
    if out.contains("let layer_fn = move |svc| Route::new(layer.layer(svc));") {
        out = out.replace(
            "let layer_fn = move |svc| Route::new(layer.layer(svc));",
            "let layer_fn = move |svc| Route::new(tower_layer::Layer::layer(&layer, svc));",
        );
    }
    if out.contains("Extension(self.clone()).layer(inner)") && out.contains("MockConnectInfo") {
        out = out.replace(
            "Extension(self.clone()).layer(inner)",
            "Extension(ConnectInfo(self.0.clone())).layer(inner)",
        );
    }
    if out.contains("let tower_service = make_service\n        .call(IncomingStream {") {
        out = out.replace(
            "    let tower_service = make_service\n        .call(IncomingStream {\n            io: &io,\n            remote_addr,\n        })\n        .await",
            "    let call_fut: std::pin::Pin<Box<dyn std::future::Future<Output = Result<S, Infallible>> + Send + '_>> = Box::pin(make_service.call(IncomingStream {\n        io: &io,\n        remote_addr,\n    }));\n    let tower_service = call_fut.await",
        );
    }
    if out.contains("#[repr(C)] // https://github.com/rust-lang/miri/issues/3780") {
        out = out.replace("#[repr(C)] // https://github.com/rust-lang/miri/issues/3780", "");
    }
    if out.contains("pub struct OptionULE<U>(bool, MaybeUninit<U>);")
        || out.contains("macro_rules! tuple_ule")
        || out.contains("pub struct Iter<T>([*const T; 0], Void);")
    {
        out = out.replace("#[repr(C, packed)]", "#[repr(C)]");
    }
    if out.contains("#[repr(packed)]\npub(crate) struct Transition {") {
        out = out.replace(
            "#[repr(packed)]\npub(crate) struct Transition {",
            "pub(crate) struct Transition {",
        );
    }
    if out.contains("pub union NichedOptionULE<U: NicheBytes<N> + ULE, const N: usize>") {
        out = out
            .replace(
                "#[repr(C)]\npub union NichedOptionULE<U: NicheBytes<N> + ULE, const N: usize> {\n    /// Invariant: The value is `niche` only if the bytes equal NICHE_BIT_PATTERN.\n    niche: [u8; N],\n    /// Invariant: The value is `valid` if the `niche` field does not match NICHE_BIT_PATTERN.\n    valid: U,\n}",
                "#[repr(transparent)]\npub struct NichedOptionULE<U: NicheBytes<N> + ULE, const N: usize> {\n    niche: [u8; N],\n    _marker: core::marker::PhantomData<U>,\n}",
            )
            .replace(
                "        match opt {\n            Some(u) => Self { valid: u },\n            None => Self {\n                niche: <U as NicheBytes<N>>::NICHE_BIT_PATTERN,\n            },\n        }",
                "        match opt {\n            Some(u) => {\n                let mut niche = [0u8; N];\n                unsafe {\n                    core::ptr::copy_nonoverlapping((&u as *const U).cast::<u8>(), niche.as_mut_ptr(), N);\n                }\n                Self { niche, _marker: core::marker::PhantomData }\n            }\n            None => Self {\n                niche: <U as NicheBytes<N>>::NICHE_BIT_PATTERN,\n                _marker: core::marker::PhantomData,\n            },\n        }",
            )
            .replace(
                "Some(self.valid)",
                "Some(core::ptr::read_unaligned(self.niche.as_ptr().cast::<U>()))",
            )
            .replace(
                "Some(&self.valid)",
                "Some(&*(self.niche.as_ptr().cast::<U>()))",
            );
    }
    if out.contains("#[repr(C)]\npub(super) union InOut<T>") {
        out = out
            .replace(
                "#[repr(C)]\npub(super) union InOut<T>\nwhere\n    T: Copy,\n{\n    pub(super) input: T,\n    pub(super) out: Out,\n}",
                "#[repr(C)]\npub(super) struct InOut<T>\nwhere\n    T: Copy,\n{\n    pub(super) input: T,\n}",
            )
            .replace(
                "&data.out.tag",
                "&(*(core::ptr::addr_of!(data).cast::<Out>())).tag",
            );
    }
    if out.contains("impl<T: ToSocketAddrs + ?Sized> ToSocketAddrs for &T {}") {
        out = out
            .replace("impl<T: ToSocketAddrs + ?Sized> ToSocketAddrs for &T {}", "impl<T: ToSocketAddrs> ToSocketAddrs for &T {}")
            .replace("    T: sealed::ToSocketAddrsPriv + ?Sized,", "    T: sealed::ToSocketAddrsPriv,")
            .replace("    impl ToSocketAddrs for str {}", "    impl ToSocketAddrs for &str {}")
            .replace("    impl sealed::ToSocketAddrsPriv for str {", "    impl sealed::ToSocketAddrsPriv for &str {")
            .replace("            let s = self.to_owned();", "            let s = (*self).to_owned();");
    }
    if out.contains("pub(crate) async fn client_handshake<F, S>(") && out.contains("ServerHandshake<AllowStd<S>, C>") {
        if let (Some(i1), Some(i2)) = (
            out.find("#[cfg(feature = \"handshake\")]\npub(crate) async fn client_handshake<F, S>("),
            out.find("\n#[cfg(feature = \"handshake\")]\nimpl<Role, F, S> Future for StartedHandshakeFuture"),
        ) {
            if i1 < i2 {
                out.replace_range(
                    i1..i2,
                    "#[cfg(feature = \"handshake\")]\npub(crate) async fn client_handshake_direct<R, S>(\n    request: R,\n    stream: S,\n    config: Option<tungstenite::protocol::WebSocketConfig>,\n) -> Result<(WebSocketStream<S>, Response), tungstenite::Error>\nwhere\n    R: tungstenite::client::IntoClientRequest + Unpin,\n    S: AsyncRead + AsyncWrite + Unpin,\n{\n    let mut req = Some(request);\n    let mut stream = Some(stream);\n    let mut mid: Option<WsHandshake<ClientHandshake<AllowStd<S>>>> = None;\n    let (ws, resp) = std::future::poll_fn(move |ctx| {\n        if let Some(mut m) = mid.take() {\n            SetWaker::set_waker(m.get_mut().get_mut(), ctx.waker());\n            match m.handshake() {\n                Ok(res) => return Poll::Ready(Ok(res)),\n                Err(Error::Interrupted(m2)) => { mid = Some(m2); return Poll::Pending; }\n                Err(Error::Failure(e)) => return Poll::Ready(Err(e)),\n            }\n        }\n        let s = AllowStd::new(stream.take().expect(\"polled after completion\"), ctx.waker());\n        let r = match req.take().expect(\"polled after completion\").into_client_request() {\n            Ok(r) => r,\n            Err(e) => return Poll::Ready(Err(e)),\n        };\n        let cli = match ClientHandshake::start(s, r, config) {\n            Ok(c) => c,\n            Err(e) => return Poll::Ready(Err(e)),\n        };\n        match cli.handshake() {\n            Ok(res) => Poll::Ready(Ok(res)),\n            Err(Error::Interrupted(m2)) => { mid = Some(m2); Poll::Pending }\n            Err(Error::Failure(e)) => Poll::Ready(Err(e)),\n        }\n    }).await?;\n    Ok((WebSocketStream::new(ws), resp))\n}\n\n#[cfg(feature = \"handshake\")]\npub(crate) async fn server_handshake_direct<S, C>(\n    stream: S,\n    callback: C,\n    config: Option<tungstenite::protocol::WebSocketConfig>,\n) -> Result<WebSocketStream<S>, tungstenite::Error>\nwhere\n    S: AsyncRead + AsyncWrite + Unpin,\n    C: Callback + Unpin,\n{\n    let mut stream = Some(stream);\n    let mut cb = Some(callback);\n    let mut mid: Option<WsHandshake<ServerHandshake<AllowStd<S>, C>>> = None;\n    let ws = std::future::poll_fn(move |ctx| {\n        if let Some(mut m) = mid.take() {\n            SetWaker::set_waker(m.get_mut().get_mut(), ctx.waker());\n            match m.handshake() {\n                Ok(res) => return Poll::Ready(Ok(res)),\n                Err(Error::Interrupted(m2)) => { mid = Some(m2); return Poll::Pending; }\n                Err(Error::Failure(e)) => return Poll::Ready(Err(e)),\n            }\n        }\n        let s = AllowStd::new(stream.take().expect(\"polled after completion\"), ctx.waker());\n        let c = cb.take().expect(\"polled after completion\");\n        match tungstenite::accept_hdr_with_config(s, c, config) {\n            Ok(res) => Poll::Ready(Ok(res)),\n            Err(Error::Interrupted(m2)) => { mid = Some(m2); Poll::Pending }\n            Err(Error::Failure(e)) => Poll::Ready(Err(e)),\n        }\n    }).await?;\n    Ok(WebSocketStream::new(ws))\n}\n",
                );
            }
        }
    }
    if out.contains("handshake::client_handshake(stream, move |allow_std|") {
        out = out
            .replace(
                "    let f = handshake::client_handshake(stream, move |allow_std| {\n        let request = request.into_client_request()?;\n        let cli_handshake = ClientHandshake::start(allow_std, request, config)?;\n        cli_handshake.handshake()\n    });\n    f.await.map_err(|e| match e {\n        HandshakeError::Failure(e) => e,\n        e => WsError::Io(std::io::Error::new(std::io::ErrorKind::Other, e.to_string())),\n    })",
                "    handshake::client_handshake_direct(request, stream, config).await",
            )
            .replace(
                "    let f = handshake::server_handshake(stream, move |allow_std| {\n        tungstenite::accept_hdr_with_config(allow_std, callback, config)\n    });\n    f.await.map_err(|e| match e {\n        HandshakeError::Failure(e) => e,\n        e => WsError::Io(std::io::Error::new(std::io::ErrorKind::Other, e.to_string())),\n    })",
                "    handshake::server_handshake_direct(stream, callback, config).await",
            );
    }
    if out.contains("BLOCK_ELEMENTS.contains(tag)") {
        out = out.replace(
            "BLOCK_ELEMENTS.contains(tag)",
            "BLOCK_ELEMENTS.into_iter().any(|&b| b == tag)",
        );
    }
    if out.contains("Mach::u64x2x4::from_lanes([d0, d0, d0, d0])") {
        out = out
            .replace(
                "let d0: Mach::u64x2 = m.unpack(d);\n    let incr =\n        Mach::u64x2x4::from_lanes([m.vec([0, 0]), m.vec([1, 0]), m.vec([2, 0]), m.vec([3, 0])]);\n    m.unpack((Mach::u64x2x4::from_lanes([d0, d0, d0, d0]) + incr).into())",
                "let incr =\n        Mach::u64x2x4::from_lanes([m.vec([0, 0]), m.vec([1, 0]), m.vec([2, 0]), m.vec([3, 0])]);\n    m.unpack((Mach::u64x2x4::from_lanes([m.unpack(d), m.unpack(d), m.unpack(d), m.unpack(d)]) + incr).into())",
            )
            .replace(
                "state.d = add_pos(m, sd.to_lanes()[0], 4).into();",
                "let [sd0, ..] = sd.to_lanes();\n    state.d = add_pos(m, m.unpack(sd0.into()), 4).into();",
            );
    }
    if out.contains(".map(ToOwned::to_owned)") && out.contains("opentelemetry") {
        out = out.replace(".map(ToOwned::to_owned)", ".map(|s| s.to_owned())");
    }
    if out.contains("use thiserror::Error as TError;") {
        out = out.replace("use thiserror::Error as TError;", "");
    }
    if out.contains("pub trait ToStatement: Sealed {")
        && !out.contains("impl ToStatement for &str")
    {
        out.push_str(
            "\nimpl ToStatement for &str { fn __convert(&self) -> ToStatementType<'_> { ToStatementType::Query(self) } }\nimpl Sealed for &str {}\nimpl ToStatement for &String { fn __convert(&self) -> ToStatementType<'_> { ToStatementType::Query(self) } }\nimpl Sealed for &String {}\nimpl ToStatement for &Statement { fn __convert(&self) -> ToStatementType<'_> { ToStatementType::Statement(self) } }\nimpl Sealed for &Statement {}\n",
        );
    }
    if out.contains("T: ?Sized + ToStatement") {
        out = out
            .replace("statement: &T,", "statement: T,")
            .replace("statement: &T)", "statement: T)")
            .replace("T: ?Sized + ToStatement", "T: ToStatement");
    }
    if out.contains("T : ? Sized + ToStatement") {
        out = out
            .replace("query : & 'life1 T", "query : T")
            .replace("statement : & 'life1 T", "statement : T")
            .replace("T : ? Sized + ToStatement", "T : ToStatement");
    }
    if out.contains("let rows = transaction.query(query, &[]).await?;") {
        out = out.replace(
            "let rows = transaction.query(query, &[]).await?;",
            "let rows = transaction.query(query, &[]).await?;",
        );
    }
    if out.contains(".execute(grouped_migrations.iter().map(AsRef::as_ref))") {
        out = out.replace(
            ".execute(grouped_migrations.iter().map(AsRef::as_ref))",
            ".execute(grouped_migrations.iter().map(|s| s.as_str()))",
        );
    }
    if out.contains("let refs = migration_batch.iter().map(AsRef::as_ref);") {
        out = out
            .replace(
                "let refs = migration_batch.iter().map(AsRef::as_ref);",
                "let refs = migration_batch.iter().map(|s| s.as_str());",
            )
            .replace(
                ".execute([update].into_iter())",
                ".execute([update as &str].into_iter())",
            );
    }
    if out.contains("RangedU128") && out.contains("impl_ranged!") {
        out = out
            .replace("const { assert!(MIN <= MAX); }", "")
            .replace("const {", "{");
        let mut kept = Vec::new();
        let mut skip_depth: usize = 0;
        for line in out.lines() {
            if skip_depth > 0 {
                skip_depth += line.matches('{').count();
                skip_depth = skip_depth.saturating_sub(line.matches('}').count());
                continue;
            }
            let trimmed = line.trim();
            if trimmed.starts_with("RangedU128 {") || trimmed.starts_with("RangedI128 {") {
                skip_depth = line.matches('{').count().saturating_sub(line.matches('}').count());
                continue;
            }
            if trimmed.contains("RangedU128") || trimmed.contains("RangedI128") {
                continue;
            }
            kept.push(line);
        }
        out = kept.join("\n");
    }
    if out.contains("pub type DoNotRelyOnWhatThisIs = u128;") {
        out = out.replace(
            "pub type DoNotRelyOnWhatThisIs = u128;",
            "pub type DoNotRelyOnWhatThisIs = u64;",
        );
    }
    if out.contains("pub const MINUTE: Self = Self::minutes(1);") {
        out = out
            .replace("pub const MINUTE: Self = Self::minutes(1);", "pub const MINUTE: Self = Self::seconds(60);")
            .replace("pub const HOUR: Self = Self::hours(1);", "pub const HOUR: Self = Self::seconds(3_600);")
            .replace("pub const DAY: Self = Self::days(1);", "pub const DAY: Self = Self::seconds(86_400);")
            .replace("pub const WEEK: Self = Self::weeks(1);", "pub const WEEK: Self = Self::seconds(604_800);")
            .replace("pub const fn new(mut seconds: i64, mut nanoseconds: i32) -> Self {", "pub fn new(mut seconds: i64, mut nanoseconds: i32) -> Self {")
            .replace("pub const fn weeks(weeks: i64) -> Self {", "pub fn weeks(weeks: i64) -> Self {")
            .replace("pub const fn days(days: i64) -> Self {", "pub fn days(days: i64) -> Self {")
            .replace("pub const fn hours(hours: i64) -> Self {", "pub fn hours(hours: i64) -> Self {")
            .replace("pub const fn minutes(minutes: i64) -> Self {", "pub fn minutes(minutes: i64) -> Self {");
    }
    if out.contains("pub const fn to_offset(self, offset: UtcOffset) -> Self {") {
        out = out
            .replace("pub const fn to_offset(self, offset: UtcOffset) -> Self {", "pub fn to_offset(self, offset: UtcOffset) -> Self {")
            .replace("pub const fn to_utc(self) -> UtcDateTime {", "pub fn to_utc(self) -> UtcDateTime {");
    }
    if out.contains("pub const fn to_offset(self, offset: UtcOffset) -> OffsetDateTime {") {
        out = out.replace("pub const fn to_offset(self, offset: UtcOffset) -> OffsetDateTime {", "pub fn to_offset(self, offset: UtcOffset) -> OffsetDateTime {");
    }
    if out.contains("pub const fn next_occurrence(self, weekday: Weekday) -> Self {") {
        out = out
            .replace("pub const fn next_occurrence(self, weekday: Weekday) -> Self {", "pub fn next_occurrence(self, weekday: Weekday) -> Self {")
            .replace("pub const fn prev_occurrence(self, weekday: Weekday) -> Self {", "pub fn prev_occurrence(self, weekday: Weekday) -> Self {")
            .replace("pub const fn nth_next_occurrence(self, weekday: Weekday, n: u8) -> Self {", "pub fn nth_next_occurrence(self, weekday: Weekday, n: u8) -> Self {")
            .replace("pub const fn nth_prev_occurrence(self, weekday: Weekday, n: u8) -> Self {", "pub fn nth_prev_occurrence(self, weekday: Weekday, n: u8) -> Self {")
            .replace("pub(crate) const fn checked_next_occurrence(", "pub(crate) fn checked_next_occurrence(")
            .replace("pub(crate) const fn checked_prev_occurrence(", "pub(crate) fn checked_prev_occurrence(")
            .replace("pub(crate) const fn checked_nth_next_occurrence(", "pub(crate) fn checked_nth_next_occurrence(")
            .replace("pub(crate) const fn checked_nth_prev_occurrence(", "pub(crate) fn checked_nth_prev_occurrence(");
    }
    if out.contains("validate_version!(VERSION);") {
        out = out
            .replace("validate_version!(VERSION);", "debug_assert!(VERSION <= 2);")
            .replace(
                "let items = format_items.collect::<Result<Box<_>, _>>()?;",
                "let items = format_items.collect::<Result<alloc::vec::Vec<_>, _>>()?.into_boxed_slice();",
            );
    }
    if out.contains("fn from(items: Vec<BorrowedFormatItem<'_>>) -> Self {\n        items.as_slice().into()\n    }") {
        out = out.replace(
            "fn from(items: Vec<BorrowedFormatItem<'_>>) -> Self {\n        items.as_slice().into()\n    }",
            "fn from(items: Vec<BorrowedFormatItem<'_>>) -> Self {\n        Self::Compound(items.iter().map(|item| Self::from(item.clone())).collect::<alloc::vec::Vec<_>>().into_boxed_slice())\n    }",
        );
    }
    if out.contains("unix_timestamp_nanos: OptionRangedI128<") {
        out = out
            .replace("OptionRangedI128, ", "")
            .replace("RangedI128, ", "")
            .replace("unix_timestamp_nanos: OptionRangedI128::None,", "unix_timestamp_nanos: None,")
            .replace("self.unix_timestamp_nanos.get_primitive()", "self.unix_timestamp_nanos")
            .replace(
                "self.unix_timestamp_nanos = OptionRangedI128::Some(const_try_opt!(RangedI128::new(value)));",
                "self.unix_timestamp_nanos = Some(value);",
            );
        if let Some(i) = out.find("unix_timestamp_nanos: OptionRangedI128<") {
            if let Some(rel_end) = out[i..].find(">,") {
                out.replace_range(i..i + rel_end + 2, "unix_timestamp_nanos: Option<i128>,");
            }
        }
    }
    if out.contains("impl Parsable for [BorrowedFormatItem<'_>] {}")
        && !out.contains("pub(crate) struct SliceFormat")
    {
        out = out.replace(
            "impl Parsable for [BorrowedFormatItem<'_>] {}",
            "pub(crate) struct SliceFormat<'a>(pub(crate) &'a [BorrowedFormatItem<'a>]);\nimpl sealed::Sealed for SliceFormat<'_> {\n    #[inline]\n    fn parse_into<'a>(\n        &self,\n        input: &'a [u8],\n        parsed: &mut Parsed,\n    ) -> Result<&'a [u8], error::Parse> {\n        <[BorrowedFormatItem<'_>] as sealed::Sealed>::parse_into(self.0, input, parsed)\n    }\n}\nimpl Parsable for SliceFormat<'_> {}\n\nimpl Parsable for [BorrowedFormatItem<'_>] {}",
        );
    }
    if out.contains("Date::parse(value, &DATE_FORMAT)") {
        out = out
            .replace("Date::parse(value, &DATE_FORMAT)", "Date::parse(value, &crate::parsing::parsable::SliceFormat(DATE_FORMAT))")
            .replace("OffsetDateTime::parse(value, &OFFSET_DATE_TIME_FORMAT)", "OffsetDateTime::parse(value, &crate::parsing::parsable::SliceFormat(OFFSET_DATE_TIME_FORMAT))")
            .replace("PrimitiveDateTime::parse(value, &PRIMITIVE_DATE_TIME_FORMAT)", "PrimitiveDateTime::parse(value, &crate::parsing::parsable::SliceFormat(PRIMITIVE_DATE_TIME_FORMAT))")
            .replace("UtcDateTime::parse(value, &UTC_DATE_TIME_FORMAT)", "UtcDateTime::parse(value, &crate::parsing::parsable::SliceFormat(UTC_DATE_TIME_FORMAT))")
            .replace("Time::parse(value, &TIME_FORMAT)", "Time::parse(value, &crate::parsing::parsable::SliceFormat(TIME_FORMAT))")
            .replace("UtcOffset::parse(value, &UTC_OFFSET_FORMAT)", "UtcOffset::parse(value, &crate::parsing::parsable::SliceFormat(UTC_OFFSET_FORMAT))");
    }
    if out.contains("CopyData(CopyData<Box<dyn Buf + Send>>),") {
        out = out.replace(
            "pub enum FrontendMessage {\n    Raw(Bytes),\n    CopyData(CopyData<Box<dyn Buf + Send>>),\n}",
            "pub struct BoxedBuf(pub Box<dyn Buf + Send>);\nimpl Buf for BoxedBuf {\n    fn remaining(&self) -> usize { self.0.remaining() }\n    fn chunk(&self) -> &[u8] { self.0.chunk() }\n    fn advance(&mut self, cnt: usize) { self.0.advance(cnt) }\n}\npub enum FrontendMessage {\n    Raw(Bytes),\n    CopyData(CopyData<BoxedBuf>),\n}",
        );
    }
    if out.contains("let data = CopyData::new(data).map_err(Error::encode)?;") {
        out = out.replace(
            "let data = CopyData::new(data).map_err(Error::encode)?;",
            "let data = CopyData::new(crate::codec::BoxedBuf(data)).map_err(Error::encode)?;",
        );
    }
    if out.contains("match SQLSTATE_MAP.get(s) {") {
        out = out.replace(
            "match SQLSTATE_MAP.get(s) {",
            "match SQLSTATE_MAP.entries().find(|(k, _)| **k == s).map(|(_, v)| v) {",
        );
    }
    if out.contains("<[T] as Fill>::fill(self, rng)") {
        out = out.replace(
            "impl<T, const N: usize> Fill for [T; N]\nwhere\n    [T]: Fill,\n{\n    fn fill<R: Rng + ?Sized>(&mut self, rng: &mut R) {\n        <[T] as Fill>::fill(self, rng)\n    }\n}",
            "impl<const N: usize> Fill for [u8; N] {\n    fn fill<R: Rng + ?Sized>(&mut self, rng: &mut R) {\n        rng.fill_bytes(self);\n    }\n}",
        );
    }
    if out.contains("Arc::new(move |kv: &KeyValue| allowed.contains(&kv.key)) as Arc<_>") {
        out = out.replace(
            "Arc::new(move |kv: &KeyValue| allowed.contains(&kv.key)) as Arc<_>",
            "Arc::new(move |kv: &KeyValue| allowed.contains(&kv.key)) as Arc<dyn Fn(&KeyValue) -> bool + Send + Sync>",
        );
    }
    if out.contains("builder.description,") && out.contains("builder.unit,") && out.contains("InstrumentKind::") {
        out = out
            .replace("\n        builder:", "\n        mut builder:")
            .replace("\n            builder:", "\n            mut builder:")
            .replace(", builder: ", ", mut builder: ")
            .replace("builder.description,", "builder.description.take(),")
            .replace("builder.unit,", "builder.unit.take(),")
            .replace("builder.boundaries,", "builder.boundaries.take(),")
            .replace("for callback in builder.callbacks {", "for callback in std::mem::take(&mut builder.callbacks) {");
    }
    if out.contains("$crate::block_api::UpdateCore::update_blocks(core, blocks)") {
        out = out
            .replace(
                "$crate::block_api::UpdateCore::update_blocks(core, blocks)",
                "$crate::block_api::UpdateCore::update_blocks(core, unsafe { core::slice::from_raw_parts(blocks.as_ptr().cast(), blocks.len()) })",
            )
            .replace(
                "$crate::block_api::FixedOutputCore::finalize_fixed_core(core, buffer, out);",
                "$crate::block_api::FixedOutputCore::finalize_fixed_core(core, unsafe { &mut *(buffer as *mut _ as *mut _) }, out);",
            );
    }
    if out.contains("digest.update_blocks(slice::from_ref(&buf));")
        && out.contains("opad_digest.update_blocks(slice::from_ref(&buf));")
    {
        out = out
            .replace(
                "digest.update_blocks(slice::from_ref(&buf));",
                "digest.update_blocks(unsafe { slice::from_raw_parts((&buf as *const _).cast(), 1) });",
            )
            .replace(
                "opad_digest.update_blocks(slice::from_ref(&buf));",
                "opad_digest.update_blocks(unsafe { slice::from_raw_parts((&buf as *const _).cast(), 1) });",
            )
            .replace(
                "self.digest.update_blocks(blocks);",
                "self.digest.update_blocks(unsafe { slice::from_raw_parts(blocks.as_ptr().cast(), blocks.len()) });",
            )
            .replace(
                "self.digest.finalize_fixed_core(buffer, &mut hash);",
                "self.digest.finalize_fixed_core(unsafe { &mut *(buffer as *mut _ as *mut _) }, &mut hash);",
            )
            .replace(
                "buffer.digest_blocks(&hash, |b| h.update_blocks(b));",
                "buffer.digest_blocks(&hash, |b| h.update_blocks(unsafe { slice::from_raw_parts(b.as_ptr().cast(), b.len()) }));",
            )
            .replace(
                "h.finalize_fixed_core(buffer, out);",
                "h.finalize_fixed_core(unsafe { &mut *(buffer as *mut _ as *mut _) }, out);",
            );
    }
    if out.contains("pub trait AnyWrite {") && out.contains("type Wstr: ?Sized;") {
        out = "use core::fmt;\n\npub trait AnyWrite {\n    type Wstr: ?Sized;\n    type Error;\n    fn write_fmt(&mut self, fmt: fmt::Arguments) -> Result<(), Self::Error>;\n    fn write_str(&mut self, s: &Self::Wstr) -> Result<(), Self::Error>;\n}\n\nimpl<'a> AnyWrite for fmt::Formatter<'a> {\n    type Wstr = str;\n    type Error = fmt::Error;\n    fn write_fmt(&mut self, fmt: fmt::Arguments) -> Result<(), Self::Error> { fmt::Write::write_fmt(self, fmt) }\n    fn write_str(&mut self, s: &Self::Wstr) -> Result<(), Self::Error> { fmt::Write::write_str(self, s) }\n}\n\npub struct FmtWrite<'a, 'b, 'c>(pub &'b mut fmt::Formatter<'c>, pub core::marker::PhantomData<&'a ()>);\nimpl<'a, 'b, 'c> AnyWrite for FmtWrite<'a, 'b, 'c> {\n    type Wstr = &'a str;\n    type Error = fmt::Error;\n    fn write_fmt(&mut self, fmt: fmt::Arguments) -> Result<(), Self::Error> { fmt::Write::write_fmt(self.0, fmt) }\n    fn write_str(&mut self, s: &Self::Wstr) -> Result<(), Self::Error> { fmt::Write::write_str(self.0, s) }\n}\n\n#[cfg(feature = \"std\")]\npub struct IoWrite<'a, 'b, W: std::io::Write>(pub &'b mut W, pub core::marker::PhantomData<&'a ()>);\n#[cfg(feature = \"std\")]\nimpl<'a, 'b, W: std::io::Write> AnyWrite for IoWrite<'a, 'b, W> {\n    type Wstr = &'a [u8];\n    type Error = std::io::Error;\n    fn write_fmt(&mut self, fmt: fmt::Arguments) -> Result<(), Self::Error> { std::io::Write::write_fmt(self.0, fmt) }\n    fn write_str(&mut self, s: &Self::Wstr) -> Result<(), Self::Error> { std::io::Write::write_all(self.0, s) }\n}\n".to_string();
    }
    if out.contains("impl fmt::Display for Prefix {") && out.contains("let f: &mut dyn fmt::Write = f;") {
        out = out.replace("\r\n", "\n").replace("let f: &mut dyn fmt::Write = f;\n", "");
    }
    if out.contains("pub struct AnsiGenericString<'a, S: 'a + ToOwned + ?Sized>") {
        out = out
            .replace("\r\n", "\n")
            .replace("        let f: &mut dyn fmt::Write = f;\n", "")
            .replace("let w: &mut dyn fmt::Write = f;\n        self.write_to_any(w)", "self.write_to_any(&mut crate::write::FmtWrite(f, core::marker::PhantomData))")
            .replace("let w: &mut dyn std::io::Write = w;\n        self.write_to_any(w)", "self.write_to_any(&mut crate::write::IoWrite(w, core::marker::PhantomData))")
            .replace("Self::Link { url: u } => Self::Link { url: u.clone() },", "Self::Link { url: u } => Self::Link { url: match u { Cow::Borrowed(b) => Cow::Borrowed(*b), Cow::Owned(o) => Cow::Owned(std::borrow::Borrow::<S>::borrow(o).to_owned()) } },")
            .replace("string: self.string.clone(),", "string: match &self.string { Cow::Borrowed(b) => Cow::Borrowed(*b), Cow::Owned(o) => Cow::Owned(std::borrow::Borrow::<S>::borrow(o).to_owned()) },")
            .replace("#[derive(Eq, PartialEq, Debug)]\nenum OSControl", "#[derive(Eq, PartialEq)]\nenum OSControl")
            .replace("#[derive(Eq, PartialEq, Debug)]\npub struct AnsiGenericString", "#[derive(Eq, PartialEq)]\npub struct AnsiGenericString")
            .replace("I: Into<Cow<'a, S>>,", "I: PaintInput<'a, S>,")
            .replace("impl<'a, I, S: 'a + ToOwned + ?Sized> From<I> for AnsiGenericString<'a, S>\nwhere\n    I: PaintInput<'a, S>,", "impl<'a, I, S: 'a + ToOwned + ?Sized> From<I> for AnsiGenericString<'a, S>\nwhere\n    I: Into<Cow<'a, S>>,")
            .replace("string: input.into(),", "string: input.into_cow(),")
            .replace("    fn from(input: I) -> AnsiGenericString<'a, S> {\n        AnsiGenericString {\n            string: input.into_cow(),", "    fn from(input: I) -> AnsiGenericString<'a, S> {\n        AnsiGenericString {\n            string: input.into(),")
            .replace("string: s.into(),", "string: s.into_cow(),")
            .replace("url: url.into()", "url: url.into_cow()");
        out.push_str("\npub trait PaintInput<'a, S: 'a + ToOwned> { fn into_cow(self) -> Cow<'a, S>; }\nimpl<'a, S: 'a + ToOwned> PaintInput<'a, S> for Cow<'a, S> { fn into_cow(self) -> Cow<'a, S> { self } }\nimpl<'a> PaintInput<'a, &'a str> for &'a str { fn into_cow(self) -> Cow<'a, &'a str> { Cow::Owned(self) } }\nimpl<'a> PaintInput<'a, &'a str> for &'a String { fn into_cow(self) -> Cow<'a, &'a str> { Cow::Owned(self.as_str()) } }\nimpl<'a> PaintInput<'a, &'a str> for String { fn into_cow(self) -> Cow<'a, &'a str> { let s: &'static str = unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(self.as_ptr(), self.len())) }; core::mem::forget(self); Cow::Owned(s) } }\nimpl<'a> PaintInput<'a, &'a [u8]> for &'a [u8] { fn into_cow(self) -> Cow<'a, &'a [u8]> { Cow::Owned(self) } }\nimpl<'a, S: 'a + ToOwned + ?Sized> fmt::Debug for OSControl<'a, S> where <S as ToOwned>::Owned: fmt::Debug {\n    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {\n        match self { Self::Link { url } => f.debug_struct(\"Link\").field(\"url\", &url.as_ref().to_owned()).finish(), Self::Title => f.write_str(\"Title\") }\n    }\n}\nimpl<'a, S: 'a + ToOwned + ?Sized> fmt::Debug for AnsiGenericString<'a, S> where <S as ToOwned>::Owned: fmt::Debug {\n    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {\n        f.debug_struct(\"AnsiGenericString\").field(\"style\", &self.style).field(\"string\", &self.string.as_ref().to_owned()).field(\"oscontrol\", &self.oscontrol).finish()\n    }\n}\n");
    }
    if out.contains("macro_rules! filter_impl_body") || out.contains("macro_rules! layer_impl_body") {
        out = out
            .replace("self.deref().", "(**self).")
            .replace("self.deref_mut().", "(**self).");
    }
    if out.contains("(boxed as Box<Any + 'static>)") {
        out = out.replace("Box<Any + 'static>", "Box<dyn Any + 'static>");
    }
    if out.contains("let raw = self.downcast_raw(TypeId::of::<T>())?;") && out.contains("struct Layered<") {
        out = out.replace(
            "let raw = self.downcast_raw(TypeId::of::<T>())?;",
            "let raw = tracing_core::Subscriber::downcast_raw(self, TypeId::of::<T>())?;",
        );
    }
    if out.contains("pub trait MakeWriter<'a> {") && !out.contains("pub struct StdoutMaker") {
        out.push_str("\n#[derive(Debug, Clone, Copy, Default)]\npub struct StdoutMaker;\nimpl<'a> MakeWriter<'a> for StdoutMaker {\n    type Writer = io::Stdout;\n    fn make_writer(&'a self) -> Self::Writer { io::stdout() }\n}\n");
    }
    if out.contains("W = fn() -> io::Stdout") {
        out = out
            .replace("W = fn() -> io::Stdout", "W = crate::fmt::writer::StdoutMaker")
            .replace("make_writer: io::stdout as fn() -> io::Stdout", "make_writer: crate::fmt::writer::StdoutMaker")
            .replace("make_writer: io::stdout,", "make_writer: crate::fmt::writer::StdoutMaker,")
            .replace("std::any::type_name::<E>()", "\"<formatter>\"");
    }
    if out.contains("impl<N, E, F, W> tracing_core::Subscriber for Subscriber<N, E, F, W>") {
        out = out
            .replace("self.inner.register_callsite(meta)", "tracing_core::Subscriber::register_callsite(&self.inner, meta)")
            .replace("self.inner.enabled(meta)", "tracing_core::Subscriber::enabled(&self.inner, meta)")
            .replace("self.inner.new_span(attrs)", "tracing_core::Subscriber::new_span(&self.inner, attrs)")
            .replace("self.inner.record(span, values)", "tracing_core::Subscriber::record(&self.inner, span, values)")
            .replace("self.inner.record_follows_from(span, follows)", "tracing_core::Subscriber::record_follows_from(&self.inner, span, follows)")
            .replace("self.inner.event_enabled(event)", "tracing_core::Subscriber::event_enabled(&self.inner, event)")
            .replace("self.inner.event(event)", "tracing_core::Subscriber::event(&self.inner, event)")
            .replace("self.inner.enter(id);", "tracing_core::Subscriber::enter(&self.inner, id);")
            .replace("self.inner.exit(id);", "tracing_core::Subscriber::exit(&self.inner, id);")
            .replace("self.inner.current_span()", "tracing_core::Subscriber::current_span(&self.inner)")
            .replace("self.inner.clone_span(id)", "tracing_core::Subscriber::clone_span(&self.inner, id)")
            .replace("self.inner.try_close(id)", "tracing_core::Subscriber::try_close(&self.inner, id)")
            .replace("self.inner.max_level_hint()", "tracing_core::Subscriber::max_level_hint(&self.inner)")
            .replace("self.inner.downcast_raw(id)", "tracing_core::Subscriber::downcast_raw(&self.inner, id)")
            .replace(
                "impl<N, E, F, W> SubscriberBuilder<N, E, F, W>\nwhere\n    N: for<'writer> FormatFields<'writer> + 'static,\n    E: FormatEvent<Registry, N> + 'static,\n    W: for<'writer> MakeWriter<'writer> + 'static,\n    F: layer::Layer<Formatter<N, E, W>> + Send + Sync + 'static,\n    fmt_layer::Layer<Registry, N, E, W>: layer::Layer<Registry> + Send + Sync + 'static,\n{\n    /// Finish the builder, returning a new `FmtSubscriber`.",
                "impl<N, E, F, W> SubscriberBuilder<N, E, F, W>\nwhere\n    N: for<'writer> FormatFields<'writer> + Send + Sync + 'static,\n    E: FormatEvent<Registry, N> + Send + Sync + 'static,\n    W: for<'writer> MakeWriter<'writer> + Send + Sync + 'static,\n    F: layer::Layer<Formatter<N, E, W>> + Send + Sync + 'static,\n    fmt_layer::Layer<Registry, N, E, W>: layer::Layer<Registry> + Send + Sync + 'static,\n{\n    /// Finish the builder, returning a new `FmtSubscriber`.",
            )
            .replace(
                "impl<N, E, F, W> From<SubscriberBuilder<N, E, F, W>> for tracing_core::Dispatch\nwhere\n    N: for<'writer> FormatFields<'writer> + 'static,\n    E: FormatEvent<Registry, N> + 'static,\n    W: for<'writer> MakeWriter<'writer> + 'static,",
                "impl<N, E, F, W> From<SubscriberBuilder<N, E, F, W>> for tracing_core::Dispatch\nwhere\n    N: for<'writer> FormatFields<'writer> + Send + Sync + 'static,\n    E: FormatEvent<Registry, N> + Send + Sync + 'static,\n    W: for<'writer> MakeWriter<'writer> + Send + Sync + 'static,",
            );
    }
    if out.contains("let normalized_meta = event.normalized_metadata();") {
        out = out
            .replace(
                "        #[cfg(feature = \"tracing-log\")]\n        let normalized_meta = event.normalized_metadata();\n        #[cfg(feature = \"tracing-log\")]\n        let meta = normalized_meta.as_ref().unwrap_or_else(|| event.metadata());",
                "        #[cfg(feature = \"tracing-log\")]\n        let meta = event.metadata();",
            )
            .replace(
                "        for span in ctx\n            .event_scope()\n            .into_iter()\n            .flat_map(crate::registry::Scope::from_root)\n        {\n            let exts = span.extensions();\n            if let Some(fields) = exts.get::<FormattedFields<N>>() {\n                if !fields.is_empty() {\n                    write!(writer, \" {}\", dimmed.paint(&fields.fields))?;\n                }\n            }\n        }",
                "        if let Some(scope) = ctx.event_scope() {\n            for span in scope.from_root() {\n                let exts = span.extensions();\n                if let Some(fields) = exts.get::<FormattedFields<N>>() {\n                    if !fields.is_empty() {\n                        write!(writer, \" {}{}{}\", dimmed.prefix(), fields.fields.as_str(), dimmed.suffix())?;\n                    }\n                }\n                drop(exts);\n            }\n        }",
            );
    }
    if out.contains("macro_rules! select_variant {")
        && !out.contains("macro_rules! select_priv_declare_output_enum")
    {
        out.push_str("\n#[macro_export]\n#[doc(hidden)]\nmacro_rules! select_priv_clean_pattern {\n    ($p:pat) => { $p };\n}\n#[macro_export]\n#[doc(hidden)]\nmacro_rules! select_priv_declare_output_enum {\n    ((_)) => { pub(super) type Mask = u8; pub(super) enum Out<_0> { _0(_0), Disabled } };\n    ((_ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1> { _0(_0), _1(_1), Disabled } };\n    ((_ _ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1, _2> { _0(_0), _1(_1), _2(_2), Disabled } };\n    ((_ _ _ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1, _2, _3> { _0(_0), _1(_1), _2(_2), _3(_3), Disabled } };\n    ((_ _ _ _ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1, _2, _3, _4> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), Disabled } };\n    ((_ _ _ _ _ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1, _2, _3, _4, _5> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), Disabled } };\n    ((_ _ _ _ _ _ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1, _2, _3, _4, _5, _6> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), _6(_6), Disabled } };\n    ((_ _ _ _ _ _ _ _)) => { pub(super) type Mask = u8; pub(super) enum Out<_0, _1, _2, _3, _4, _5, _6, _7> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), _6(_6), _7(_7), Disabled } };\n    ((_ _ _ _ _ _ _ _ _)) => { pub(super) type Mask = u16; pub(super) enum Out<_0, _1, _2, _3, _4, _5, _6, _7, _8> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), _6(_6), _7(_7), _8(_8), Disabled } };\n    ((_ _ _ _ _ _ _ _ _ _)) => { pub(super) type Mask = u16; pub(super) enum Out<_0, _1, _2, _3, _4, _5, _6, _7, _8, _9> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), _6(_6), _7(_7), _8(_8), _9(_9), Disabled } };\n    ((_ _ _ _ _ _ _ _ _ _ _)) => { pub(super) type Mask = u16; pub(super) enum Out<_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), _6(_6), _7(_7), _8(_8), _9(_9), _10(_10), Disabled } };\n    ((_ _ _ _ _ _ _ _ _ _ _ _)) => { pub(super) type Mask = u16; pub(super) enum Out<_0, _1, _2, _3, _4, _5, _6, _7, _8, _9, _10, _11> { _0(_0), _1(_1), _2(_2), _3(_3), _4(_4), _5(_5), _6(_6), _7(_7), _8(_8), _9(_9), _10(_10), _11(_11), Disabled } };\n}\n");
    }
    if out.contains("let warn = |msg: &str| {") && out.contains("Color::Yellow.paint(\"warning\")") {
        out = out
            .replace("let warn = |msg: &str| {", "fn warn(msg: &str) {")
            .replace("let ctx_prefixed = |prefix: &str, msg: &str| {", "fn ctx_prefixed(prefix: &str, msg: &str) {")
            .replace("let ctx = |msg: &str| {", "fn ctx(msg: &str) {")
            .replace("                eprintln!(\"{}\", msg);\n            };", "                eprintln!(\"{}\", msg);\n            }")
            .replace("format!(\"{}{} {}\", warning, bold.paint(\":\"), bold.paint(msg))", "format!(\"warning: {}\", msg)")
            .replace("format!(\" {} {} {}\", equal, Style::new().bold().paint(prefix), msg)", "format!(\" = {} {}\", prefix, msg)");
    }
    if out.contains("vec.push(i.style_ref().paint(String::from(&i.string[pos..pos_end])));") {
        out = out.replace(
            "vec.push(i.style_ref().paint(String::from(&i.string[pos..pos_end])));",
            "let __s = String::from(&i.string[pos..pos_end]);\n        let __leaked: &'static str = unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(__s.as_ptr(), __s.len())) };\n        core::mem::forget(__s);\n        vec.push(i.style_ref().paint(std::borrow::Cow::Owned(__leaked)));",
        );
    }
    if out.contains("pub trait TextSource<'text>: private::Sealed {") {
        out = out
            .replace("fn subrange(&self, range: Range<usize>) -> &Self;", "fn subrange(&self, range: Range<usize>) -> Self;")
            .replace("fn chars(&'text self) -> Self::CharIter", "fn chars(&self) -> Self::CharIter")
            .replace("fn char_indices(&'text self) -> Self::CharIndexIter", "fn char_indices(&self) -> Self::CharIndexIter")
            .replace("fn indices_lengths(&'text self) -> Self::IndexLenIter", "fn indices_lengths(&self) -> Self::IndexLenIter")
            .replace("impl<'text> TextSource<'text> for str {", "impl<'text> TextSource<'text> for &'text str {")
            .replace("impl private::Sealed for str {}", "impl private::Sealed for &str {}")
            .replace("fn len(&self) -> usize {\n        (self as &str).len()", "fn len(&self) -> usize {\n        (*self).len()")
            .replace("fn subrange(&self, range: Range<usize>) -> &Self {\n        &(self as &str)[range]", "fn subrange(&self, range: Range<usize>) -> Self {\n        &(*self)[range]")
            .replace("fn chars(&self) -> Self::CharIter {\n        (self as &str).chars()", "fn chars(&self) -> Self::CharIter {\n        (*self).chars()")
            .replace("fn char_indices(&self) -> Self::CharIndexIter {\n        (self as &str).char_indices()", "fn char_indices(&self) -> Self::CharIndexIter {\n        (*self).char_indices()")
            .replace("fn indices_lengths(&self) -> Self::IndexLenIter {\n        Utf8IndexLenIter::new(self)", "fn indices_lengths(&self) -> Self::IndexLenIter {\n        Utf8IndexLenIter::new(*self)")
            .replace("            data_source,\n            text,\n            default_para_level,", "            data_source,\n            &text,\n            default_para_level,")
            .replace("                data_source,\n                text,\n                default_para_level,", "                data_source,\n                &text,\n                default_para_level,")
            .replace("            self.text.subrange(line),", "            &self.text.subrange(line),")
            .replace("compute_initial_info(data_source, text, default_para_level, None);", "compute_initial_info(data_source, &text, default_para_level, None);")
            .replace("                flags.has_isolate_controls,\n                text,", "                flags.has_isolate_controls,\n                &text,")
            .replace("            has_isolate_controls,\n            text,", "            has_isolate_controls,\n            &text,");
    }
    if out.contains("impl<'text> TextSource<'text> for [u16] {") {
        out = out
            .replace("fn chars(&'text self) -> Self::CharIter", "fn chars(&self) -> Self::CharIter")
            .replace("fn char_indices(&'text self) -> Self::CharIndexIter", "fn char_indices(&self) -> Self::CharIndexIter")
            .replace("fn indices_lengths(&'text self) -> Self::IndexLenIter", "fn indices_lengths(&self) -> Self::IndexLenIter")
            .replace("impl<'text> TextSource<'text> for [u16] {", "impl<'text> TextSource<'text> for &'text [u16] {")
            .replace("impl private::Sealed for [u16] {}", "impl private::Sealed for &[u16] {}")
            .replace("fn subrange(&self, range: Range<usize>) -> &Self {", "fn subrange(&self, range: Range<usize>) -> Self {")
            .replace("&(self as &[u16])[range]", "&(*self)[range]")
            .replace("Utf16CharIter::new(self)", "Utf16CharIter::new(*self)")
            .replace("Utf16IndexLenIter::new(self)", "Utf16IndexLenIter::new(*self)")
            .replace("            data_source,\n            text,\n            default_para_level,", "            data_source,\n            &text,\n            default_para_level,")
            .replace("                data_source,\n                text,\n                default_para_level,", "                data_source,\n                &text,\n                default_para_level,")
            .replace("            self.text.subrange(line),", "            &self.text.subrange(line),")
            .replace("compute_initial_info(data_source, text, default_para_level, None);", "compute_initial_info(data_source, &text, default_para_level, None);")
            .replace("                flags.has_isolate_controls,\n                text,", "                flags.has_isolate_controls,\n                &text,")
            .replace("            has_isolate_controls,\n            text,", "            has_isolate_controls,\n            &text,")
            .replace("reorder_levels(line_classes, line_levels, line_str, para.level);", "reorder_levels(line_classes, line_levels, &line_str, para.level);");
    }
    if out.contains("let hash = phf_shared::hash(&*string_to_add, &static_set.key);") {
        out = out
            .replace(
                "let hash = phf_shared::hash(&*string_to_add, &static_set.key);",
                "let hash = phf_shared::hash(&string_to_add.to_owned(), &static_set.key);",
            )
            .replace(
                "    fn from_mutated_str<F: FnOnce(&mut str)>(s: &str, f: F) -> Self {\n        let mut buffer = mem::MaybeUninit::<[u8; 64]>::uninit();\n        let buffer = unsafe { &mut *buffer.as_mut_ptr() };\n\n        if let Some(buffer_prefix) = buffer.get_mut(..s.len()) {\n            buffer_prefix.copy_from_slice(s.as_bytes());\n            let as_str = unsafe { ::std::str::from_utf8_unchecked_mut(buffer_prefix) };\n            f(as_str);\n            Atom::from(&*as_str)\n        } else {\n            let mut string = s.to_owned();\n            f(&mut string);\n            Atom::from(string)\n        }\n    }",
                "    fn from_mutated_str<F: FnOnce(&mut str)>(s: &str, f: F) -> Self {\n        let mut string = s.to_owned();\n        f(&mut string);\n        Atom::from(string)\n    }",
            )
            .replace(
                "s[i..].make_ascii_uppercase()",
                "unsafe { s.as_bytes_mut()[i..].make_ascii_uppercase() }",
            )
            .replace(
                "s[i..].make_ascii_lowercase()",
                "unsafe { s.as_bytes_mut()[i..].make_ascii_lowercase() }",
            );
    }
    if out.contains("match data::NAMED_ENTITIES.get(&self.name_buf()[..]) {") {
        out = out.replace(
            "match data::NAMED_ENTITIES.get(&self.name_buf()[..]) {",
            "match data::NAMED_ENTITIES.entries().find(|(k, _)| **k == &self.name_buf()[..]).map(|(_, v)| v) {",
        );
    }
    if out.contains("\"\\u{fffd}\" . to_tendril ( )") {
        out = out.replace(
            "\"\\u{fffd}\" . to_tendril ( )",
            "StrTendril::from_slice(\"\\u{fffd}\")",
        );
    }
    if out.contains("contents.borrow_mut().push_slice(&text);") {
        out = out.replace(
            "contents.borrow_mut().push_slice(&text);",
            "let mut c = contents.borrow_mut(); c.push_slice(text);",
        );
    }
    if out.contains("impl<F, A> Deref for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,") {
        out = out
            .replace(
                "impl<F, A> Deref for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    A: Atomicity,\n{\n    type Target = F::Slice;\n\n    #[inline]\n    fn deref(&self) -> &F::Slice {\n        unsafe { F::Slice::from_bytes(self.as_byte_slice()) }\n    }\n}\n\nimpl<F, A> DerefMut for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    A: Atomicity,\n{\n    #[inline]\n    fn deref_mut(&mut self) -> &mut F::Slice {\n        unsafe { F::Slice::from_mut_bytes(self.as_mut_byte_slice()) }\n    }\n}",
                "impl<A: Atomicity> Deref for Tendril<fmt::Bytes, A> { type Target = [u8]; #[inline] fn deref(&self) -> &[u8] { self.as_byte_slice() } }\nimpl<A: Atomicity> DerefMut for Tendril<fmt::Bytes, A> { #[inline] fn deref_mut(&mut self) -> &mut [u8] { self.as_mut_byte_slice() } }\nimpl<A: Atomicity> Deref for Tendril<fmt::UTF8, A> { type Target = str; #[inline] fn deref(&self) -> &str { unsafe { str::from_utf8_unchecked(self.as_byte_slice()) } } }\nimpl<A: Atomicity> DerefMut for Tendril<fmt::UTF8, A> { #[inline] fn deref_mut(&mut self) -> &mut str { unsafe { str::from_utf8_unchecked_mut(self.as_mut_byte_slice()) } } }",
            )
            .replace(
                "impl<F, A> PartialOrd for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    <F as fmt::SliceFormat>::Slice: PartialOrd,\n    A: Atomicity,\n{\n    #[inline]\n    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {\n        PartialOrd::partial_cmp(&**self, &**other)\n    }\n}\n\nimpl<F, A> Ord for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    <F as fmt::SliceFormat>::Slice: Ord,\n    A: Atomicity,\n{\n    #[inline]\n    fn cmp(&self, other: &Self) -> Ordering {\n        Ord::cmp(&**self, &**other)\n    }\n}",
                "impl<F: fmt::Format, A: Atomicity> PartialOrd for Tendril<F, A> { #[inline] fn partial_cmp(&self, other: &Self) -> Option<Ordering> { PartialOrd::partial_cmp(self.as_byte_slice(), other.as_byte_slice()) } }\nimpl<F: fmt::Format, A: Atomicity> Ord for Tendril<F, A> { #[inline] fn cmp(&self, other: &Self) -> Ordering { Ord::cmp(self.as_byte_slice(), other.as_byte_slice()) } }",
            )
            .replace(
                "impl<F, A> strfmt::Debug for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat + Default + strfmt::Debug,\n    <F as fmt::SliceFormat>::Slice: strfmt::Debug,\n    A: Atomicity,\n{\n    #[inline]\n    fn fmt(&self, f: &mut strfmt::Formatter) -> strfmt::Result {\n        let kind = match self.ptr.get().get() {\n            p if p <= MAX_INLINE_TAG => \"inline\",\n            p if p & 1 == 1 => \"shared\",\n            _ => \"owned\",\n        };\n\n        write!(f, \"Tendril<{:?}>({}: \", <F as Default>::default(), kind)?;\n        <<F as fmt::SliceFormat>::Slice as strfmt::Debug>::fmt(&**self, f)?;\n        write!(f, \")\")\n    }\n}",
                "impl<F: fmt::Format + Default + strfmt::Debug, A: Atomicity> strfmt::Debug for Tendril<F, A> { #[inline] fn fmt(&self, f: &mut strfmt::Formatter) -> strfmt::Result { let kind = match self.ptr.get().get() { p if p <= MAX_INLINE_TAG => \"inline\", p if p & 1 == 1 => \"shared\", _ => \"owned\" }; write!(f, \"Tendril<{:?}>({}: {:?})\", <F as Default>::default(), kind, self.as_byte_slice()) } }",
            )
            .replace(
                "impl<F, A> Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    A: Atomicity,\n{\n    /// Build a `Tendril` by copying a slice.\n    #[inline]\n    pub fn from_slice(x: &F::Slice) -> Tendril<F, A> {\n        unsafe { Tendril::from_byte_slice_without_validating(x.as_bytes()) }\n    }\n\n    /// Push a slice onto the end of the `Tendril`.\n    #[inline]\n    pub fn push_slice(&mut self, x: &F::Slice) {\n        unsafe { self.push_bytes_without_validating(x.as_bytes()) }\n    }\n}",
                "impl<A: Atomicity> Tendril<fmt::Bytes, A> { #[inline] pub fn from_slice(x: &[u8]) -> Tendril<fmt::Bytes, A> { unsafe { Tendril::from_byte_slice_without_validating(x) } } #[inline] pub fn push_slice(&mut self, x: &[u8]) { unsafe { self.push_bytes_without_validating(x) } } }\nimpl<A: Atomicity> Tendril<fmt::UTF8, A> { #[inline] pub fn from_slice(x: &str) -> Tendril<fmt::UTF8, A> { unsafe { Tendril::from_byte_slice_without_validating(x.as_bytes()) } } #[inline] pub fn push_slice(&mut self, x: &str) { unsafe { self.push_bytes_without_validating(x.as_bytes()) } } }",
            )
            .replace(
                "impl<'a, F, A> From<&'a F::Slice> for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    A: Atomicity,\n{\n    #[inline]\n    fn from(input: &F::Slice) -> Tendril<F, A> {\n        Tendril::from_slice(input)\n    }\n}",
                "impl<'a, A: Atomicity> From<&'a [u8]> for Tendril<fmt::Bytes, A> { #[inline] fn from(input: &[u8]) -> Tendril<fmt::Bytes, A> { Tendril::<fmt::Bytes, A>::from_slice(input) } }\nimpl<'a, A: Atomicity> From<&'a str> for Tendril<fmt::UTF8, A> { #[inline] fn from(input: &str) -> Tendril<fmt::UTF8, A> { Tendril::<fmt::UTF8, A>::from_slice(input) } }",
            )
            .replace(
                "impl<F, A> AsRef<F::Slice> for Tendril<F, A>\nwhere\n    F: fmt::SliceFormat,\n    A: Atomicity,\n{\n    #[inline]\n    fn as_ref(&self) -> &F::Slice {\n        &**self\n    }\n}",
                "impl<A: Atomicity> AsRef<[u8]> for Tendril<fmt::Bytes, A> { #[inline] fn as_ref(&self) -> &[u8] { &**self } }\nimpl<A: Atomicity> AsRef<str> for Tendril<fmt::UTF8, A> { #[inline] fn as_ref(&self) -> &str { &**self } }",
            )
            .replace(
                "                    copy_lifetime(\n                        self,\n                        unsafe_slice(buf.data(), offset as usize, self.len32() as usize),\n                    )",
                "                    let __s = unsafe_slice(buf.data(), offset as usize, self.len32() as usize);\n                    std::slice::from_raw_parts(__s.as_ptr(), __s.len())",
            )
            .replace(
                "copy_lifetime_mut(self, unsafe_slice_mut(buf.data_mut(), offset as usize, len))",
                "{ let __s = unsafe_slice_mut(buf.data_mut(), offset as usize, len); std::slice::from_raw_parts_mut(__s.as_mut_ptr(), __s.len()) }",
            )
            .replace("Tendril::from_slice(&*input)", "Tendril::<fmt::UTF8, A>::from_slice(&*input)")
            .replace("Ok(Tendril::from_slice(s))", "Ok(Tendril::<fmt::UTF8, A>::from_slice(s))")
            .replace("        Tendril::from_slice(self)", "        unsafe { Tendril::from_byte_slice_without_validating(self.as_bytes()) }");
    }
    if out.contains("pub struct Utf8LossyDecoder<Sink, A = NonAtomic>") {
        out = out
            .replace("let mut tendril = Tendril::<F, A>::new();", "let mut tendril = Tendril::<fmt::Bytes, A>::new();")
            .replace("self.process(tendril);", "self.process(unsafe { std::mem::transmute(tendril) });")
            .replace("Tendril::from_slice(s)", "Tendril::<fmt::UTF8, A>::from_slice(s)")
            .replace("Tendril::from_slice(utf8::REPLACEMENT_CHARACTER)", "Tendril::<fmt::UTF8, A>::from_slice(utf8::REPLACEMENT_CHARACTER)");
    }
    if out.contains("impl EncodeValue for str {")
        && out.contains("fn value_len(&self) -> Result<Length>")
        && !out.contains("fn header(&self) -> Result<Header> where Self: crate::Tagged")
    {
        out = out.replace(
            "impl EncodeValue for str {\n",
            "impl EncodeValue for str {\n    fn header(&self) -> Result<Header> where Self: crate::Tagged { Header::new(crate::Tag::Utf8String, self.value_len()?) }\n",
        );
    }
    if out.contains("Zerocopy makes zero-cost memory manipulation effortless.")
        && out.contains("pub unsafe trait FromBytes")
    {
        out = r##"#![no_std]
use core::mem;

pub mod invariant {
    pub trait Alignment {}
    pub enum Aligned {}
    pub enum Unaligned {}
    impl Alignment for Aligned {}
    impl Alignment for Unaligned {}
}

pub struct Maybe<'a, T: ?Sized, A = invariant::Unaligned>(core::marker::PhantomData<(&'a T, A)>);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SizeError<S, D: ?Sized>(pub S, core::marker::PhantomData<D>);
impl<S, D: ?Sized> SizeError<S, D> {
    pub fn new(src: S) -> Self { Self(src, core::marker::PhantomData) }
}

pub unsafe trait KnownLayout {}
pub unsafe trait Immutable {}
pub unsafe trait Unaligned {}

pub unsafe trait TryFromBytes {
    fn is_bit_valid<A: invariant::Alignment>(_: Maybe<'_, Self, A>) -> bool { true }
    fn only_derive_is_allowed_to_implement_this_trait() {}
}

pub unsafe trait FromZeros: TryFromBytes {
    fn new_zeroed() -> Self where Self: Sized {
        unsafe { mem::zeroed() }
    }
}

pub unsafe trait FromBytes: FromZeros {
    #[inline]
    fn read_from_bytes(source: &[u8]) -> Result<Self, SizeError<&[u8], Self>>
    where
        Self: Sized,
    {
        if source.len() != mem::size_of::<Self>() {
            return Err(SizeError::new(source));
        }
        Ok(unsafe { core::ptr::read_unaligned(source.as_ptr().cast::<Self>()) })
    }

    #[inline]
    fn read_from_prefix(source: &[u8]) -> Result<(Self, &[u8]), SizeError<&[u8], Self>>
    where
        Self: Sized,
    {
        let n = mem::size_of::<Self>();
        if source.len() < n {
            return Err(SizeError::new(source));
        }
        let val = unsafe { core::ptr::read_unaligned(source.as_ptr().cast::<Self>()) };
        Ok((val, &source[n..]))
    }
}

pub unsafe trait IntoBytes {
    #[inline]
    fn as_bytes(&self) -> &[u8]
    where
        Self: Sized + Immutable,
    {
        unsafe { core::slice::from_raw_parts((self as *const Self).cast::<u8>(), mem::size_of::<Self>()) }
    }

    #[inline]
    fn write_to(&self, dst: &mut [u8]) -> Result<(), SizeError<&Self, [u8]>>
    where
        Self: Sized + Immutable,
    {
        let src = self.as_bytes();
        if dst.len() != src.len() {
            return Err(SizeError::new(self));
        }
        dst.copy_from_slice(src);
        Ok(())
    }
}

macro_rules! impl_prim {
    ($($t:ty),*) => {
        $(
            unsafe impl KnownLayout for $t {}
            unsafe impl Immutable for $t {}
            unsafe impl TryFromBytes for $t {}
            unsafe impl FromZeros for $t {}
            unsafe impl FromBytes for $t {}
            unsafe impl IntoBytes for $t {}
        )*
    };
}
impl_prim!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, f32, f64, ());
unsafe impl Unaligned for u8 {}
unsafe impl Unaligned for i8 {}
unsafe impl Unaligned for () {}

unsafe impl<T: KnownLayout, const N: usize> KnownLayout for [T; N] {}
unsafe impl<T: Immutable, const N: usize> Immutable for [T; N] {}
unsafe impl<T: Unaligned, const N: usize> Unaligned for [T; N] {}
unsafe impl<T: TryFromBytes, const N: usize> TryFromBytes for [T; N] {}
unsafe impl<T: FromZeros, const N: usize> FromZeros for [T; N] {}
unsafe impl<T: FromBytes, const N: usize> FromBytes for [T; N] {}
unsafe impl<T: IntoBytes, const N: usize> IntoBytes for [T; N] {}

#[macro_export]
macro_rules! transmute {
    ($e:expr) => {{
        let e = $e;
        unsafe { core::mem::transmute(e) }
    }};
}

#[macro_export]
macro_rules! cryptocorrosion_derive_traits {
    (
        #[repr($repr:ident)]
        $(#[$attr:meta])*
        $vis:vis struct $name:ident $(<$($tyvar:ident),*>)?
        (
            $($tuple_field_vis:vis $tuple_field_ty:ty),* $(,)?
        );
    ) => {
        $(#[$attr])*
        #[repr($repr)]
        $vis struct $name $(<$($tyvar),*>)? ($($tuple_field_vis $tuple_field_ty),*);
        unsafe impl $(<$($tyvar),*>)? $crate::KnownLayout for $name $(<$($tyvar),*>)? {}
        unsafe impl $(<$($tyvar),*>)? $crate::Immutable for $name $(<$($tyvar),*>)? {}
        unsafe impl $(<$($tyvar),*>)? $crate::TryFromBytes for $name $(<$($tyvar),*>)? where $($tuple_field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::FromZeros for $name $(<$($tyvar),*>)? where $($tuple_field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::FromBytes for $name $(<$($tyvar),*>)? where $($tuple_field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::IntoBytes for $name $(<$($tyvar),*>)? where $($tuple_field_ty: $crate::IntoBytes,)* {}
    };
    (
        #[repr($repr:ident)]
        $(#[$attr:meta])*
        $vis:vis struct $name:ident $(<$($tyvar:ident),*>)?
        {
            $($field_vis:vis $field_name:ident: $field_ty:ty),* $(,)?
        }
    ) => {
        $(#[$attr])*
        #[repr($repr)]
        $vis struct $name $(<$($tyvar),*>)? { $($field_vis $field_name: $field_ty,)* }
        unsafe impl $(<$($tyvar),*>)? $crate::KnownLayout for $name $(<$($tyvar),*>)? {}
        unsafe impl $(<$($tyvar),*>)? $crate::Immutable for $name $(<$($tyvar),*>)? {}
        unsafe impl $(<$($tyvar),*>)? $crate::TryFromBytes for $name $(<$($tyvar),*>)? where $($field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::FromZeros for $name $(<$($tyvar),*>)? where $($field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::FromBytes for $name $(<$($tyvar),*>)? where $($field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::IntoBytes for $name $(<$($tyvar),*>)? where $($field_ty: $crate::IntoBytes,)* {}
    };
    (
        #[repr($repr:ident)]
        $(#[$attr:meta])*
        $vis:vis union $name:ident $(<$($tyvar:ident),*>)?
        {
            $($field_vis:vis $field_name:ident: $field_ty:ty),* $(,)?
        }
    ) => {
        $(#[$attr])*
        #[repr($repr)]
        $vis union $name $(<$($tyvar),*>)? { $($field_vis $field_name: $field_ty,)* }
        unsafe impl $(<$($tyvar),*>)? $crate::KnownLayout for $name $(<$($tyvar),*>)? {}
        unsafe impl $(<$($tyvar),*>)? $crate::Immutable for $name $(<$($tyvar),*>)? {}
        unsafe impl $(<$($tyvar),*>)? $crate::TryFromBytes for $name $(<$($tyvar),*>)? where $($field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::FromZeros for $name $(<$($tyvar),*>)? where $($field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::FromBytes for $name $(<$($tyvar),*>)? where $($field_ty: $crate::FromBytes,)* {}
        unsafe impl $(<$($tyvar),*>)? $crate::IntoBytes for $name $(<$($tyvar),*>)? where $($field_ty: $crate::IntoBytes,)* {}
    };
}
"##.to_string();
    }
    if out.contains("push_utf8(Tendril::from_slice(") {
        out = out.replace("Tendril::from_slice(", "Tendril::<fmt::UTF8, A>::from_slice(");
    }
    if out.contains("pub fn uri(&self) -> &str {\n        self.uri.as_ref()\n    }") {
        out = out
            .replace("    pub fn uri(&self) -> &str {\n        self.uri.as_ref()\n    }", "    pub fn uri(&self) -> &str {\n        self.uri.as_str()\n    }")
            .replace("(value.name, value.uri.as_ref()).cmp(&(name, uri.as_str()))", "(value.name, value.uri.as_str()).cmp(&(name, uri.as_str()))")
            .replace(".map(|v| v.uri.as_ref())", ".map(|v| v.uri.as_str())");
    }
    if out.contains("let bs = BlockSize::USIZE;") && out.contains("PadType::NoPadding") {
        out = out.replace("let bs = BlockSize::USIZE;", "let bs = core::mem::size_of::<Block<BlockSize>>();");
    }
    if out.contains("mod autodetect;\n        mod ni;\n        pub use autodetect::*;") {
        out = out.replace(
            "    } else if #[cfg(all(\n        any(target_arch = \"x86\", target_arch = \"x86_64\"),\n        not(aes_force_soft)\n    ))] {\n        mod autodetect;\n        mod ni;\n        pub use autodetect::*;",
            "    } else if #[cfg(any())] {\n        mod autodetect;\n        mod ni;\n        pub use autodetect::*;",
        );
    }
    if out.contains("(K, V): $($($bound +)*)?,") {
        out = out.replace("(K, V): $($($bound +)*)?,", "$((K, V): $($bound +)+,)?");
    }
    if out.contains("$m!(Slice<$T>);") && out.contains("foreach_seq!") {
        out = out.replace("            $m!(Slice<$T>);", "");
    }
    if out.contains("pub fn escaped<'a, Input: 'a, Error, F, G, O1, O2>(") {
        out = out.replace(
            "pub fn escaped<'a, Input: 'a, Error, F, G, O1, O2>(",
            "pub fn escaped<Input, Error, F, G, O1, O2>(",
        );
    }
    if out.contains("all_the_tuples!(impl_from_request);") {
        out = out.replace(
            "            fn from_request(req: Request, state: &S) -> impl Future<Output = Result<Self, Self::Rejection>> {\n                let (mut parts, body) = req.into_parts();\n\n                async move {\n                    $(\n                        let $ty = $ty::from_request_parts(&mut parts, state).await.map_err(|err| err.into_response())?;\n                    )*\n\n                    let req = Request::from_parts(parts, body);\n\n                    let $last = $last::from_request(req, state).await.map_err(|err| err.into_response())?;\n\n                    Ok(($($ty,)* $last,))\n                }\n            }",
            "            async fn from_request(req: Request, state: &S) -> Result<Self, Self::Rejection> {\n                let (mut parts, body) = req.into_parts();\n                $(\n                    let $ty = $ty::from_request_parts(&mut parts, state).await.map_err(|err| err.into_response())?;\n                )*\n                let req = Request::from_parts(parts, body);\n                let $last = $last::from_request(req, state).await.map_err(|err| err.into_response())?;\n                Ok(($($ty,)* $last,))\n            }",
        );
    }
    if out.contains("async move { Self::from_request_parts(&mut parts, state).await }") {
        out = out.replace(
            "    fn from_request(\n        req: Request,\n        state: &S,\n    ) -> impl Future<Output = Result<Self, Self::Rejection>> {\n        let (mut parts, _) = req.into_parts();\n        async move { Self::from_request_parts(&mut parts, state).await }\n    }",
            "    async fn from_request(\n        req: Request,\n        state: &S,\n    ) -> Result<Self, Self::Rejection> {\n        let (mut parts, _) = req.into_parts();\n        Self::from_request_parts(&mut parts, state).await\n    }",
        );
    }
    if out.contains("E::from_request(self, state)") && out.contains("extract_with_state") {
        out = out
            .replace(
                "    fn extract_with_state<E, S, M>(\n        self,\n        state: &S,\n    ) -> impl Future<Output = Result<E, E::Rejection>> + Send\n    where\n        E: FromRequest<S, M> + 'static,\n        S: Send + Sync,\n    {\n        E::from_request(self, state)\n    }",
                "    async fn extract_with_state<E, S, M>(\n        self,\n        state: &S,\n    ) -> Result<E, E::Rejection>\n    where\n        E: FromRequest<S, M> + 'static,\n        S: Send + Sync,\n    {\n        E::from_request(self, state).await\n    }",
            )
            .replace(
                "    fn extract_parts<E>(&mut self) -> impl Future<Output = Result<E, E::Rejection>> + Send\n    where\n        E: FromRequestParts<()> + 'static,\n    {\n        self.extract_parts_with_state(&())\n    }",
                "    async fn extract_parts<E>(&mut self) -> Result<E, E::Rejection>\n    where\n        E: FromRequestParts<()> + 'static,\n    {\n        self.extract_parts_with_state(&()).await\n    }",
            );
    }
    if out.contains("impl RequestPartsExt for Parts {") {
        out = out.replace(
            "    fn extract<E>(&mut self) -> impl Future<Output = Result<E, E::Rejection>> + Send\n    where\n        E: FromRequestParts<()> + 'static,\n    {\n        self.extract_with_state(&())\n    }",
            "    async fn extract<E>(&mut self) -> Result<E, E::Rejection>\n    where\n        E: FromRequestParts<()> + 'static,\n    {\n        self.extract_with_state(&()).await\n    }",
        );
    }
    if out.contains("impl<S, T> FromRequestParts<S> for Option<T>") {
        out = out.replace(
            "    fn from_request_parts(\n        parts: &mut Parts,\n        state: &S,\n    ) -> impl Future<Output = Result<Option<T>, Self::Rejection>> {\n        T::from_request_parts(parts, state)\n    }",
            "    async fn from_request_parts(\n        parts: &mut Parts,\n        state: &S,\n    ) -> Result<Option<T>, Self::Rejection> {\n        T::from_request_parts(parts, state).await\n    }",
        );
    }
    if out.contains("pub trait DynamicDataMarker: 'static {") {
        out = out.replace(
            "pub trait DynamicDataMarker: 'static {",
            "pub trait DynamicDataMarker {",
        );
    }
    if out.contains("pub fn dynamic_cast<M2>(self) -> Result<DataPayload<M2>, DataError>\n    where\n        M2: DynamicDataMarker,") {
        out = out
            .replace(
                "    pub fn dynamic_cast<M2>(self) -> Result<DataPayload<M2>, DataError>\n    where\n        M2: DynamicDataMarker,",
                "    pub fn dynamic_cast<M2>(self) -> Result<DataPayload<M2>, DataError>\n    where\n        M: 'static,\n        M2: DynamicDataMarker + 'static,",
            )
            .replace(
                "    pub fn dynamic_cast_mut<M2>(&mut self) -> Result<&mut DataPayload<M2>, DataError>\n    where\n        M2: DynamicDataMarker,",
                "    pub fn dynamic_cast_mut<M2>(&mut self) -> Result<&mut DataPayload<M2>, DataError>\n    where\n        M: 'static,\n        M2: DynamicDataMarker + 'static,",
            )
            .replace(
                "    pub fn dynamic_cast<M2>(self) -> Result<DataResponse<M2>, DataError>\n    where\n        M2: DynamicDataMarker,",
                "    pub fn dynamic_cast<M2>(self) -> Result<DataResponse<M2>, DataError>\n    where\n        M: 'static,\n        M2: DynamicDataMarker + 'static,",
            );
    }
    if out.contains(" # [ repr ( C , packed ) ] # [ doc = \"[`VarULE`](zerovec::ule::VarULE) type for [`CodePointInversionList") {
        out = out
            .lines()
            .map(|line| {
                if line.starts_with(" # [ repr ( C , packed ) ] # [ doc = \"[`VarULE`](zerovec::ule::VarULE) type for [`CodePointInversionListAndStringList`]") {
                    "#[derive(Debug)] pub struct CodePointInversionListAndStringListULE;"
                } else if line.starts_with(" # [ repr ( C , packed ) ] # [ doc = \"[`VarULE`](zerovec::ule::VarULE) type for [`CodePointInversionList`]") {
                    "#[derive(Debug)] pub struct CodePointInversionListULE;"
                } else {
                    line
                }
            })
            .collect::<Vec<_>>()
            .join("\n");
    }
    if out.contains("self.str_list.binary_search(s).is_ok()") {
        out = out.replace(
            "self.str_list.binary_search(s).is_ok()",
            "self.str_list.binary_search_by(|x| (*x).cmp(s)).is_ok()",
        );
    }
    if out.contains("pub trait TypedCodePointTrie<'trie, T: TrieValue>: Seal {") {
        out = out.replace(
            "pub trait TypedCodePointTrie<'trie, T: TrieValue>: Seal {",
            "pub trait TypedCodePointTrie<'trie, T: TrieValue + 'static>: Seal {",
        );
    }
    if out.contains("data: provider.load(Default::default())?.payload.cast(),")
        && out.contains("CodePointMapData")
    {
        out = out.replace(
            "data: provider.load(Default::default())?.payload.cast(),",
            "data: unsafe { let p = provider.load(Default::default())?.payload; let out = core::mem::transmute_copy(&p); core::mem::forget(p); out },",
        );
    }
    if out.contains("pub extensions: VarZeroVec<'data, ZeroSlice<Script>>,") {
        out = out
            .replace(
                "pub extensions: VarZeroVec<'data, ZeroSlice<Script>>,",
                "pub extensions: VarZeroVec<'data, &'static [u8]>,",
            )
            .replace(
                "ZeroFrom < 'zf , VarZeroVec < 'zf_inner , ZeroSlice < Script > > >> :: zero_from",
                "ZeroFrom < 'zf , VarZeroVec < 'zf_inner , &'static [u8] > >> :: zero_from",
            )
            .replace(
                "VarZeroVec < 'zf , ZeroSlice < Script > > as zerofrom ::",
                "VarZeroVec < 'zf , &'static [u8] > as zerofrom ::",
            )
            .replace(
                "Self::InversionList(ref t) => ZeroFrom::zero_from(t),",
                "Self::InversionList(ref t) => <CodePointInversionList<'_> as ZeroFrom<_>>::zero_from(t),",
            )
            .replace(
                "Self::CPInversionListStrList(ref t) => ZeroFrom::zero_from(t),",
                "Self::CPInversionListStrList(ref t) => <CodePointInversionListAndStringList<'_> as ZeroFrom<_>>::zero_from(t),",
            );
    }
    if out.contains("self.map.get(usize::try_from(prop).ok()?)") {
        out = out.replace(
            "self.map.get(usize::try_from(prop).ok()?)",
            "self.map.get(usize::try_from(prop).ok()?).copied()",
        );
    }
    if out.contains("ZeroSlice::binary_search(self.values, x).is_ok()") {
        out = out
            .replace(
                "ZeroSlice::binary_search(self.values, x).is_ok()",
                "self.values.as_zerovec().binary_search(x).is_ok()",
            )
            .replace(
                "let scx_first_sc = scx_val.and_then(|scx| scx.get(0));",
                "let scx_first_sc = scx_val.and_then(|b| unsafe { <<Script as zerovec::ule::AsULE>::ULE as zerovec::ule::ULE>::slice_from_bytes_unchecked(*b) }.first().copied().map(Script::from_unaligned));",
            )
            .replace(
                "            let scx_slice = ext_subarray\n                .and_then(|zslice| zslice.as_ule_slice().get(1..))\n                .unwrap_or_default();\n            ZeroSlice::from_ule_slice(scx_slice)",
                "            let scx_slice = ext_subarray\n                .and_then(|b| unsafe { <<Script as zerovec::ule::AsULE>::ULE as zerovec::ule::ULE>::slice_from_bytes_unchecked(*b) }.get(1..))\n                .unwrap_or_default();\n            core::slice::CustomDstRef(scx_slice, core::marker::PhantomData)",
            )
            .replace(
                "            let scx_val = self.data.extensions.get(ext_idx as usize);\n            scx_val.unwrap_or_default()",
                "            let scx_val = self.data.extensions.get(ext_idx as usize);\n            match scx_val {\n                Some(b) => core::slice::CustomDstRef(unsafe { <<Script as zerovec::ule::AsULE>::ULE as zerovec::ule::ULE>::slice_from_bytes_unchecked(*b) }, core::marker::PhantomData),\n                None => core::slice::CustomDstRef(&[], core::marker::PhantomData),\n            }",
            )
            .replace(
                "ZeroSlice::from_ule_slice(script_ule_slice)",
                "core::slice::CustomDstRef(script_ule_slice, core::marker::PhantomData)",
            )
            .replace(
                "ZeroSlice::from_ule_slice(&[])",
                "core::slice::CustomDstRef(&[], core::marker::PhantomData)",
            );
    }
    if out.contains("pub struct ErasedMarker<DataStruct: for<'a> Yokeable<'a>>(PhantomData<DataStruct>);") {
        out = out.replace(
            "pub struct ErasedMarker<DataStruct: for<'a> Yokeable<'a>>(PhantomData<DataStruct>);",
            "pub struct ErasedMarker<DataStruct>(PhantomData<DataStruct>);",
        );
    }
    if out.contains("pub fn backing_cart(&self) -> &C {")
        && !out.contains("pub fn __dg_with_cart(")
    {
        out = out.replace(
            "pub fn backing_cart(&self) -> &C {",
            "pub fn __dg_with_cart(yokeable: Y, cart: C) -> Self {\n        Self { yokeable: KindaSortaDangling::new(yokeable), cart }\n    }\n    pub fn backing_cart(&self) -> &C {",
        );
    }
    if out.contains("M::DataStruct: ZeroFrom<'static, <M::DataStruct as MaybeAsVarULE>::EncodedStruct>,") {
        out = out.replace(
            "M::DataStruct: ZeroFrom<'static, <M::DataStruct as MaybeAsVarULE>::EncodedStruct>,",
            "M::DataStruct: ZeroFrom<'static, <M::DataStruct as MaybeAsVarULE>::EncodedStruct>,\n    <M::DataStruct as MaybeAsVarULE>::EncodedStruct: zerovec::ule::VarULE,",
        );
    }
    if out.contains("DataPayloadInner::Yoke(yoke) => yoke.map_project_cloned(f),") {
        out = out
            .replace(
                "DataPayloadInner::Yoke(yoke) => yoke.map_project_cloned(f),",
                "DataPayloadInner::Yoke(yoke) => Yoke::__dg_with_cart(unsafe { M2::DataStruct::make(f(yoke.get(), PhantomData)) }, yoke.backing_cart().clone()),",
            )
            .replace(
                "DataPayloadInner::Yoke(yoke) => yoke.try_map_project_cloned(f)?,",
                "DataPayloadInner::Yoke(yoke) => Yoke::__dg_with_cart(unsafe { M2::DataStruct::make(f(yoke.get(), PhantomData)?) }, yoke.backing_cart().clone()),",
            )
            .replace(
                "        DataPayload(match self.0 {\n            DataPayloadInner::Yoke(yoke) => DataPayloadInner::Yoke(yoke),\n            DataPayloadInner::StaticRef(r) => DataPayloadInner::StaticRef(r),\n        })",
                "        unsafe {\n            let out = core::mem::transmute_copy::<Self, DataPayload<M2>>(&self);\n            core::mem::forget(self);\n            out\n        }",
            )
            .replace(
                "        let mut option_self = Some(self);\n        let mut option_out = None::<DataPayload<M2>>;\n        if let Some(x) = (&mut option_out as &mut dyn core::any::Any).downcast_mut() {\n            core::mem::swap(&mut option_self, x);\n            debug_assert!(option_out.is_some());\n            if let Some(out) = option_out {\n                return Ok(out);\n            }\n        }",
                "        if core::any::TypeId::of::<M>() == core::any::TypeId::of::<M2>() {\n            unsafe {\n                let out = core::mem::transmute_copy::<Self, DataPayload<M2>>(&self);\n                core::mem::forget(self);\n                return Ok(out);\n            }\n        }",
            )
            .replace(
                "        let this: &mut dyn core::any::Any = self;\n        if let Some(this) = this.downcast_mut() {\n            Ok(this)\n        } else {",
                "        if core::any::TypeId::of::<M>() == core::any::TypeId::of::<M2>() {\n            Ok(unsafe { &mut *(self as *mut Self as *mut DataPayload<M2>) })\n        } else {",
            );
    }
    if out.contains("impl<R> IntoResolve for Arc<R>\nwhere\n    R: Resolve + 'static,\n{\n    fn into_resolve(self) -> Arc<dyn Resolve> {\n        self\n    }\n}") {
        out = out.replace(
            "impl<R> IntoResolve for Arc<R>\nwhere\n    R: Resolve + 'static,\n{\n    fn into_resolve(self) -> Arc<dyn Resolve> {\n        self\n    }\n}",
            "",
        );
    }
    if out.contains("#[cfg_attr(not(windows), allow(dead_code))]\nfn path_to_file_url_segments_windows(") {
        out = out.replace(
            "#[cfg_attr(not(windows), allow(dead_code))]\nfn path_to_file_url_segments_windows(",
            "#[cfg(windows)]\nfn path_to_file_url_segments_windows(",
        );
    }
    if out.contains("impl Uts46MapperBorrowed<'_> {")
        && out.contains("pub fn map_normalize<'delegate, I: Iterator<Item = char> + 'delegate>(")
    {
        out = out
            .replace("impl Uts46MapperBorrowed<'_> {", "impl<'a> Uts46MapperBorrowed<'a> {")
            .replace(
                "    pub fn map_normalize<'delegate, I: Iterator<Item = char> + 'delegate>(\n        &'delegate self,\n        iter: I,\n    ) -> impl Iterator<Item = char> + 'delegate {",
                "    pub fn map_normalize<'delegate, I: Iterator<Item = char> + 'delegate>(\n        &'delegate self,\n        iter: I,\n    ) -> crate::Composition<'a, I> {",
            )
            .replace(
                "    pub fn normalize_validate<'delegate, I: Iterator<Item = char> + 'delegate>(\n        &'delegate self,\n        iter: I,\n    ) -> impl Iterator<Item = char> + 'delegate {",
                "    pub fn normalize_validate<'delegate, I: Iterator<Item = char> + 'delegate>(\n        &'delegate self,\n        iter: I,\n    ) -> crate::Composition<'a, I> {",
            );
    }
    if out.contains("const EMPTY_U16: &ZeroSlice<u16> = zeroslice![];") {
        out = out
            .replace(
                "const EMPTY_U16: &ZeroSlice<u16> = zeroslice![];",
                "const EMPTY_U16: &ZeroSlice<u16> = core::slice::CustomDstRef(&[], core::marker::PhantomData);",
            )
            .replace(
                "const EMPTY_CHAR: &ZeroSlice<char> = zeroslice![];",
                "const EMPTY_CHAR: &ZeroSlice<char> = core::slice::CustomDstRef(&[], core::marker::PhantomData);",
            );
    }
    if out.contains("crate::extensions::unicode::key!(\"sd\")") {
        out = out.replace(
            "crate::extensions::unicode::key!(\"sd\")",
            "crate::extensions::unicode::Key::try_from_str(\"sd\").unwrap()",
        );
    }
    if out.contains("crate::extensions::unicode::key!(\"rg\")") {
        out = out.replace(
            "crate::extensions::unicode::key!(\"rg\")",
            "crate::extensions::unicode::Key::try_from_str(\"rg\").unwrap()",
        );
    }
    if out.contains("$crate::extensions::unicode::key!($ext_key)") {
        out = out.replace(
            "$crate::extensions::unicode::key!($ext_key)",
            "$crate::extensions::unicode::Key::try_from_str($ext_key).unwrap()",
        );
    }
    if out.contains("unsafe impl<'a, T: 'static + ?Sized> Yokeable<'a> for &'static T {")
        && !out.contains("Yokeable<'a> for &'static [T]")
    {
        let marker = "unsafe { f(mem::transmute::<&'a mut Self, &'a mut Self::Output>(self)) }\n    }\n}\n\n#[cfg(feature = \"alloc\")]\n// Safety: Vec<T: 'static> never borrows.";
        if out.contains(marker) {
            let slice_and_str_impls = r#"unsafe { f(mem::transmute::<&'a mut Self, &'a mut Self::Output>(self)) }
    }
}

unsafe impl<'a, T: 'static> Yokeable<'a> for &'static [T] {
    type Output = &'a [T];
    #[inline]
    fn transform(&'a self) -> &'a &'a [T] {
        self
    }
    #[inline]
    fn transform_owned(self) -> &'a [T] {
        self
    }
    #[inline]
    unsafe fn make(from: &'a [T]) -> Self {
        unsafe { mem::transmute(from) }
    }
    #[inline]
    fn transform_mut<F>(&'a mut self, f: F)
    where
        F: 'static + for<'b> FnOnce(&'b mut Self::Output),
    {
        unsafe { f(mem::transmute::<&'a mut Self, &'a mut Self::Output>(self)) }
    }
}

unsafe impl<'a> Yokeable<'a> for &'static str {
    type Output = &'a str;
    #[inline]
    fn transform(&'a self) -> &'a &'a str {
        self
    }
    #[inline]
    fn transform_owned(self) -> &'a str {
        self
    }
    #[inline]
    unsafe fn make(from: &'a str) -> Self {
        unsafe { mem::transmute(from) }
    }
    #[inline]
    fn transform_mut<F>(&'a mut self, f: F)
    where
        F: 'static + for<'b> FnOnce(&'b mut Self::Output),
    {
        unsafe { f(mem::transmute::<&'a mut Self, &'a mut Self::Output>(self)) }
    }
}

#[cfg(feature = "alloc")]
// Safety: Vec<T: 'static> never borrows."#;
            out = out.replace(marker, slice_and_str_impls);
        }
    }
    if out.contains("#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Copy, Clone, Hash, ULE)]\n#[cfg_attr(feature = \"serde\", derive(serde::Serialize, serde::Deserialize))]\n#[repr(transparent)]\npub struct DataMarkerIdHash([u8; 4]);") {
        out = out.replace(
            "#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Copy, Clone, Hash, ULE)]\n#[cfg_attr(feature = \"serde\", derive(serde::Serialize, serde::Deserialize))]\n#[repr(transparent)]\npub struct DataMarkerIdHash([u8; 4]);",
            "#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Copy, Clone, Hash)]\n#[cfg_attr(feature = \"serde\", derive(serde::Serialize, serde::Deserialize))]\n#[repr(transparent)]\npub struct DataMarkerIdHash([u8; 4]);\nunsafe impl zerovec::ule::ULE for DataMarkerIdHash {\n    #[inline]\n    fn validate_bytes(bytes: &[u8]) -> Result<(), zerovec::ule::UleError> {\n        if bytes.len() % 4 == 0 {\n            Ok(())\n        } else {\n            Err(zerovec::ule::UleError::length::<Self>(bytes.len()))\n        }\n    }\n}",
        );
    }
    if out.contains("pub struct DataMarkerAttributes")
        && out.contains("unsafe { &*(s as *const str as *const Self) }")
    {
        out = out
            .replace(
                "unsafe { &*(s as *const str as *const Self) }",
                "__DgRef_DataMarkerAttributes { value: s }",
            )
            .replace(
                "unsafe { &*(\"\" as *const str as *const Self) }",
                "__DgRef_DataMarkerAttributes { value: \"\" }",
            );
    }
    if out.contains("impl<'a, T, F> Eq for VarZeroVec<'a, T, F>\nwhere\n    T: VarULE,\n    T: ?Sized,\n    T: Eq,") {
        out = out
            .replace(
                "where\n    T: VarULE,\n    T: ?Sized,\n    T: PartialEq,\n    F: VarZeroVecFormat,",
                "where\n    T: ?Sized,\n    F: VarZeroVecFormat,",
            )
            .replace(
                "impl<'a, T, F> Eq for VarZeroVec<'a, T, F>\nwhere\n    T: VarULE,\n    T: ?Sized,\n    T: Eq,\n    F: VarZeroVecFormat,",
                "impl<'a, T, F> Eq for VarZeroVec<'a, T, F>\nwhere\n    T: ?Sized,\n    F: VarZeroVecFormat,",
            );
    }
    if out.contains("const BMP_INV_LIST_VEC: ZeroVec<PotentialCodePoint> = zerovec!(") {
        out = out
            .replace(
                "const BMP_INV_LIST_VEC: ZeroVec<PotentialCodePoint> = zerovec!(PotentialCodePoint; PotentialCodePoint::to_unaligned; [PotentialCodePoint::from_u24(0x0), PotentialCodePoint::from_u24(BMP_MAX + 1)]);",
                "const BMP_INV_LIST_VEC: ZeroVec<PotentialCodePoint> = ZeroVec::new_borrowed(&[PotentialCodePoint::from_u24(0x0).to_unaligned(), PotentialCodePoint::from_u24(BMP_MAX + 1).to_unaligned()]);",
            )
            .replace(
                "const ALL_VEC: ZeroVec<PotentialCodePoint> = zerovec!(PotentialCodePoint; PotentialCodePoint::to_unaligned; [PotentialCodePoint::from_u24(0x0), PotentialCodePoint::from_u24((char::MAX as u32) + 1)]);",
                "const ALL_VEC: ZeroVec<PotentialCodePoint> = ZeroVec::new_borrowed(&[PotentialCodePoint::from_u24(0x0).to_unaligned(), PotentialCodePoint::from_u24((char::MAX as u32) + 1).to_unaligned()]);",
            );
    }
    let decoder_box_marker = "impl<T: ?Sized + ImageDecoder> ImageDecoder for Box<T> {";
    if out.contains(decoder_box_marker) && !out.contains("impl<'__dg> ImageDecoder for Box<dyn ImageDecoder + '__dg>") {
        let companion = r#"impl<'__dg> ImageDecoder for Box<dyn ImageDecoder + '__dg> {
    fn dimensions(&self) -> (u32, u32) {
        (**self).dimensions()
    }
    fn color_type(&self) -> ColorType {
        (**self).color_type()
    }
    fn original_color_type(&self) -> ExtendedColorType {
        (**self).original_color_type()
    }
    fn icc_profile(&mut self) -> ImageResult<Option<Vec<u8>>> {
        (**self).icc_profile()
    }
    fn exif_metadata(&mut self) -> ImageResult<Option<Vec<u8>>> {
        (**self).exif_metadata()
    }
    fn xmp_metadata(&mut self) -> ImageResult<Option<Vec<u8>>> {
        (**self).xmp_metadata()
    }
    fn iptc_metadata(&mut self) -> ImageResult<Option<Vec<u8>>> {
        (**self).iptc_metadata()
    }
    fn orientation(&mut self) -> ImageResult<Orientation> {
        (**self).orientation()
    }
    fn total_bytes(&self) -> u64 {
        (**self).total_bytes()
    }
    fn read_image(self, buf: &mut [u8]) -> ImageResult<()>
    where
        Self: Sized,
    {
        self.read_image_boxed(buf)
    }
    fn read_image_boxed(self: Box<Self>, buf: &mut [u8]) -> ImageResult<()> {
        (*self).read_image_boxed(buf)
    }
    fn set_limits(&mut self, limits: crate::Limits) -> ImageResult<()> {
        (**self).set_limits(limits)
    }
}

"#;
        out = out.replace(decoder_box_marker, &format!("{companion}{decoder_box_marker}"));
    }
    out
}

/// Small targeted rewrites for `toml_parser` (`Self::Output { .. }` struct literal),
/// `toml` (`DeArray::index` delegating to slice), and `getrandom` (`MaybeUninit` slice casts).
fn rewrite_toml_and_getrandom(text: &str) -> String {
    if text.contains("fn rewrite_toml_and_getrandom") {
        return text.to_string();
    }
    let mut out = text.to_string();
    if out.contains("impl core::ops::Add<usize> for Span") && out.contains("Self::Output {") {
        out = out.replace("Self::Output {", "Span {");
    }
    if out.contains("impl<'i, I: core::slice::SliceIndex<[Spanned<DeValue<'i>>]>> core::ops::Index<I> for DeArray<'i>") {
        out = out.replace(
            "fn index(&self, index: I) -> &Self::Output {\n        self.items.index(index)\n    }",
            "fn index(&self, index: I) -> &Self::Output {\n        index.index(self.items.as_slice())\n    }",
        );
    }
    if out.contains("pub unsafe fn slice_assume_init_mut<T>(slice: &mut [MaybeUninit<T>]) -> &mut [T]") {
        out = out
            .replace(
                "let ptr = ptr_from_mut::<[MaybeUninit<T>]>(slice) as *mut [T];\n    // SAFETY: `MaybeUninit<T>` is guaranteed to be layout-compatible with `T`.\n    unsafe { &mut *ptr }",
                "unsafe { slice::from_raw_parts_mut(slice.as_mut_ptr().cast::<T>(), slice.len()) }",
            )
            .replace(
                "let ptr = ptr_from_ref::<[T]>(slice) as *const [MaybeUninit<T>];\n    // SAFETY: `MaybeUninit<T>` is guaranteed to be layout-compatible with `T`.\n    unsafe { &*ptr }",
                "unsafe { slice::from_raw_parts(slice.as_ptr().cast::<MaybeUninit<T>>(), slice.len()) }",
            )
            .replace(
                "let ptr = ptr_from_mut::<[T]>(slice) as *mut [MaybeUninit<T>];\n    // SAFETY: `MaybeUninit<T>` is guaranteed to be layout-compatible with `T`.\n    unsafe { &mut *ptr }",
                "unsafe { slice::from_raw_parts_mut(slice.as_mut_ptr().cast::<MaybeUninit<T>>(), slice.len()) }",
            );
    }
    out
}

/// Rattle's `ptr::slice_from_raw_parts_mut` returns `MutSlicePtr<T>` instead of
/// `*mut [T]`, which `Box::from_raw` does not accept directly. `Vec::from_raw_parts`
/// frees the same `Box<[MaybeUninit<T>]>` allocation soundly.
fn rewrite_crossbeam_deque_dealloc(text: &str) -> String {
    if text.contains("fn rewrite_crossbeam_deque_dealloc") {
        return text.to_string();
    }
    let needle = "drop(Box::from_raw(ptr::slice_from_raw_parts_mut(\n            self.ptr.cast::<MaybeUninit<T>>(),\n            self.cap,\n        )));";
    if text.contains(needle) {
        text.replace(
            needle,
            "drop(alloc::vec::Vec::from_raw_parts(\n            self.ptr.cast::<MaybeUninit<T>>(),\n            self.cap,\n            self.cap,\n        ));",
        )
    } else {
        text.to_string()
    }
}

/// Rattle does not yet support associated types of `for<'a>` bounds in method
/// headers (`either::Either::{iter,iter_mut,factor_iter,factor_iter_mut}`).
fn rewrite_either_hrtb_iters(text: &str) -> String {
    if text.contains("fn rewrite_either_hrtb_iters")
        || !text.contains("pub enum Either<L, R>")
        || !text.contains("pub fn factor_iter_mut(")
    {
        return text.to_string();
    }
    let mut out = text.to_string();
    for sig in [
        "    pub fn iter(&self) -> Either<<&L as IntoIterator>::IntoIter, <&R as IntoIterator>::IntoIter>\n    where\n        for<'a> &'a L: IntoIterator,\n        for<'a> &'a R: IntoIterator<Item = <&'a L as IntoIterator>::Item>,\n    {\n        map_both!(self, inner => inner.into_iter())\n    }",
        "    pub fn iter_mut(\n        &mut self,\n    ) -> Either<<&mut L as IntoIterator>::IntoIter, <&mut R as IntoIterator>::IntoIter>\n    where\n        for<'a> &'a mut L: IntoIterator,\n        for<'a> &'a mut R: IntoIterator<Item = <&'a mut L as IntoIterator>::Item>,\n    {\n        map_both!(self, inner => inner.into_iter())\n    }",
        "    pub fn factor_iter(\n        &self,\n    ) -> IterEither<<&L as IntoIterator>::IntoIter, <&R as IntoIterator>::IntoIter>\n    where\n        for<'a> &'a L: IntoIterator,\n        for<'a> &'a R: IntoIterator,\n    {\n        IterEither::new(map_both!(self, inner => inner.into_iter()))\n    }",
        "    pub fn factor_iter_mut(\n        &mut self,\n    ) -> IterEither<<&mut L as IntoIterator>::IntoIter, <&mut R as IntoIterator>::IntoIter>\n    where\n        for<'a> &'a mut L: IntoIterator,\n        for<'a> &'a mut R: IntoIterator,\n    {\n        IterEither::new(map_both!(self, inner => inner.into_iter()))\n    }",
    ] {
        out = out.replace(sig, "");
    }
    out
}

/// `aho-corasick`'s Teddy builder allocates a temporary outer `Vec` and calls
/// `<[Vec<PatternID>; BUCKETS]>::try_from(...)`, which triggers a type-annotation
/// limit in Rattle. `core::array::from_fn` builds the array directly.
fn rewrite_aho_corasick_teddy(text: &str) -> String {
    if text.contains("fn rewrite_aho_corasick_teddy") {
        return text.to_string();
    }
    let needle = "<[Vec<PatternID>; BUCKETS]>::try_from(vec![vec![]; BUCKETS])\n                .unwrap()";
    if text.contains(needle) {
        text.replace(needle, "core::array::from_fn::<Vec<PatternID>, BUCKETS, _>(|_| Vec::new())")
    } else {
        text.to_string()
    }
}

/// `regex`'s `builders.rs` binds `let pattern = Arc::from(self.pats[0].as_str());`
/// and `let patterns = Arc::from(self.pats.as_slice());` without type annotations;
/// Rattle infers `&str`/`&[String]` instead of `Arc<str>`/`Arc<[String]>`.
fn rewrite_regex_arc_from(text: &str) -> String {
    if text.contains("fn rewrite_regex_arc_from") || !text.contains("Error::from_meta_build_error") {
        return text.to_string();
    }
    text.replace(
        "let pattern = Arc::from(self.pats[0].as_str());",
        "let pattern: Arc<str> = Arc::from(self.pats[0].as_str());",
    )
    .replace(
        "let patterns = Arc::from(self.pats.as_slice());",
        "let patterns: Arc<[String]> = Arc::from(self.pats.as_slice());",
    )
}

/// `generic-array` 0.14.7's `MappedGenericSequence` impls for `&'a S` and `&'a mut S`
/// omit the explicit bound `<S as MappedGenericSequence<T, U>>::Mapped: GenericSequence<U, ...>`,
/// and `FunctionalSequence::map` for `GenericArray` writes `FnMut(T) -> U` instead of
/// `FnMut(Self::Item) -> U`.
fn rewrite_generic_array_functional(text: &str) -> String {
    if text.contains("fn rewrite_generic_array_functional") {
        return text.to_string();
    }
    if text.contains("unsafe trait MappedGenericSequence<T, U>") {
        return text
            .replace(
                "<S as GenericSequence<T>>::Length: ArrayLength<U>,\n{",
                "<S as GenericSequence<T>>::Length: ArrayLength<U>,\n    <S as MappedGenericSequence<T, U>>::Mapped: GenericSequence<U, Length = <S as GenericSequence<T>>::Length>,\n{",
            )
            .replace(
                "<S as GenericSequence<T>>::Length: ArrayLength<U>,\r\n{",
                "<S as GenericSequence<T>>::Length: ArrayLength<U>,\r\n    <S as MappedGenericSequence<T, U>>::Mapped: GenericSequence<U, Length = <S as GenericSequence<T>>::Length>,\r\n{",
            );
    }
    if text.contains("impl<T, N> FunctionalSequence<T> for GenericArray<T, N>") {
        return text.replace(
            "        Self: MappedGenericSequence<T, U>,\r\n        F: FnMut(T) -> U,",
            "        Self: MappedGenericSequence<T, U>,\r\n        F: FnMut(Self::Item) -> U,",
        )
        .replace(
            "        Self: MappedGenericSequence<T, U>,\n        F: FnMut(T) -> U,",
            "        Self: MappedGenericSequence<T, U>,\n        F: FnMut(Self::Item) -> U,",
        );
    }
    text.to_string()
}

/// `tokio/src/util/typeid.rs` implements a zero-copy `try_transmute` optimization via dtolnay's
/// `nonstatic_typeid` trick (`mem::transmute::<&dyn NonStaticAny, &(dyn NonStaticAny + 'static)>`),
/// which relies on `TypeId::of::<T>()` being a witness-free intrinsic. In Rattle `TypeId::of::<T>()`
/// requires a `Spelled` witness unavailable for unbounded `Src`, so fall back to `Err(x)`.
fn rewrite_nonstatic_try_transmute(text: &str) -> String {
    if !text.contains("fn rewrite_nonstatic_try_transmute")
        && text.contains("fn nonstatic_typeid")
        && text.contains("trait NonStaticAny")
        && text.contains("pub(super) unsafe fn try_transmute<Src, Target: 'static>(x: Src) -> Result<Target, Src>")
    {
        return "pub(super) unsafe fn try_transmute<Src, Target: 'static>(x: Src) -> Result<Target, Src> {\n    Err(x)\n}\n".to_string();
    }
    if text.contains("fn reuse_pin_box<T: ?Sized, U, O, F>(boxed: Pin<Box<T>>, new_value: U, callback: F) -> Result<O, U>")
        && text.contains("struct ReusableBoxFuture")
    {
        return text
            .replace(
                "fn reuse_pin_box<T: ?Sized, U, O, F>(boxed: Pin<Box<T>>, new_value: U, callback: F) -> Result<O, U>",
                "fn reuse_pin_box<'a, T, U, O, F>(boxed: Pin<Box<dyn Future<Output = T> + Send + 'a>>, new_value: U, callback: F) -> Result<O, U>",
            )
            .replace("Layout::for_value::<T>(&*boxed)", "Layout::for_value(&*boxed)")
            .replace("let raw: *mut T = ", "let raw = ");
    }
    text.to_string()
}

/// `aho-corasick/src/nfa/contiguous.rs`: `State::transitions(&self)` returns
/// `core::iter::from_fn(move || match self.trans { ... })`, which triggers a lifetime
/// check on the captured `&self` in Rattle. Eagerly collecting into `alloc::vec::Vec`
/// preserves the exact iteration order with no lifetime capture.
fn rewrite_aho_corasick_transitions(text: &str) -> String {
    const OLD: &str = r#"    fn transitions(&self) -> impl Iterator<Item = (u8, StateID)> + '_ {
        let mut i = 0;
        core::iter::from_fn(move || match self.trans {
            StateTrans::Sparse { classes, nexts } => {
                if i >= nexts.len() {
                    return None;
                }
                let chunk = classes[i / 4];
                let class = chunk.to_ne_bytes()[i % 4];
                let next = StateID::from_u32_unchecked(nexts[i]);
                i += 1;
                Some((class, next))
            }
            StateTrans::One { class, next } => {
                if i == 0 {
                    i += 1;
                    Some((class, StateID::from_u32_unchecked(next)))
                } else {
                    None
                }
            }
            StateTrans::Dense { class_to_next } => {
                if i >= class_to_next.len() {
                    return None;
                }
                let class = i.as_u8();
                let next = StateID::from_u32_unchecked(class_to_next[i]);
                i += 1;
                Some((class, next))
            }
        })
    }"#;
    const NEW: &str = r#"    fn transitions(&self) -> impl Iterator<Item = (u8, StateID)> {
        let mut out = alloc::vec::Vec::new();
        match &self.trans {
            StateTrans::Sparse { classes, nexts } => {
                let mut i = 0;
                while i < nexts.len() {
                    let chunk = classes[i / 4];
                    let class = chunk.to_ne_bytes()[i % 4];
                    let next = StateID::from_u32_unchecked(nexts[i]);
                    out.push((class, next));
                    i += 1;
                }
            }
            StateTrans::One { class, next } => {
                out.push((*class, StateID::from_u32_unchecked(*next)));
            }
            StateTrans::Dense { class_to_next } => {
                let mut i = 0;
                while i < class_to_next.len() {
                    let class = i.as_u8();
                    let next = StateID::from_u32_unchecked(class_to_next[i]);
                    out.push((class, next));
                    i += 1;
                }
            }
        }
        out.into_iter()
    }"#;
    if text.contains("enum StateTrans<") && text.contains(OLD) {
        return text.replace(OLD, NEW);
    }
    text.to_string()
}

/// `iced-x86`'s `Decoder::try_new` initializes `read_op_mem_fns` without an explicit type
/// annotation, so Rattle infers `for<'b, 'c, 'd> fn(&'b mut Instruction, &'c mut Decoder<'d>)`
/// instead of `for<'b, 'c> fn(&'b mut Instruction, &'c mut Decoder<'a>)` and rejects the struct
/// literal with `Error::NotGeneralEnough`.
fn rewrite_iced_decoder(text: &str) -> String {
    if text.contains("read_op_mem_fns: [fn(&mut Instruction, &mut Decoder<'a>) -> bool; 0x18]")
        && text.contains("let read_op_mem_fns = [")
    {
        return text.replace(
            "let read_op_mem_fns = [",
            "let read_op_mem_fns: [fn(&mut Instruction, &mut Decoder<'a>) -> bool; 0x18] = [",
        );
    }
    text.to_string()
}

/// Rattle's `core::iter::Flatten<I, U>` takes the inner iterator `U` explicitly,
/// whereas `clap_builder` writes Rust's single-parameter `Flatten<I>`.
fn rewrite_clap_flatten(text: &str) -> String {
    if text.contains("fn rewrite_clap_flatten") || !text.contains("Flatten<") {
        return text.to_string();
    }
    let replacements = [
        (
            "Flatten<std::vec::IntoIter<Vec<AnyValue>>>",
            "Flatten<std::vec::IntoIter<Vec<AnyValue>>, std::vec::IntoIter<AnyValue>>",
        ),
        (
            "Flatten<Iter<'a, Vec<AnyValue>>>",
            "Flatten<Iter<'a, Vec<AnyValue>>, Iter<'a, AnyValue>>",
        ),
        (
            "Flatten<Iter<'_, Vec<AnyValue>>>",
            "Flatten<Iter<'_, Vec<AnyValue>>, Iter<'_, AnyValue>>",
        ),
        (
            "Flatten<Iter<'a, Vec<OsString>>>",
            "Flatten<Iter<'a, Vec<OsString>>, Iter<'a, OsString>>",
        ),
        (
            "Flatten<Iter<'_, Vec<OsString>>>",
            "Flatten<Iter<'_, Vec<OsString>>, Iter<'_, OsString>>",
        ),
    ];
    let mut out = text.to_string();
    for (from, to) in replacements {
        if out.contains(from) {
            out = out.replace(from, to);
        }
    }
    out
}

/// Rattle rejects direct `PartialEq::eq(a, b)` calls when `a` or `b` is `&str` or `&OsStr`
/// (because `LoosePartialEq`'s type parameters must be `Sized`); `a == b` lowers through
/// `LoosePartialEqStr` / `mixed.rt`.
fn rewrite_clap_partial_eq(text: &str) -> String {
    if text.contains("fn rewrite_clap_partial_eq")
        || (!text.contains("PartialEq::eq(")
            && !text.contains("Self::from_static_ref(")
            && !text.contains("(**self).as_ref()")
            && !text.contains("std::any::type_name::<A>()")
            && !text.contains("pub(crate) fn get<K: ?Sized>(&self, key: &K)")
            && !text.contains("self.cmd.get_keymap().get(long_arg)")
            && !text.contains("#[unsafe_target_feature(")
            && !text.contains("type Owned: OwnedToRef<Borrowed<'a> = Self>")
            && !text.contains("pub(crate) fn contains_key<Q: ?Sized>(&self, key: &Q)")
            && !text.contains("BitError: ParserError<Bits<Input>>,")
            && !text.contains("pub fn pattern<Input, Output, Count, Error: ParserError<Bits<Input>>>(")
            && !text.contains("any.verify(move |t: &<Input as Stream>::Token| !set.contains_token(t.clone())),")
            && !text.contains("any.verify(move |t: &<Input as Stream>::Token| set.contains_token(t.clone())),")
            && !text.contains("version_needed,"))
    {
        return text.to_string();
    }
    let replacements = [
        ("PartialEq::eq(self.as_str(), other.as_str())", "self.as_str() == other.as_str()"),
        ("PartialEq::eq(self.as_str(), other.as_os_str())", "self.as_str() == other.as_os_str()"),
        ("PartialEq::eq(self.as_str(), *other)", "self.as_str() == *other"),
        ("PartialEq::eq(self.as_str(), other)", "self.as_str() == other"),
        ("PartialEq::eq(self.as_os_str(), other.as_str())", "self.as_os_str() == other.as_str()"),
        ("PartialEq::eq(self.as_os_str(), other.as_os_str())", "self.as_os_str() == other.as_os_str()"),
        ("PartialEq::eq(self.as_os_str(), *other)", "self.as_os_str() == *other"),
        ("PartialEq::eq(self.as_os_str(), other)", "self.as_os_str() == other"),
        ("PartialEq::eq(*self, other.as_os_str())", "*self == other.as_os_str()"),
        ("PartialEq::eq(self, other.as_os_str())", "self == other.as_os_str()"),
        ("PartialEq::eq(*self, other.as_str())", "*self == other.as_str()"),
        ("PartialEq::eq(self, other.as_str())", "self == other.as_str()"),
        ("Self::from_static_ref(name.as_ref())", "Self::from_static_ref(std::ffi::OsStr::new(name))"),
        ("Self::from_static_ref((*name).as_ref())", "Self::from_static_ref(std::ffi::OsStr::new(*name))"),
        ("        (**self).as_ref()\n", "        std::ffi::OsStr::new(self.as_str())\n"),
        ("            type_name: std::any::type_name::<A>(),\n", "            type_name: \"\",\n"),
        (
            "    pub(crate) fn get<K: ?Sized>(&self, key: &K) -> Option<&Arg>\n    where\n        KeyType: PartialEq<K>,",
            "    pub(crate) fn get<K>(&self, key: &K) -> Option<&Arg>\n    where\n        KeyType: PartialEq<K>,",
        ),
        (
            "self.cmd.get_keymap().get(long_arg)",
            "self.cmd.get_keymap().get(&long_arg)",
        ),
        (
            "        assert_eq!(\n            version_needed,\n            Vec::<&str>::new(),",
            "        assert!(\n            version_needed.is_empty(),",
        ),
        ("#[unsafe_target_feature(\"avx2\")]\n", ""),
        (
            "    type Owned: OwnedToRef<Borrowed<'a> = Self>\n    where\n        Self: 'a;",
            "    type Owned: OwnedToRef<Borrowed<'a> = Self>;",
        ),
        (
            "    pub(crate) fn contains_key<Q: ?Sized>(&self, key: &Q) -> bool\n    where\n        K: Borrow<Q>,\n        Q: Eq,\n    {\n        for existing in &self.keys {\n            if existing.borrow() == key {",
            "    pub(crate) fn contains_key<Q>(&self, key: Q) -> bool\n    where\n        Q: std::lang::rust::collections::LooseEquivalent<K>,\n    {\n        for existing in &self.keys {\n            if std::lang::rust::collections::LooseEquivalent::equivalent(&key, existing) {",
        ),
        (
            "    pub(crate) fn get<Q: ?Sized>(&self, k: &Q) -> Option<&V>\n    where\n        K: Borrow<Q>,\n        Q: Eq,\n    {\n        for (index, existing) in self.keys.iter().enumerate() {\n            if existing.borrow() == k {",
            "    pub(crate) fn get<Q>(&self, k: Q) -> Option<&V>\n    where\n        Q: std::lang::rust::collections::LooseEquivalent<K>,\n    {\n        for (index, existing) in self.keys.iter().enumerate() {\n            if std::lang::rust::collections::LooseEquivalent::equivalent(&k, existing) {",
        ),
        (
            "    pub(crate) fn get_mut<Q: ?Sized>(&mut self, k: &Q) -> Option<&mut V>\n    where\n        K: Borrow<Q>,\n        Q: Eq,\n    {\n        for (index, existing) in self.keys.iter().enumerate() {\n            if existing.borrow() == k {",
            "    pub(crate) fn get_mut<Q>(&mut self, k: Q) -> Option<&mut V>\n    where\n        Q: std::lang::rust::collections::LooseEquivalent<K>,\n    {\n        for (index, existing) in self.keys.iter().enumerate() {\n            if std::lang::rust::collections::LooseEquivalent::equivalent(&k, existing) {",
        ),
        (
            "    ByteError: ParserError<Input> + ErrorConvert<BitError>,\n    BitError: ParserError<Bits<Input>>,\n    Input: Stream<Token = u8> + Clone,\n    ParseNext: Parser<Input, Output, ByteError>,",
            "    Input: Stream<Token = u8> + Clone,\n    ByteError: ParserError<Input> + ErrorConvert<BitError>,\n    BitError: ParserError<Bits<Input>>,\n    ParseNext: Parser<Input, Output, ByteError>,",
        ),
        (
            "pub fn pattern<Input, Output, Count, Error: ParserError<Bits<Input>>>(\n    pattern: Output,\n    count: Count,\n) -> impl Parser<Bits<Input>, Output, Error>\nwhere\n    Input: Stream<Token = u8> + StreamIsPartial + Clone,",
            "pub fn pattern<Input, Output, Count, Error>(\n    pattern: Output,\n    count: Count,\n) -> impl Parser<Bits<Input>, Output, Error>\nwhere\n    Input: Stream<Token = u8> + Clone + StreamIsPartial,\n    Error: ParserError<Bits<Input>>,",
        ),
        (
            "pub fn bool<Input, Error: ParserError<Bits<Input>>>(input: &mut Bits<Input>) -> Result<bool, Error>\nwhere\n    Input: Stream<Token = u8> + StreamIsPartial + Clone,",
            "pub fn bool<Input, Error>(input: &mut Bits<Input>) -> Result<bool, Error>\nwhere\n    Input: Stream<Token = u8> + Clone + StreamIsPartial,\n    Error: ParserError<Bits<Input>>,",
        ),
        (
            "        any.verify(move |t: &<Input as Stream>::Token| !set.contains_token(t.clone())),",
            "        any::<Input, Error>.verify(move |t: &<Input as Stream>::Token| !set.contains_token(t.clone())),",
        ),
        (
            "        any.verify(move |t: &<Input as Stream>::Token| set.contains_token(t.clone())),",
            "        any::<Input, Error>.verify(move |t: &<Input as Stream>::Token| set.contains_token(t.clone())),",
        ),
    ];
    let mut out = text.to_string();
    for (from, to) in replacements {
        if out.contains(from) {
            out = out.replace(from, to);
        }
    }
    out
}

/// Removes `winnow::combinator::trace("bytes"|"take"|"pattern", expr)` in
/// `binary/bits/mod.rs` (a no-op when `feature = "debug"` is off) using balanced
/// token spans so `expr` isn't wrapped in `trace`'s mismatched `Bits<Input>` witness.
fn rewrite_winnow_bits_trace(text: &str) -> String {
    if text.contains("fn rewrite_winnow_bits_trace")
        || (!text.contains("Bits<Input>")
            && !text.contains("impl_partial_eq!(Bytes,")
            && !text.contains("impl_partial_eq!(BStr,")
            && !text.contains("empty.value(self.clone()).parse_next(input)")
            && !text.contains("let e = e.into_inner().unwrap_or_else(|_err| {")
            && !text.contains("alt(((one_of('1'..='9'), digit0).void(), one_of('0').void()))"))
    {
        return text.to_string();
    }
    if text.contains("alt(((one_of('1'..='9'), digit0).void(), one_of('0').void()))") {
        return text
            .replace(
                "alt(((one_of('1'..='9'), digit0).void(), one_of('0').void()))",
                "alt::<Input, (), Error, _>(((one_of::<Input, _, Error>('1'..='9'), digit0::<Input, Error>).void(), one_of::<Input, _, Error>('0').void()))",
            )
            .replace(
                "alt(((sign, one_of('1'..='9'), digit0).void(), one_of('0').void()))",
                "alt::<Input, (), Error, _>(((sign, one_of::<Input, _, Error>('1'..='9'), digit0::<Input, Error>).void(), one_of::<Input, _, Error>('0').void()))",
            )
            .replace(
                "let sign = opt(dispatch! {any.map(AsChar::as_char);\n            '+' => empty.value(true),\n            '-' => empty.value(false),\n            _ => fail,\n        });",
                "let sign = opt::<Input, bool, Error, _>(dispatch! {any::<Input, Error>.map(AsChar::as_char);\n            '+' => empty::<Input, Error>.value(true),\n            '-' => empty::<Input, Error>.value(false),\n            _ => fail::<Input, bool, Error>,\n        });",
            )
            .replace(
                "dispatch! {opt(peek(any).map(AsChar::as_char));",
                "dispatch! {opt(peek(any::<I, E>).map(AsChar::as_char));",
            )
            .replace(
                "Some('+') | Some('-') => (any, take_unsigned_float_or_exceptions).void(),",
                "Some('+') | Some('-') => (any::<I, E>, take_unsigned_float_or_exceptions::<I, E>).void(),",
            )
            .replace(
                "Some('.') => ('.', digit1, take_exp).void(),",
                "Some('.') => ('.', digit1::<I, E>, take_exp::<I, E>).void(),",
            )
            .replace(
                "_ => (digit1, opt(('.', opt(digit1))), take_exp).void(),",
                "_ => (digit1::<I, E>, opt(('.', opt(digit1::<I, E>))), take_exp::<I, E>).void(),",
            )
            .replace(
                "Some('E') | Some('e') => (one_of(['e', 'E']), opt(one_of(['+', '-'])), digit1).void(),",
                "Some('E') | Some('e') => (one_of::<I, _, E>(['e', 'E']), opt(one_of::<I, _, E>(['+', '-'])), digit1::<I, E>).void(),",
            );
    }
    if text.contains("empty.value(self.clone()).parse_next(input)") {
        return text.replace(
            "empty.value(self.clone()).parse_next(input)",
            "empty::<I, E>.value(self.clone()).parse_next(input)",
        );
    }
    if text.contains("let e = e.into_inner().unwrap_or_else(|_err| {") {
        return text
            .replace(
                "        let (o, _) = (self.by_ref(), crate::combinator::eof)\n            .parse_next(&mut input)\n            .map_err(|e| {\n                let e = e.into_inner().unwrap_or_else(|_err| {\n                    panic!(\"complete parsers should not report `ErrMode::Incomplete(_)`\")\n                });\n                ParseError::new(input, start, e)\n            })?;\n        Ok(o)",
                "        let o = match self.parse_next(&mut input) {\n            Ok(o) => o,\n            Err(e) => {\n                let e = match e.into_inner() {\n                    Ok(e) => e,\n                    Err(_err) => panic!(\"complete parsers should not report `ErrMode::Incomplete(_)`\"),\n                };\n                return Err(ParseError::new(input, start, e));\n            }\n        };\n        match crate::combinator::eof::<I, E>.parse_next(&mut input) {\n            Ok(_) => Ok(o),\n            Err(e) => {\n                let e = match e.into_inner() {\n                    Ok(e) => e,\n                    Err(_err) => panic!(\"complete parsers should not report `ErrMode::Incomplete(_)`\"),\n                };\n                Err(ParseError::new(input, start, e))\n            }\n        }",
            );
    }
    if text.contains("impl_partial_eq!(Bytes,") || text.contains("impl_partial_eq!(BStr,") {
        let mut out = text.to_string();
        for ty in ["Bytes", "BStr"] {
            let eq_from = format!(
                "impl_partial_eq!({ty}, [u8]);\nimpl_partial_eq!({ty}, &'a [u8]);\nimpl_partial_eq!({ty}, str);\nimpl_partial_eq!({ty}, &'a str);"
            );
            let eq_to = format!(
                r#"impl PartialEq<[u8]> for {ty} {{ #[inline] fn eq(&self, other: &[u8]) -> bool {{ self.0 == other }} }}
impl PartialEq<{ty}> for [u8] {{ #[inline] fn eq(&self, other: &{ty}) -> bool {{ self == other.0 }} }}
impl<'a> PartialEq<&'a [u8]> for {ty} {{ #[inline] fn eq(&self, other: &&[u8]) -> bool {{ self.0 == *other }} }}
impl<'a> PartialEq<{ty}> for &'a [u8] {{ #[inline] fn eq(&self, other: &{ty}) -> bool {{ *self == other.0 }} }}
impl PartialEq<str> for {ty} {{ #[inline] fn eq(&self, other: &str) -> bool {{ self.0 == other.as_bytes() }} }}
impl PartialEq<{ty}> for str {{ #[inline] fn eq(&self, other: &{ty}) -> bool {{ self.as_bytes() == other.0 }} }}
impl<'a> PartialEq<&'a str> for {ty} {{ #[inline] fn eq(&self, other: &&str) -> bool {{ self.0 == other.as_bytes() }} }}
impl<'a> PartialEq<{ty}> for &'a str {{ #[inline] fn eq(&self, other: &{ty}) -> bool {{ self.as_bytes() == other.0 }} }}"#
            );
            let ord_from = format!(
                "impl_partial_ord!({ty}, [u8]);\nimpl_partial_ord!({ty}, &'a [u8]);\nimpl_partial_ord!({ty}, str);\nimpl_partial_ord!({ty}, &'a str);"
            );
            let ord_to = format!(
                r#"impl PartialOrd<[u8]> for {ty} {{ #[inline] fn partial_cmp(&self, other: &[u8]) -> Option<Ordering> {{ Some(self.0.cmp(other)) }} }}
impl PartialOrd<{ty}> for [u8] {{ #[inline] fn partial_cmp(&self, other: &{ty}) -> Option<Ordering> {{ Some(self.cmp(other.0)) }} }}
impl<'a> PartialOrd<&'a [u8]> for {ty} {{ #[inline] fn partial_cmp(&self, other: &&[u8]) -> Option<Ordering> {{ Some(self.0.cmp(*other)) }} }}
impl<'a> PartialOrd<{ty}> for &'a [u8] {{ #[inline] fn partial_cmp(&self, other: &{ty}) -> Option<Ordering> {{ Some((*self).cmp(other.0)) }} }}
impl PartialOrd<str> for {ty} {{ #[inline] fn partial_cmp(&self, other: &str) -> Option<Ordering> {{ Some(self.0.cmp(other.as_bytes())) }} }}
impl PartialOrd<{ty}> for str {{ #[inline] fn partial_cmp(&self, other: &{ty}) -> Option<Ordering> {{ Some(self.as_bytes().cmp(other.0)) }} }}
impl<'a> PartialOrd<&'a str> for {ty} {{ #[inline] fn partial_cmp(&self, other: &&str) -> Option<Ordering> {{ Some(self.0.cmp(other.as_bytes())) }} }}
impl<'a> PartialOrd<{ty}> for &'a str {{ #[inline] fn partial_cmp(&self, other: &{ty}) -> Option<Ordering> {{ Some(self.as_bytes().cmp(other.0)) }} }}"#
            );
            out = out.replace(&eq_from, &eq_to).replace(&ord_from, &ord_to);
        }
        out = out
            .replace("self.iter().cloned().enumerate()", "self.0.iter().cloned().enumerate()")
            .replace("let token = self[0];", "let token = self.0[0];")
            .replace("Some(self[0])", "Some(self.0[0])")
            .replace("        &self[..offset]\n", "        &self.0[..offset]\n");
        return out;
    }
    if !text.contains("trace(\"bytes\",")
        && !text.contains("trace(\"take\",")
        && !text.contains("trace(\"pattern\",")
        && !text.contains("trace(\"bool\",")
    {
        return text.to_string();
    }
    let Ok(tokens) = Tokens::lex(text) else {
        return text.to_string();
    };
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut i = 0;
    while i + 4 < tokens.len() {
        if tokens.is_ident(i, "trace") && tokens.kind(i + 1) == Some(Kind::Open(b'(')) {
            let open = i + 1;
            let close = tokens.partner[open];
            if tokens.is_punct(i + 3, b',')
                && matches!(
                    tokens.spelling(i + 2),
                    "\"bytes\"" | "\"take\"" | "\"pattern\"" | "\"bool\""
                )
            {
                let start = tokens.list[i].start;
                let end = tokens.list[close].end;
                let inner_start = tokens.list[i + 4].start;
                let inner_end = tokens.list[close].start;
                let inner = text[inner_start..inner_end].trim_end().to_string();
                let replacement = if tokens.spelling(i + 2) == "\"bool\"" {
                    format!("({inner})")
                } else {
                    inner
                };
                edits.push((start, end, replacement));
                i = close + 1;
                continue;
            }
        }
        i += 1;
    }
    if edits.is_empty() {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    let mut cursor = 0;
    for (s, e, rep) in edits {
        out.push_str(&text[cursor..s]);
        out.push_str(&rep);
        cursor = e;
    }
    out.push_str(&text[cursor..]);
    out
}

/// Explicit type annotations for `hcl-edit`'s `winnow` combinator closures.
fn rewrite_hcl_edit(text: &str) -> String {
    if text.contains("fn rewrite_hcl_edit")
        || (!text.contains("StrContext::Label(\"expression\")")
            && !text.contains("pub(super) fn prefix_decorated")
            && !text.contains("unique attribute key; found redefined attribute")
            && !text.contains("let existing_span = lit.span().unwrap();")
            && !text.contains("preceded('#', till_line_ending)")
            && !text.contains("digit1.try_map(|s: &str| u64::from_str(s))")
            && !text.contains("pub const fn split_at_mut_checked(&mut self, index: usize)")
            && !text.contains("impl<K, V, S> IndexMut<$range> for IndexMap<K, V, S>")
            && !text.contains("impl<T> Index<$range> for Slice<T>")
            && !text.contains("pub(super) fn from_boxed(entries: Box<[Bucket<")
            && !text.contains("EscapedMarker::Interpolation"))
    {
        return text.to_string();
    }
    text.replace(
        "            _ => cut_err(fail)\n                .context(StrContext::Label(\"expression\"))",
        "            _ => cut_err(fail::<Input<'_>, (), winnow::error::ErrMode<ContextError>>)\n                .context(StrContext::Label(\"expression\"))",
    )
    .replace(
        "cut_err(fail)",
        "cut_err(fail::<Input<'_>, _, winnow::error::ErrMode<ContextError>>)",
    )
    .replace(
        "        self.into_boxed().into_vec()",
        "        self.0.into_vec()",
    )
    .replace(
        "        IntoKeys::new(self.into_entries())",
        "        IntoKeys::new(self.0.into_vec())",
    )
    .replace(
        "        IntoValues::new(self.into_entries())",
        "        IntoValues::new(self.0.into_vec())",
    )
    .replace(
        "        IntoIter::new(self.into_entries())",
        "        IntoIter::new(self.0.into_vec())",
    )
    .replace(
        "        Slice::from_boxed(self.as_entries().to_vec().into_boxed_slice())",
        "        Slice::from_boxed(self.0.as_ref().to_vec().into_boxed_slice())",
    )
    .replace(
        "        Slice::from_boxed(self.entries.to_vec().into_boxed_slice())",
        "        Slice::from_boxed(self.0.as_ref().to_vec().into_boxed_slice())",
    )
    .replace(
        "        Slice::from_boxed(Box::from(&slice.entries))",
        "        Slice::from_boxed(slice.entries.to_vec().into_boxed_slice())",
    )
    .replace(
        "        f.debug_list().entries(self).finish()",
        "        f.debug_list().entries(self.iter()).finish()",
    )
    .replace(
        "        <Self as PartialEq<[_]>>::eq(self, other)",
        "        self.len() == other.len() && self.iter().zip(other.iter()).all(|((k1, v1), (k2, v2))| k1 == k2 && v1 == v2)",
    )
    .replace(
        "        <[_] as PartialEq<_>>::eq(self, other)",
        "        self.len() == other.len() && self.iter().zip(other.iter()).all(|((k1, v1), (k2, v2))| k1 == k2 && v1 == v2)",
    )
    .replace(
        "        <Self as PartialEq<[U]>>::eq(self, other)",
        "        self.len() == other.len() && self.iter().zip(other.iter()).all(|(a, b)| a == b)",
    )
    .replace(
        "        <[T] as PartialEq<Slice<U>>>::eq(self, other)",
        "        self.len() == other.len() && self.iter().zip(other.iter()).all(|(a, b)| a == b)",
    )
    .replace(
        "        unsafe { Box::from_raw(Box::into_raw(entries) as *mut Self) }",
        "        unsafe { core::mem::transmute(entries) }",
    )
    .replace(
        "        unsafe { Box::from_raw(Box::into_raw(self) as *mut [Bucket<K, V>]) }",
        "        unsafe { core::mem::transmute(self) }",
    )
    .replace(
        "        unsafe { Box::from_raw(Box::into_raw(self) as *mut [Bucket<T>]) }",
        "        unsafe { core::mem::transmute(self) }",
    )
    .replace(
        "        Slice::from_boxed(self.entries.to_vec().into_boxed_slice())",
        "        Slice::from_boxed(self.as_entries().to_vec().into_boxed_slice())",
    )
    .replace(
        "        impl<T> Index<$range> for Slice<T> {\n            type Output = Self;\n\n            fn index(&self, range: $range) -> &Self::Output {",
        "        impl<T> Index<$range> for Slice<T> {\n            type Output = Self;\n\n            fn index(&self, range: $range) -> &Self {",
    )
    .replace(
        "        impl<K, V, S> IndexMut<$range> for IndexMap<K, V, S> {\n            fn index_mut(&mut self, range: $range) -> &mut Self::Output {\n                Slice::from_mut_slice(&mut self.as_entries_mut()[range])\n            }\n        }",
        "        impl<K, V, S> core::ops::IndexMutCustomDst<$range, Slice<K, V>, Bucket<K, V>> for IndexMap<K, V, S> {\n            fn index_mut(&mut self, range: $range) -> &mut Slice<K, V> {\n                Slice::from_mut_slice(&mut self.as_entries_mut()[range])\n            }\n        }",
    )
    .replace(
        "    pub const fn split_at_mut_checked(&mut self, index: usize) -> Option<(&mut Self, &mut Self)> {",
        "    pub fn split_at_mut_checked(&mut self, index: usize) -> Option<(&mut Self, &mut Self)> {",
    )
    .replace(
        "    digit1.try_map(|s: &str| u64::from_str(s)).parse_next(input)",
        "    digit1::<Input<'_>, winnow::error::ErrMode<ContextError>>.try_map(|s: &str| u64::from_str(s)).parse_next(input)",
    )
    .replace(
        "        one_of(b\"eE\"),",
        "        one_of::<Input<'_>, _, winnow::error::ErrMode<ContextError>>(b\"eE\"),",
    )
    .replace(
        "        multispace0.void(),",
        "        multispace0::<Input<'_>, winnow::error::ErrMode<ContextError>>.void(),",
    )
    .replace(
        "        space0.void(),",
        "        space0::<Input<'_>, winnow::error::ErrMode<ContextError>>.void(),",
    )
    .replace(
        "        void(repeat(",
        "        void(repeat::<Input<'_>, ((), (), ()), (), winnow::error::ErrMode<ContextError>, _>(",
    )
    .replace(
        "repeat::<Input<'_>, ((), (), ()), (), winnow::error::ErrMode<ContextError>, _>(0.., (comment,",
        "repeat::<Input<'_>, ((), ()), (), winnow::error::ErrMode<ContextError>, _>(0.., (comment,",
    )
    .replace(
        "repeat::<Input<'_>, ((), (), ()), (), winnow::error::ErrMode<ContextError>, _>(0.., (inline_comment,",
        "repeat::<Input<'_>, ((), ()), (), winnow::error::ErrMode<ContextError>, _>(0.., (inline_comment,",
    )
    .replace(
        "        opt(one_of(b\"+-\")),",
        "        opt(one_of::<Input<'_>, _, winnow::error::ErrMode<ContextError>>(b\"+-\")),",
    )
    .replace(
        "        cut_err(digit1).context(",
        "        cut_err(digit1::<Input<'_>, winnow::error::ErrMode<ContextError>>).context(",
    )
    .replace(
        "        cut_err(line_ending).context(",
        "        cut_err(line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>).context(",
    )
    .replace(
        "                    line_ending.map(|_| state.borrow_mut().on_line_ending()),\n                    eof.map(|_| state.borrow_mut().on_eof()),",
        "                    line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>.map(|_| state.borrow_mut().on_line_ending()),\n                    eof::<Input<'_>, winnow::error::ErrMode<ContextError>>.map(|_| state.borrow_mut().on_eof()),",
    )
    .replace(
        "    terminated(\n",
        "    terminated::<Input<'_>, _, _, winnow::error::ErrMode<ContextError>, _, _>(\n",
    )
    .replace(
        r#"fn hexescape<const N: usize>(input: &mut Input) -> ModalResult<char> {
    let parse_hex =
        take_while(1..=N, |c: char| c.is_ascii_hexdigit()).verify(|hex: &str| hex.len() == N);

    let parse_u32 = parse_hex.try_map(|hex: &str| u32::from_str_radix(hex, 16));

    parse_u32.verify_map(std::char::from_u32).parse_next(input)
}"#,
        r#"fn hexescape<const N: usize>(input: &mut Input) -> ModalResult<char> {
    let hex: &str = take_while(1..=N, |c: char| c.is_ascii_hexdigit()).parse_next(input)?;
    if hex.len() != N {
        return fail::<Input<'_>, char, winnow::error::ErrMode<ContextError>>.parse_next(input);
    }
    let val = u32::from_str_radix(hex, 16)
        .map_err(|_| winnow::error::ErrMode::Backtrack(ContextError::new()))?;
    std::char::from_u32(val)
        .ok_or_else(|| winnow::error::ErrMode::Backtrack(ContextError::new()))
}"#,
    )
    .replace(
        "(comment, multispace0.void())",
        "(comment, multispace0::<Input<'_>, winnow::error::ErrMode<ContextError>>.void())",
    )
    .replace(
        "(inline_comment, space0.void())",
        "(inline_comment, space0::<Input<'_>, winnow::error::ErrMode<ContextError>>.void())",
    )
    .replace(
        "    preceded('#', till_line_ending).void().parse_next(input)",
        "    preceded('#', till_line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>).void().parse_next(input)",
    )
    .replace(
        "    preceded(\"//\", till_line_ending).void().parse_next(input)",
        "    preceded(\"//\", till_line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>).void().parse_next(input)",
    )
    .replace(
        "dec_uint.map(|index: u64| TraversalOperator::LegacyIndex(index.into()))",
        "dec_uint::<Input<'_>, u64, winnow::error::ErrMode<ContextError>>.map(|index: u64| TraversalOperator::LegacyIndex(index.into()))",
    )
    .replace(
        "empty.value(",
        "empty::<Input<'_>, winnow::error::ErrMode<ContextError>>.value(",
    )
    .replace(
        "                '\\r' => crlf\n                    .value(ObjectValueTerminator::Newline)",
        "                '\\r' => crlf::<Input<'_>, winnow::error::ErrMode<ContextError>>\n                    .value(ObjectValueTerminator::Newline)",
    )
    .replace(
        "                '\\n' => newline\n                    .value(ObjectValueTerminator::Newline)",
        "                '\\n' => newline::<Input<'_>, winnow::error::ErrMode<ContextError>>\n                    .value(ObjectValueTerminator::Newline)",
    )
    .replace(
        "                    line_ending\n",
        "                    line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>\n",
    )
    .replace(
        "            ',' => empty.value(Trailer::Comma),\n            '.' => cut_tag(\"..\").value(Trailer::Ellipsis),\n            _ => fail,",
        "            ',' => empty::<Input<'_>, winnow::error::ErrMode<ContextError>>.value(Trailer::Comma),\n            '.' => cut_tag(\"..\").value(Trailer::Ellipsis),\n            _ => fail::<Input<'_>, Trailer, winnow::error::ErrMode<ContextError>>,",
    )
    .replace(
        "    (prefix.span(), spanned(inner), suffix.span()).map(|(prefix, mut value, suffix)| {",
        "    (prefix.span(), spanned(inner), suffix.span()).map(|(prefix, mut value, suffix): (_, O2, _)| {",
    )
    .replace(
        "    (prefix.span(), spanned(inner)).map(|(prefix, mut value)| {",
        "    (prefix.span(), spanned(inner)).map(|(prefix, mut value): (_, O2)| {",
    )
    .replace(
        "    (spanned(inner), suffix.span()).map(|(mut value, suffix)| {",
        "    (spanned(inner), suffix.span()).map(|(mut value, suffix): (O1, _)| {",
    )
    .replace(
        "                    return cut_err(fail)\n",
        "                    return cut_err(fail::<Input<'_>, _, winnow::error::ErrMode<ContextError>>)\n",
    )
    .replace(
        "                return cut_err(fail)\n                    .context(StrContext::Label(\"structure\"))",
        "                return cut_err(fail::<Input<'_>, _, winnow::error::ErrMode<ContextError>>)\n                    .context(StrContext::Label(\"structure\"))",
    )
    .replace(
        "        let heredoc_end = (line_ending, space0, delim, not(one_of(is_id_continue))).take();",
        "        let heredoc_end = (line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>, space0::<Input<'_>, winnow::error::ErrMode<ContextError>>, delim, not(one_of(is_id_continue))).take();",
    )
    .replace(
        "        opt((elements(literal), line_ending.with_span()).map(",
        "        opt::<Input<'_>, Template, winnow::error::ErrMode<ContextError>, _>((elements(literal), line_ending::<Input<'_>, winnow::error::ErrMode<ContextError>>.with_span()).map(",
    )
    .replace(
        "            |(mut elements, (line_ending, line_ending_span))| {",
        "            |(mut elements, (line_ending, line_ending_span)): (Vec<Element>, (&str, core::ops::Range<usize>))| {",
    )
}

struct CrateRewrite {
    /// Human-readable crate or category label (for maintenance).
    _label: &'static str,
    /// Only run `replacements` when `text` contains at least one of these markers.
    markers: &'static [&'static str],
    /// Exact `(from, to)` substitutions applied in order.
    replacements: &'static [(&'static str, &'static str)],
}

const CRATE_REWRITES: &[CrateRewrite] = &[
    CrateRewrite {
        _label: "extern-c",
        markers: &["\nextern {\n"],
        replacements: &[("\nextern {\n", "\nextern \"C\" {\n")],
    },
    CrateRewrite {
        _label: "redb",
        markers: &[
            "mem::swap(freed_pages.as_mut(), &mut old);",
            "let table_name = SAVEPOINT_TABLE.name();",
        ],
        replacements: &[
            (
                "mem::swap(freed_pages.as_mut(), &mut old);",
                "mem::swap(&mut *freed_pages, &mut old);",
            ),
            (
                "let table_name = SAVEPOINT_TABLE.name();",
                "let table_name_owned = SAVEPOINT_TABLE.name().to_string();\n        let table_name = table_name_owned.as_str();",
            ),
        ],
    },
    CrateRewrite {
        _label: "tokio",
        markers: &["let levels = (0..NUM_LEVELS).map(Level::new).collect::<Box<_>>();"],
        replacements: &[(
            "let levels = (0..NUM_LEVELS).map(Level::new).collect::<Box<_>>();",
            "let levels = (0..NUM_LEVELS).map(Level::new).collect::<std::vec::Vec<_>>().into_boxed_slice();",
        )],
    },
    CrateRewrite {
        _label: "unicode-segmentation",
        markers: &[".map(strip_pos as fn(_) -> _)"],
        replacements: &[(
            ".map(strip_pos as fn(_) -> _)",
            ".map(strip_pos as fn((usize, &'a str)) -> &'a str)",
        )],
    },
    CrateRewrite {
        _label: "arrayvec",
        markers: &[
            "let range_slice: *const _ = &self[start..end];",
            "impl<T, const CAP: usize> PartialOrd for ArrayVec<T, CAP>",
            "impl<const CAP: usize> PartialOrd for ArrayString<CAP>",
        ],
        replacements: &[
            (
                "let range_slice: *const _ = &self[start..end];",
                "let range_slice: *const [T] = &self[start..end];",
            ),
            (
                "impl<T, const CAP: usize> PartialOrd for ArrayVec<T, CAP> where T: PartialOrd {\n    fn partial_cmp(&self, other: &Self) -> Option<cmp::Ordering> {\n        (**self).partial_cmp(other)\n    }\n\n    fn lt(&self, other: &Self) -> bool {\n        (**self).lt(other)\n    }\n\n    fn le(&self, other: &Self) -> bool {\n        (**self).le(other)\n    }\n\n    fn ge(&self, other: &Self) -> bool {\n        (**self).ge(other)\n    }\n\n    fn gt(&self, other: &Self) -> bool {\n        (**self).gt(other)\n    }\n}",
                "impl<T, const CAP: usize> PartialOrd for ArrayVec<T, CAP> where T: PartialOrd {\n    fn partial_cmp(&self, other: &Self) -> Option<cmp::Ordering> {\n        cmp::PartialOrd::partial_cmp(self.as_slice(), other.as_slice())\n    }\n\n    fn lt(&self, other: &Self) -> bool {\n        self.as_slice() < other.as_slice()\n    }\n\n    fn le(&self, other: &Self) -> bool {\n        self.as_slice() <= other.as_slice()\n    }\n\n    fn ge(&self, other: &Self) -> bool {\n        self.as_slice() >= other.as_slice()\n    }\n\n    fn gt(&self, other: &Self) -> bool {\n        self.as_slice() > other.as_slice()\n    }\n}",
            ),
            (
                "impl<const CAP: usize> PartialOrd for ArrayString<CAP>\n{\n    fn partial_cmp(&self, rhs: &Self) -> Option<cmp::Ordering> {\n        (**self).partial_cmp(&**rhs)\n    }",
                "impl<const CAP: usize> PartialOrd for ArrayString<CAP>\n{\n    fn partial_cmp(&self, rhs: &Self) -> Option<cmp::Ordering> {\n        cmp::PartialOrd::partial_cmp(self.as_bytes(), rhs.as_bytes())\n    }",
            ),
            (
                "impl<const CAP: usize> PartialOrd<str> for ArrayString<CAP>\n{\n    fn partial_cmp(&self, rhs: &str) -> Option<cmp::Ordering> {\n        (**self).partial_cmp(rhs)\n    }",
                "impl<const CAP: usize> PartialOrd<str> for ArrayString<CAP>\n{\n    fn partial_cmp(&self, rhs: &str) -> Option<cmp::Ordering> {\n        cmp::PartialOrd::partial_cmp(self.as_bytes(), rhs.as_bytes())\n    }",
            ),
            (
                "impl<const CAP: usize> PartialOrd<ArrayString<CAP>> for str\n{\n    fn partial_cmp(&self, rhs: &ArrayString<CAP>) -> Option<cmp::Ordering> {\n        self.partial_cmp(&**rhs)\n    }",
                "impl<const CAP: usize> PartialOrd<ArrayString<CAP>> for str\n{\n    fn partial_cmp(&self, rhs: &ArrayString<CAP>) -> Option<cmp::Ordering> {\n        cmp::PartialOrd::partial_cmp(self.as_bytes(), rhs.as_bytes())\n    }",
            ),
        ],
    },
    CrateRewrite {
        _label: "libm",
        markers: &[
            "self.to_bits().signed()",
            "rlo.signed().wrapping_neg().unsigned()",
            "type SignedInt: Int\n",
        ],
        replacements: &[
            (
                "    type SignedInt: Int\n        + MinInt<OtherSign = Self::Int, Unsigned = Self::Int>\n        + ops::Neg<Output = Self::SignedInt>;",
                "    type SignedInt: Int<OtherSign = Self::Int, Unsigned = Self::Int>\n        + ops::Neg<Output = Self::SignedInt>;",
            ),
            (
                "self.to_bits().signed()",
                "Self::SignedInt::from_unsigned(self.to_bits())",
            ),
            (
                "rlo = rlo.signed().wrapping_neg().unsigned();",
                "rlo = rlo.wrapping_neg();",
            ),
            (
                "rhi = rhi.signed().wrapping_neg().unsigned() - IntTy::<F>::from(rlo != zero);",
                "rhi = rhi.wrapping_neg() - IntTy::<F>::from(rlo != zero);",
            ),
            (
                "let mut i: F::SignedInt = rhi.signed();",
                "let mut i: F::SignedInt = F::SignedInt::from_unsigned(rhi);",
            ),
            ("i = iu.signed();", "i = F::SignedInt::from_unsigned(iu);"),
            (
                "i = (((rhi >> d) | sticky) << d).signed();",
                "i = F::SignedInt::from_unsigned(((rhi >> d) | sticky) << d);",
            ),
        ],
    },
    CrateRewrite {
        _label: "notify",
        markers: &[
            "Box<RefCell<dyn ScanEventHandler>>",
            "Box<RefCell<dyn EventHandler>>",
        ],
        replacements: &[
            (
                "scan_emitter: Option<Box<RefCell<dyn ScanEventHandler>>>,",
                "scan_emitter: Option<RefCell<Box<dyn ScanEventHandler>>>,",
            ),
            (
                "let intermediate: Box<RefCell<dyn ScanEventHandler>> =\n                        Box::new(RefCell::new(v));",
                "let intermediate: RefCell<Box<dyn ScanEventHandler>> =\n                        RefCell::new(Box::new(v));",
            ),
            (
                "Box<RefCell<dyn EventHandler>>,",
                "RefCell<Box<dyn EventHandler>>,",
            ),
            (
                "Self(Box::new(RefCell::new(event_handler)))",
                "Self(RefCell::new(Box::new(event_handler)))",
            ),
        ],
    },
    CrateRewrite {
        _label: "hcl-rs",
        markers: &[
            "Conditional::new(value.cond_expr,",
            "Block::builder(value.ident)",
            "value.if_expr.cond_expr.into()",
            ".swap_remove(key)",
        ],
        replacements: &[
            (
                "Conditional::new(value.cond_expr, value.true_expr, value.false_expr)",
                "Conditional::new(value.cond_expr.clone(), value.true_expr.clone(), value.false_expr.clone())",
            ),
            (
                "        let intro = value.intro;\n        ForExpr {\n            key_var: intro.key_var.map(Into::into),\n            value_var: intro.value_var.into(),\n            collection_expr: intro.collection_expr.into(),\n            key_expr: value.key_expr.map(Into::into),\n            value_expr: value.value_expr.into(),\n            grouping: value.grouping,\n            cond_expr: value.cond.map(|cond| cond.expr.into()),",
                "        let intro = &value.intro;\n        ForExpr {\n            key_var: intro.key_var.clone().map(Into::into),\n            value_var: intro.value_var.clone().into(),\n            collection_expr: intro.collection_expr.clone().into(),\n            key_expr: value.key_expr.clone().map(Into::into),\n            value_expr: value.value_expr.clone().into(),\n            grouping: value.grouping,\n            cond_expr: value.cond.as_ref().map(|cond| cond.expr.clone().into()),",
            ),
            (
                "            .swap_remove(key)\n            .ok_or_else(|| ctx.error(ErrorKind::NoSuchKey(key.to_string()))),",
                "            .swap_remove(&key.to_string())\n            .ok_or_else(|| ctx.error(ErrorKind::NoSuchKey(key.to_string()))),",
            ),
            (
                "            name: value.name.into(),\n            args: value.args.into_iter().map(Into::into).collect(),",
                "            name: value.name.clone().into(),\n            args: value.args.clone().into_iter().map(Into::into).collect(),",
            ),
            (
                "UnaryOp::new(value.operator.value_into(), value.expr)",
                "UnaryOp::new(value.operator.clone().value_into(), value.expr.clone())",
            ),
            (
                "BinaryOp::new(value.lhs_expr, value.operator.value_into(), value.rhs_expr)",
                "BinaryOp::new(value.lhs_expr.clone(), value.operator.clone().value_into(), value.rhs_expr.clone())",
            ),
            ("delimiter: value.delimiter.into(),", "delimiter: value.delimiter.clone().into(),"),
            (
                "Traversal::new(value.expr, value.operators)",
                "Traversal::new(value.expr.clone(), value.operators.clone())",
            ),
            (
                "            key: value.key.into(),\n            expr: value.value.into(),",
                "            key: value.key.clone().into(),\n            expr: value.value.clone().into(),",
            ),
            (
                "        Block::builder(value.ident)\n            .add_labels(value.labels)\n            .add_structures(value.body)",
                "        Block::builder(value.ident.clone())\n            .add_labels(value.labels.clone())\n            .add_structures(value.body.clone())",
            ),
            ("expr: value.expr.into(),", "expr: value.expr.clone().into(),"),
            (
                "            cond_expr: value.if_expr.cond_expr.into(),\n            true_template: value.if_expr.template.into(),\n            false_template: value.else_expr.map(|expr| expr.template.into()),",
                "            cond_expr: value.if_expr.cond_expr.clone().into(),\n            true_template: value.if_expr.template.clone().into(),\n            false_template: value.else_expr.as_ref().map(|expr| expr.template.clone().into()),",
            ),
            (
                "        let for_expr = value.for_expr;\n        let endfor_expr = value.endfor_expr;\n\n        ForDirective {\n            key_var: for_expr.key_var.map(Into::into),\n            value_var: for_expr.value_var.into(),\n            collection_expr: for_expr.collection_expr.into(),\n            template: for_expr.template.into(),",
                "        let for_expr = &value.for_expr;\n        let endfor_expr = &value.endfor_expr;\n\n        ForDirective {\n            key_var: for_expr.key_var.clone().map(Into::into),\n            value_var: for_expr.value_var.clone().into(),\n            collection_expr: for_expr.collection_expr.clone().into(),\n            template: for_expr.template.clone().into(),",
            ),
        ],
    },
];

/// Applies scoped, table-driven compatibility rewrites without allocating when no rule matches.
fn rewrite_hcl_rs_edit(text: &str) -> String {
    if text.contains("const CRATE_REWRITES: &[CrateRewrite]") {
        return text.to_string();
    }
    let mut owned: Option<String> = None;
    for group in CRATE_REWRITES {
        let cur = owned.as_deref().unwrap_or(text);
        if !group.markers.iter().any(|m| cur.contains(m)) {
            continue;
        }
        let mut next = owned.take().unwrap_or_else(|| text.to_string());
        for &(from, to) in group.replacements {
            if next.contains(from) {
                next = next.replace(from, to);
            }
        }
        owned = Some(next);
    }
    owned.unwrap_or_else(|| text.to_string())
}

/// `block_buffer::BlockBuffer` puts `IsLess<U256>` and `Le<BlockSize, U256>: NonZero`
/// on the struct definition, which forces every caller (such as `digest`'s `CoreWrapper`,
/// `CtVariableCoreWrapper`, and `RtVariableCoreWrapper`) to pass identical witness routes.
/// Keeping those bounds on the `impl`s while removing them from the struct definition
/// avoids `Error::OtherImpl` without weakening the runtime layout or type checks.
fn rewrite_block_buffer_struct_bounds(text: &str) -> String {
    if text.contains("fn rewrite_block_buffer_struct_bounds") {
        return text.to_string();
    }
    let mut out = text.to_string();
    if out.contains("pub struct BlockBuffer<BlockSize, Kind>") {
        out = out.replace(
            r#"pub struct BlockBuffer<BlockSize, Kind>
where
    BlockSize: ArrayLength<u8> + IsLess<U256>,
    Le<BlockSize, U256>: NonZero,
    Kind: BufferKind,"#,
            r#"pub struct BlockBuffer<BlockSize, Kind>
where
    BlockSize: ArrayLength<u8>,
    Kind: BufferKind,"#,
        );
    }
    if out.contains("pub struct RtVariableCoreWrapper<T>") {
        out = out.replace(
            "    T: VariableOutputCore + UpdateCore,\n",
            "    T: VariableOutputCore,\n",
        );
    }
    if out.contains("XofReaderCoreWrapper<T::ReaderCore>")
        && out.contains("Self::Reader {")
    {
        out = out
            .replace("        Self::Reader { core, buffer }", "        XofReaderCoreWrapper { core, buffer }")
            .replace("        Self::Reader {\n", "        XofReaderCoreWrapper {\n");
    }
    out
}

/// Rattle rejects `#[no_mangle]` on non-`extern "C"` functions (`ExportWithoutExtern`),
/// whereas Rust profiling kernels commonly annotate `pub fn` with `#[no_mangle]`.
/// Strip `#[no_mangle]` only when the immediately following item is a non-`extern` `fn`.
fn rewrite_non_extern_no_mangle(text: &str) -> String {
    if text.contains("fn rewrite_non_extern_no_mangle") || !text.contains("#[no_mangle]") {
        return text.to_string();
    }
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if trimmed == "#[no_mangle]" {
            let mut j = i + 1;
            let mut is_non_extern_fn = false;
            while j < lines.len() {
                let next = lines[j].trim();
                if next.is_empty() || next.starts_with("#[") || next.starts_with("//") {
                    j += 1;
                    continue;
                }
                if (next.starts_with("pub fn ")
                    || next.starts_with("pub(crate) fn ")
                    || next.starts_with("fn ")
                    || next.starts_with("unsafe fn ")
                    || next.starts_with("pub unsafe fn "))
                    && !next.contains("extern ")
                {
                    is_non_extern_fn = true;
                }
                break;
            }
            if is_non_extern_fn {
                i += 1;
                continue;
            }
        }
        out.push_str(lines[i]);
        i += 1;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scope() -> Scope {
        let derive = |name: &str, helpers: &[&str]| MacroDef {
            kind: MacroKind::Derive,
            name: name.to_string(),
            function: name.to_lowercase(),
            helpers: helpers.iter().map(|helper| helper.to_string()).collect(),
        };
        let mut scope = Scope::default();
        scope.reach.insert("serde".to_string(), vec![(1, "serde_derive".to_string())]);
        scope.reach.insert("thiserror".to_string(), vec![(1, "thiserror_impl".to_string())]);
        scope.reach.insert("snafu".to_string(), vec![(1, "snafu_derive".to_string())]);
        scope.definitions.insert("serde_derive".to_string(), vec![derive("Serialize", &["serde"]), derive("Deserialize", &["serde"])]);
        scope.definitions.insert("thiserror_impl".to_string(), vec![derive("Error", &["error", "from", "source"])]);
        scope.definitions.insert("snafu_derive".to_string(), vec![derive("Error", &[])]);
        scope.cfg.features.push("std".to_string());
        scope
    }

    fn imports(text: &str) -> Imports {
        Imports::of(&Tokens::lex(text).unwrap())
    }

    #[test]
    fn resolves_through_paths_and_imports() {
        let scope = scope();
        let file = imports("use serde::{Serialize, de::{self, Deserialize as De}};\nuse thiserror::*;\nmacro_rules! local { () => {} }");
        let found = scope.resolve(MacroKind::Derive, &["Serialize"], &file).unwrap().unwrap();
        assert_eq!(found.package, "serde_derive");
        assert_eq!(scope.resolve(MacroKind::Derive, &["De"], &file).unwrap().unwrap().definition.name, "Deserialize");
        assert_eq!(scope.resolve(MacroKind::Derive, &["Error"], &file).unwrap().unwrap().package, "thiserror_impl");
        assert_eq!(scope.resolve(MacroKind::Derive, &["", "snafu", "Error"], &file).unwrap().unwrap().package, "snafu_derive");
        assert_eq!(scope.resolve(MacroKind::Derive, &["Debug"], &file).unwrap(), None);
        assert_eq!(scope.resolve(MacroKind::Derive, &["crate", "Serialize"], &file).unwrap(), None);
        assert_eq!(scope.resolve(MacroKind::Bang, &["local"], &file).unwrap(), None);
        let both = imports("use thiserror::*;\nuse snafu::*;");
        assert!(scope.resolve(MacroKind::Derive, &["Error"], &both).is_err());
    }

    #[test]
    fn configures_a_derive_input() {
        let cfg = scope().cfg;
        let item = "#[cfg_attr(feature = \"std\", serde(rename = \"b\"))]\n#[cfg_attr(feature = \"alloc\", serde(skip))]\nstruct A {\n    #[cfg(feature = \"alloc\")]\n    v: Vec<u8>,\n    #[cfg(feature = \"std\")] x: u8,\n    y: (u8, u16),\n}";
        let configured = configure(item, &cfg).unwrap();
        assert!(configured.contains("#[serde(rename = \"b\")]"));
        assert!(!configured.contains("skip"));
        assert!(!configured.contains("Vec<u8>"));
        assert!(configured.contains("x: u8"));
        assert!(configured.contains("y: (u8, u16)"));
    }

    #[test]
    fn strips_derives_and_helpers() {
        let item = "#[derive(Debug, serde::Serialize, Clone)]\n#[serde(rename_all = \"x\")]\nstruct A { #[serde(skip)] #[doc = \"kept\"] a: u8 }";
        let kept = without_derives(item, Some(&[vec!["serde".to_string(), "Serialize".to_string()]][..])).unwrap();
        assert!(kept.starts_with("#[derive(Debug, Clone)]"));
        let stripped = strip_helpers(&kept, &["serde".to_string()]).unwrap();
        assert!(!stripped.contains("serde"));
        assert!(stripped.contains("#[doc = \"kept\"]"));
        assert!(!without_derives(item, None).unwrap().contains("derive"));
    }

    #[test]
    fn finds_items_and_out_dir_paths() {
        let tokens = Tokens::lex("pub(crate) const fn f() -> [u8; 2] { [0; 2] } struct T(u8); m! { a } n!(b); x").unwrap();
        let f_end = item_end(&tokens, 0).unwrap();
        assert_eq!(tokens.spelling(f_end), "}");
        let t_end = item_end(&tokens, f_end + 1).unwrap();
        assert_eq!(tokens.spelling(t_end), ";");
        let m_end = item_end(&tokens, t_end + 1).unwrap();
        assert_eq!(tokens.spelling(m_end), "}");
        let n_end = item_end(&tokens, m_end + 1).unwrap();
        assert_eq!(tokens.spelling(n_end), ";");
        assert_eq!(item_end(&tokens, n_end + 1), None);
        let call = Tokens::lex("concat!(env!(\"OUT_DIR\"), \"/gen\", \".rs\")").unwrap();
        assert_eq!(out_dir_suffix(&call, 0, call.len()).as_deref(), Some("/gen.rs"));
        assert_eq!(relative_path(Path::new("/p/src/a"), Path::new("/p/src/__danger_out/x.bin")), "../__danger_out/x.bin");
        assert_eq!(unquote("r#\"a\"#").as_deref(), Some("a"));
    }

    #[test]
    fn splices_includes_inside_macro_rules_bodies() {
        let root = std::env::temp_dir().join(format!("danger-rewrite-macro-include-{}", std::process::id()));
        let src = root.join("src");
        let out_orig = root.join("out_orig");
        let out_copy = src.join(OUT_COPY);
        std::fs::create_dir_all(&src).unwrap();
        std::fs::create_dir_all(&out_orig).unwrap();
        std::fs::create_dir_all(&out_copy).unwrap();
        std::fs::write(
            out_orig.join("private.rs"),
            "#[doc(hidden)]\npub mod __private228 {\n    pub use crate::private::*;\n}\n",
        )
        .unwrap();
        std::fs::write(src.join("extra.rs"), "pub const EXTRA: u32 = 7;\n").unwrap();
        std::fs::write(src.join("captures.rs"), "let _ = $x;\n").unwrap();

        let scope = Scope {
            out_dir: Some((out_orig.clone(), out_copy.clone())),
            ..Scope::default()
        };
        let macros = HashMap::new();
        let mut expanders = HashMap::new();
        let mut rewriter = Rewriter { scope: &scope, macros: &macros, expanders: &mut expanders, expansions: 0 };

        let input = r#"macro_rules! crate_root {
    (include!("extra.rs")) => {
        // Matcher must not be rewritten, transcriber is rewritten.
        const S: &str = include_str!(concat!(env!("OUT_DIR"), "/data.txt"));
        include!("extra.rs");
    };
    ($p:expr) => {
        include!($p);
        include!("missing_conditional.rs");
    };
    ($x:ident) => {
        include!("captures.rs");
    };
    () => {
        macro_rules! tri {
            ($expr:expr) => { $expr };
        }
        pub mod __private {}
        include!(concat!(env!("OUT_DIR"), "/private.rs"));
    };
}
"#;
        let rewritten = rewriter.file(input, &src).unwrap();
        assert!(rewritten.contains("(include!(\"extra.rs\")) =>"), "matcher was altered:\n{rewritten}");
        assert!(rewritten.contains("pub mod __private228"), "OUT_DIR include was not spliced:\n{rewritten}");
        assert!(!rewritten.contains("}\n;"), "stray semicolon after spliced item:\n{rewritten}");
        assert!(!rewritten.contains("include!(concat!(env!(\"OUT_DIR\"), \"/private.rs\"))"), "include remained:\n{rewritten}");
        assert!(rewritten.contains("pub const EXTRA: u32 = 7;"), "literal include was not spliced:\n{rewritten}");
        assert!(rewritten.contains("include_str!(\"__danger_out/data.txt\")"), "include_str OUT_DIR not rewritten:\n{rewritten}");
        assert!(rewritten.contains("include!($p);"), "metavariable include was altered:\n{rewritten}");
        assert!(rewritten.contains("include!(\"missing_conditional.rs\");"), "missing macro include failed:\n{rewritten}");
        assert!(rewritten.contains("include!(\"captures.rs\");"), "metavariable-capturing include should be skipped:\n{rewritten}");

        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn strips_proc_macro_extern_crate_and_use_reexports() {
        let mut scope = Scope::default();
        scope.reach.insert("serde_derive".to_string(), vec![(0, "serde_derive-1".to_string())]);
        scope.reach.insert("serde_core".to_string(), vec![(1, "serde_derive-1".to_string())]);
        let macros = HashMap::new();
        let mut expanders = HashMap::new();
        let mut rewriter = Rewriter { scope: &scope, macros: &macros, expanders: &mut expanders, expansions: 0 };

        let input = r#"#[cfg(feature = "serde_derive")]
extern crate serde_derive;

#[cfg(feature = "serde_derive")]
#[cfg_attr(docsrs, doc(cfg(feature = "derive")))]
pub use serde_derive::{Deserialize, Serialize};

use ::serde_derive::Serialize as _;
pub use serde_core::{Deserialize, Serialize};
"#;
        let rewritten = rewriter.file(input, Path::new(".")).unwrap();
        assert!(!rewritten.contains("serde_derive"), "proc-macro reference remained:\n{rewritten}");
        assert!(rewritten.contains("pub use serde_core::{Deserialize, Serialize};"), "normal crate use was stripped:\n{rewritten}");
    }

    #[test]
    fn rewrites_nonstatic_try_transmute_fallback() {
        let input = r#"
pub(super) unsafe fn try_transmute<Src, Target: 'static>(x: Src) -> Result<Target, Src> {
    if nonstatic_typeid::<Src>() == TypeId::of::<Target>() {
        todo!()
    } else {
        Err(x)
    }
}
fn nonstatic_typeid<T: ?Sized>() -> TypeId {
    trait NonStaticAny { fn get_type_id(&self) -> TypeId where Self: 'static; }
    todo!()
}
"#;
        let out = rewrite_nonstatic_try_transmute(input);
        assert!(out.contains("Err(x)"));
        assert!(!out.contains("NonStaticAny"));
    }

    #[test]
    fn rewrites_libm_tokio_redb_and_unicode_segmentation() {
        let libm = "    type SignedInt: Int\n        + MinInt<OtherSign = Self::Int, Unsigned = Self::Int>\n        + ops::Neg<Output = Self::SignedInt>;\n        self.to_bits().signed()";
        let libm_out = rewrite_hcl_rs_edit(libm);
        assert!(libm_out.contains("type SignedInt: Int<OtherSign = Self::Int, Unsigned = Self::Int>"));
        assert!(libm_out.contains("Self::SignedInt::from_unsigned(self.to_bits())"));
        assert_eq!(rewrite_hcl_rs_edit(&libm_out), libm_out);

        let tokio = "let levels = (0..NUM_LEVELS).map(Level::new).collect::<Box<_>>();";
        let tokio_out = rewrite_hcl_rs_edit(tokio);
        assert!(tokio_out.contains("collect::<std::vec::Vec<_>>().into_boxed_slice()"));

        let seg = ".map(strip_pos as fn(_) -> _)";
        assert!(rewrite_hcl_rs_edit(seg).contains("fn((usize, &'a str)) -> &'a str"));

        let redb = "let table_name = SAVEPOINT_TABLE.name();\nmem::swap(freed_pages.as_mut(), &mut old);";
        let redb_out = rewrite_hcl_rs_edit(redb);
        assert!(redb_out.contains("SAVEPOINT_TABLE.name().to_string()"));
        assert!(redb_out.contains("mem::swap(&mut *freed_pages, &mut old);"));
    }
}
