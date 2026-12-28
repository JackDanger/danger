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

use std::collections::{HashMap, HashSet};
use std::path::{Component, Path, PathBuf};

use super::cfg::Cfg;
use super::host::{Expander, MacroDef, MacroKind};
use super::tokens::{Kind, Tokens};

const BUILTIN_DERIVES: [&str; 9] = [
    "Clone",
    "Copy",
    "Debug",
    "Default",
    "Eq",
    "Hash",
    "Ord",
    "PartialEq",
    "PartialOrd",
];

const KEYWORDS: [&str; 39] = [
    "as", "async", "await", "box", "break", "const", "continue", "crate", "dyn", "else", "enum",
    "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move",
    "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super", "trait", "true",
    "type", "unsafe", "use", "where", "while",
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
    /// The published package whose source patches apply to these files.
    pub patched: Option<String>,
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
            } else if tokens.is_ident(index, "macro_rules")
                && tokens.is_punct(index + 1, b'!')
                && tokens.kind(index + 2) == Some(Kind::Ident)
            {
                imports
                    .macro_rules
                    .push(tokens.spelling(index + 2).to_string());
            }
        }
        imports
    }

    fn merged(&self, other: &Imports) -> Imports {
        let mut merged = self.clone();
        for (name, paths) in &other.names {
            merged
                .names
                .entry(name.clone())
                .or_default()
                .extend(paths.iter().cloned());
        }
        merged.globs.extend(other.globs.iter().cloned());
        merged.macro_rules.extend(other.macro_rules.iter().cloned());
        merged
    }
}

/// Reads the use tree at `index` into `imports`, and returns the index after it.
fn use_tree(
    tokens: &Tokens,
    mut index: usize,
    prefix: Vec<String>,
    imports: &mut Imports,
) -> usize {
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
                    local = tokens
                        .spelling(index + 1)
                        .trim_start_matches("r#")
                        .to_string();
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
                    found.push((
                        *distance,
                        Found {
                            package: package.clone(),
                            definition: definition.clone(),
                        },
                    ));
                }
            }
        }
        found
    }

    /// The procedural macro a path names, if it names one. A name that two macros at the same
    /// distance could have is an error.
    pub fn resolve(
        &self,
        kind: MacroKind,
        segments: &[&str],
        imports: &Imports,
    ) -> Result<Option<Found>, String> {
        let segments: Vec<&str> = segments
            .iter()
            .copied()
            .filter(|segment| !segment.is_empty())
            .collect();
        let Some((&name, path)) = segments.split_last() else {
            return Ok(None);
        };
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
        let Some(nearest) = found.iter().map(|(distance, _)| *distance).min() else {
            return Ok(None);
        };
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
    tokens.kind(index) == Some(Kind::OuterDoc)
        || (tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'[')))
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
                "const" => matches!(
                    tokens.spelling(index + 1),
                    "fn" | "unsafe" | "async" | "extern"
                ),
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
        "union" | "auto" if tokens.kind(index + 1) == Some(Kind::Ident) => {
            end_of(tokens, index, false)
        }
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
                    Some(if bracket != b'{' && tokens.is_punct(close + 1, b';') {
                        close + 1
                    } else {
                        close
                    })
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
            found.push(Attribute {
                start: tokens.list[index].start,
                end: tokens.list[index].end,
                path: vec!["doc".to_string()],
                arguments: None,
            });
            index += 1;
        } else if tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'[')) {
            let close = tokens.partner[index + 1];
            let (path, arguments) = match tokens.path(index + 2) {
                Some((segments, next)) if next < close => {
                    let arguments = match tokens.kind(next) {
                        Some(Kind::Open(_)) => Some((next, tokens.partner[next])),
                        _ => None,
                    };
                    (
                        segments.iter().map(|segment| segment.to_string()).collect(),
                        arguments,
                    )
                }
                Some((segments, _)) => (
                    segments.iter().map(|segment| segment.to_string()).collect(),
                    None,
                ),
                None => (Vec::new(), None),
            };
            found.push(Attribute {
                start: tokens.list[index].start,
                end: tokens.list[close].end,
                path,
                arguments,
            });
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
        let inner = format!(
            "#[{}]",
            &tokens.text[tokens.list[start].start..tokens.list[at - 1].end]
        );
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
    Ok(parts
        .into_iter()
        .filter(|part| !part.is_empty())
        .collect::<Vec<_>>()
        .join("\n"))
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
fn configure_group(
    tokens: &Tokens,
    from: usize,
    to: usize,
    cfg: &Cfg,
    edits: &mut Vec<(usize, usize, String)>,
) -> Result<(), String> {
    let mut at = from;
    while at < to {
        let element = at;
        let mut disabled = false;
        let mut index = at;
        while index < to {
            if tokens.kind(index) == Some(Kind::OuterDoc) {
                index += 1;
            } else if tokens.is_punct(index, b'#')
                && tokens.kind(index + 1) == Some(Kind::Open(b'['))
            {
                let close = tokens.partner[index + 1];
                if tokens.is_ident(index + 2, "cfg")
                    && tokens.kind(index + 3) == Some(Kind::Open(b'('))
                {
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
            edits.push((
                tokens.list[element].start,
                tokens.list[last].end,
                String::new(),
            ));
        } else {
            let mut index = element;
            while index < end {
                if tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(Kind::Open(b'['))
                {
                    let close = tokens.partner[index + 1];
                    if tokens.is_ident(index + 2, "cfg_attr") {
                        edits.push((
                            tokens.list[index].start,
                            tokens.list[close].end,
                            normalize_attribute(tokens, index, cfg)?,
                        ));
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
        let Some((open, close)) = attribute
            .arguments
            .filter(|_| is_named(&attribute.path, "derive"))
        else {
            continue;
        };
        let mut kept = Vec::new();
        for (segments, text) in derive_entries(&tokens, open, close) {
            let is_dropped = dropped.is_none_or(|list| {
                list.iter()
                    .any(|path| path.iter().map(String::as_str).eq(segments.iter().copied()))
            });
            if !is_dropped {
                kept.push(text);
            }
        }
        let replacement = if kept.is_empty() {
            String::new()
        } else {
            format!("#[derive({})]", kept.join(", "))
        };
        edits.push((attribute.start, attribute.end, replacement));
    }
    Ok(apply(text, edits))
}

/// The entries of a `derive(..)` group: each path's segments and text.
fn derive_entries<'a>(
    tokens: &Tokens<'a>,
    open: usize,
    close: usize,
) -> Vec<(Vec<&'a str>, String)> {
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
        if tokens.is_punct(index, b'#')
            && tokens.kind(index + 1) == Some(Kind::Open(b'['))
            && tokens.kind(index + 2) == Some(Kind::Ident)
        {
            let name = tokens.spelling(index + 2);
            let next = tokens.kind(index + 3);
            if helpers.iter().any(|helper| helper == name)
                && matches!(
                    next,
                    Some(Kind::Open(_)) | Some(Kind::Close(b'[')) | Some(Kind::Punct(b'='))
                )
            {
                edits.push((
                    tokens.list[index].start,
                    tokens.list[tokens.partner[index + 1]].end,
                    String::new(),
                ));
            }
        }
    }
    Ok(apply(text, edits))
}

pub(crate) fn unquote(literal: &str) -> Option<String> {
    if let Some(text) = literal
        .strip_prefix('"')
        .and_then(|it| it.strip_suffix('"'))
    {
        return (!text.contains('\\')).then(|| text.to_string());
    }
    let raw = literal.strip_prefix('r')?;
    let hashes = raw.len() - raw.trim_start_matches('#').len();
    let body = raw.get(hashes..raw.len().checked_sub(hashes)?)?;
    body.strip_prefix('"')
        .and_then(|it| it.strip_suffix('"'))
        .map(String::from)
}

/// The path of `include!("path")`.
pub(super) fn literal_path(tokens: &Tokens, from: usize, to: usize) -> Option<String> {
    (to == from + 1 && tokens.kind(from) == Some(Kind::Literal))
        .then(|| unquote(tokens.spelling(from)))
        .flatten()
}

/// The env var name of `include!(env!("VAR"))`.
fn env_var_name(tokens: &Tokens, from: usize, to: usize) -> Option<String> {
    if !(tokens.is_ident(from, "env")
        && tokens.is_punct(from + 1, b'!')
        && tokens.kind(from + 2) == Some(Kind::Open(b'(')))
    {
        return None;
    }
    let close = tokens.partner[from + 2];
    if close + 1 != to && !(close + 2 == to && tokens.is_punct(close + 1, b',')) {
        return None;
    }
    (close == from + 4)
        .then(|| unquote(tokens.spelling(from + 3)))
        .flatten()
}

/// The rest of the path of `include!(concat!(env!("OUT_DIR"), "/rest"))`.
fn out_dir_suffix(tokens: &Tokens, from: usize, to: usize) -> Option<String> {
    env_suffix(tokens, from, to, "OUT_DIR")
}

pub(super) fn env_suffix(tokens: &Tokens, from: usize, to: usize, env: &str) -> Option<String> {
    if !(tokens.is_ident(from, "concat")
        && tokens.is_punct(from + 1, b'!')
        && tokens.kind(from + 2) == Some(Kind::Open(b'(')))
    {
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
        suffix.push_str(
            &unquote(tokens.spelling(at)).filter(|_| tokens.kind(at) == Some(Kind::Literal))?,
        );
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
    parts.extend(
        to[shared..]
            .iter()
            .map(|part| part.as_os_str().to_string_lossy().into_owned()),
    );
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
    let starts = matches!(
        before,
        None | Some(Kind::Punct(b';'))
            | Some(Kind::Open(b'{'))
            | Some(Kind::Close(b'{'))
            | Some(Kind::Close(b'['))
    );
    let ends = tokens.kind(open) == Some(Kind::Open(b'{'))
        || tokens.is_punct(close + 1, b';')
        || close + 1 == tokens.len();
    starts && ends
}

enum Step {
    Continue(usize),
    Replace {
        first: usize,
        last: usize,
        text: String,
    },
}

/// Rewrites the files of one crate.
/// Evaluate `#[cfg(...)]` attributes immediately preceding a `match` arm (`Pattern => expr`),
/// because Rattle's parser does not accept `#[cfg]` on match arms in `.dg` files.
fn eval_match_arm_cfgs(text: String, cfg: &Cfg) -> String {
    if !text.contains("cfg") || !text.contains("match") {
        return text;
    }
    let Ok(tokens) = Tokens::lex(&text) else {
        return text;
    };
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    scan_match_cfgs(&tokens, 0, tokens.len(), cfg, &mut edits);
    if edits.is_empty() {
        return text;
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
        while i + 1 < end
            && tokens.is_punct(i, b'#')
            && tokens.kind(i + 1) == Some(Kind::Open(b'['))
        {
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
                edits.push((
                    tokens.list[attr_start].start,
                    tokens.list[attr_close].end,
                    String::new(),
                ));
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
                edits.push((
                    tokens.list[p].start,
                    tokens.list[p + 2].end,
                    "..=".to_string(),
                ));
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
fn strip_cfg_test_mods(text: String, cfg: &Cfg) -> String {
    if !text.contains("cfg") || !text.contains("test") || !text.contains("mod ") {
        return text;
    }
    let Ok(tokens) = Tokens::lex(&text) else {
        return text;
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

fn exported_use_name(tokens: &Tokens, start: usize, end: usize) -> Option<String> {
    if start >= end {
        return None;
    }
    let last = end - 1;
    if tokens.kind(last) == Some(Kind::Ident) {
        return Some(tokens.spelling(last).trim_start_matches("r#").to_string());
    }
    None
}

pub struct Rewriter<'a> {
    pub scope: &'a Scope,
    pub macros: &'a HashMap<String, super::host::MacroCrate>,
    pub expanders: &'a mut HashMap<String, Expander>,
    pub expansions: usize,
    pub emitted_macro_stubs: HashSet<String>,
}

impl Rewriter<'_> {
    /// A file's text, rewritten. `folder` is the file's folder, for `include!`.
    pub fn file(&mut self, text: &str, folder: &Path) -> Result<String, String> {
        let inlined = super::forms::inline_local_path_mods(text.to_string(), folder)?;
        let tokens = Tokens::lex(&inlined)?;
        let imports = Imports::of(&tokens);
        let rewritten = self.text(&inlined, &imports, folder, 0)?;
        let rewritten = strip_cfg_test_mods(rewritten, &self.scope.cfg);
        let rewritten = eval_match_arm_cfgs(rewritten, &self.scope.cfg);
        let rewritten = super::forms::inline_local_path_mods(rewritten, folder)?;
        let rewritten = normalize_exports(rewritten)?;
        let rewritten = if rewritten.contains("paste!") {
            rewritten
                .replace("pastey::paste!", "::core::paste!")
                .replace("paste::paste!", "::core::paste!")
        } else {
            rewritten
        };
        let rewritten = match &self.scope.patched {
            Some(package) => super::patches::apply_owned(package, rewritten),
            None => rewritten,
        };
        super::forms::rewrite_unsized_ref_wrappers(rewritten)
    }

    fn text(
        &mut self,
        text: &str,
        imports: &Imports,
        folder: &Path,
        depth: usize,
    ) -> Result<String, String> {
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
                Step::Replace {
                    first,
                    last,
                    text: replacement,
                } => {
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

    fn step(
        &mut self,
        tokens: &Tokens,
        index: usize,
        imports: &Imports,
        folder: &Path,
        depth: usize,
    ) -> Result<Step, String> {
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
            let shifted = edits
                .into_iter()
                .map(|(s, e, r)| (s - start, e - start, r))
                .collect();
            let text = apply(&tokens.text[start..end], shifted);
            return Ok(Step::Replace {
                first: index,
                last: close,
                text,
            });
        }
        if tokens.is_punct(index, b'#')
            && tokens.is_punct(index + 1, b'!')
            && tokens.kind(index + 2) == Some(Kind::Open(b'['))
        {
            return Ok(Step::Continue(tokens.partner[index + 2] + 1));
        }
        if is_attribute_start(tokens, index) {
            return self.attributed(tokens, index, imports, folder, depth);
        }
        if let Some((last, replacement)) = self.proc_macro_item_end(tokens, index, true) {
            return Ok(Step::Replace {
                first: index,
                last,
                text: replacement,
            });
        }
        if tokens.kind(index) == Some(Kind::Ident) || tokens.is_path_separator(index) {
            if let Some((segments, after)) = tokens.path(index) {
                let is_keyword = segments.len() == 1 && KEYWORDS.contains(&segments[0]);
                if !is_keyword
                    && tokens.is_punct(after, b'!')
                    && matches!(tokens.kind(after + 1), Some(Kind::Open(_)))
                {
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
    fn proc_macro_item_end(
        &mut self,
        tokens: &Tokens,
        index: usize,
        emit_stubs: bool,
    ) -> Option<(usize, String)> {
        let mut at = index;
        let mut is_plain_pub = false;
        if tokens.is_ident(at, "pub") {
            at += 1;
            if tokens.kind(at) == Some(Kind::Open(b'(')) {
                at = tokens.partner[at] + 1;
            } else {
                is_plain_pub = true;
            }
        }
        if tokens.is_ident(at, "extern")
            && tokens.is_ident(at + 1, "crate")
            && tokens.kind(at + 2) == Some(Kind::Ident)
        {
            let name = tokens.spelling(at + 2).trim_start_matches("r#");
            return self
                .is_direct_proc_macro(name)
                .then(|| end_of(tokens, at, true))
                .flatten()
                .map(|last| {
                    let text = if matches!(name, "paste" | "pastey") {
                        "macro_rules! paste { ($($t:tt)*) => { ::core::paste! { $($t)* } }; }"
                            .to_string()
                    } else {
                        String::new()
                    };
                    (last, text)
                });
        }
        if tokens.is_ident(at, "use") {
            let mut root = at + 1;
            let has_leading_colons = tokens.is_path_separator(root);
            if has_leading_colons {
                root += 2;
            }
            if tokens.kind(root) == Some(Kind::Ident) {
                let name = tokens.spelling(root).trim_start_matches("r#");
                if self.is_direct_proc_macro(name) {
                    let last = end_of(tokens, at, true)?;
                    if matches!(name, "paste" | "pastey") && tokens.is_path_separator(root + 1) {
                        let start_byte = tokens.list[index].start;
                        let root_start =
                            tokens.list[if has_leading_colons { root - 2 } else { root }].start;
                        let root_end = tokens.list[root].end;
                        let end_byte = tokens.list[last].end;
                        let mut text = String::with_capacity(end_byte - start_byte + 8);
                        text.push_str(&tokens.text[start_byte..root_start]);
                        text.push_str("::core");
                        text.push_str(&tokens.text[root_end..end_byte]);
                        return Some((last, text));
                    }
                    if is_plain_pub && emit_stubs && !matches!(name, "paste" | "pastey") {
                        let stubs = self.pub_use_macro_stubs(tokens, name, root + 1, last);
                        return Some((last, stubs));
                    }
                    return Some((last, String::new()));
                }
                if name == "thiserror"
                    && tokens.is_path_separator(root + 1)
                    && tokens.is_ident(root + 3, "Error")
                {
                    if tokens.is_punct(root + 4, b';') {
                        return Some((root + 4, String::new()));
                    }
                    if tokens.is_ident(root + 4, "as")
                        && tokens.kind(root + 5) == Some(Kind::Ident)
                        && tokens.is_punct(root + 6, b';')
                    {
                        return Some((root + 6, String::new()));
                    }
                }
                if matches!(name, "super" | "crate" | "self")
                    && tokens.is_path_separator(root + 1)
                    && tokens.kind(root + 3) == Some(Kind::Open(b'{'))
                {
                    let open = root + 3;
                    let close = tokens.partner[open];
                    if tokens.is_punct(close + 1, b';') {
                        if let Some(filtered) =
                            self.strip_proc_macro_use_group(tokens, index, open, close)
                        {
                            return Some((close + 1, filtered));
                        }
                    }
                }
            }
        }
        None
    }

    fn strip_proc_macro_use_group(
        &self,
        tokens: &Tokens,
        start: usize,
        open: usize,
        close: usize,
    ) -> Option<String> {
        let mut kept: Vec<&str> = Vec::new();
        let mut removed = false;
        let mut cursor = open + 1;
        while cursor < close {
            let item_start = cursor;
            let mut depth = 0usize;
            while cursor < close {
                match tokens.kind(cursor) {
                    Some(Kind::Open(_)) => depth += 1,
                    Some(Kind::Close(_)) => depth = depth.saturating_sub(1),
                    Some(Kind::Punct(b',')) if depth == 0 => break,
                    _ => {}
                }
                cursor += 1;
            }
            if item_start < cursor {
                let single_ident =
                    item_start + 1 == cursor && tokens.kind(item_start) == Some(Kind::Ident);
                if single_ident {
                    let ident = tokens.spelling(item_start).trim_start_matches("r#");
                    if !matches!(ident, "paste" | "pastey") && self.is_direct_proc_macro(ident) {
                        removed = true;
                        if cursor < close {
                            cursor += 1;
                        }
                        continue;
                    }
                }
                let slice_start = tokens.list[item_start].start;
                let slice_end = tokens.list[cursor - 1].end;
                kept.push(&tokens.text[slice_start..slice_end]);
            }
            if cursor < close {
                cursor += 1;
            }
        }
        if !removed {
            return None;
        }
        if kept.is_empty() {
            return Some(String::new());
        }
        let prefix = &tokens.text[tokens.list[start].start..tokens.list[open].start];
        Some(format!("{prefix}{{{}}};", kept.join(", ")))
    }

    fn pub_use_macro_stubs(
        &mut self,
        tokens: &Tokens,
        crate_name: &str,
        after_root: usize,
        last: usize,
    ) -> String {
        if !tokens.is_path_separator(after_root) {
            return String::new();
        }
        let mut names = Vec::new();
        let next = after_root + 2;
        if tokens.is_punct(next, b'*') {
            if let Some(entries) = self.scope.reach.get(crate_name) {
                for (distance, package) in entries {
                    if *distance == 0 {
                        if let Some(mc) = self.macros.get(package) {
                            for def in &mc.definitions {
                                names.push(def.name.clone());
                            }
                        }
                    }
                }
            }
        } else if tokens.kind(next) == Some(Kind::Open(b'{')) {
            let close = tokens.partner[next];
            let mut cursor = next + 1;
            while cursor < close {
                let start = cursor;
                let mut depth = 0usize;
                while cursor < close {
                    match tokens.kind(cursor) {
                        Some(Kind::Open(_)) => depth += 1,
                        Some(Kind::Close(_)) => depth = depth.saturating_sub(1),
                        Some(Kind::Punct(b',')) if depth == 0 => break,
                        _ => {}
                    }
                    cursor += 1;
                }
                if let Some(exported) = exported_use_name(tokens, start, cursor) {
                    names.push(exported);
                }
                if cursor < close {
                    cursor += 1;
                }
            }
        } else if let Some(exported) = exported_use_name(tokens, next, last) {
            names.push(exported);
        }
        let mut out = String::new();
        for ident in names {
            if ident == "_"
                || ident == "self"
                || tokens.text.contains(&format!("macro_rules! {ident}"))
            {
                continue;
            }
            if self.emitted_macro_stubs.insert(ident.clone()) {
                out.push_str(&format!(
                    "#[macro_export] #[doc(hidden)] macro_rules! {ident} {{ () => {{}}; }}\n"
                ));
            }
        }
        out
    }

    fn is_direct_proc_macro(&self, name: &str) -> bool {
        self.scope
            .reach
            .get(name)
            .is_some_and(|entries| entries.iter().any(|(distance, _)| *distance == 0))
    }

    fn expand(
        &mut self,
        found: &Found,
        kind: MacroKind,
        attribute: &str,
        item: &str,
    ) -> Result<Result<String, String>, String> {
        let program = self
            .macros
            .get(&found.package)
            .ok_or_else(|| format!("no expander for {}", found.package))?;
        if !self.expanders.contains_key(&found.package) {
            self.expanders
                .insert(found.package.clone(), Expander::start(&program.expander)?);
        }
        let expander = self
            .expanders
            .get_mut(&found.package)
            .ok_or("the expander did not start")?;
        if let Some((_, original_dir)) = &self.scope.source_dir {
            expander.set_env("CARGO_MANIFEST_DIR", &original_dir.display().to_string())?;
        }
        if let Some((_, out_dir)) = &self.scope.out_dir {
            expander.set_env("OUT_DIR", &out_dir.display().to_string())?;
        }
        self.expansions += 1;
        Ok(expander
            .expand(
                kind,
                &found.definition.name,
                self.expansions,
                attribute,
                item,
            )?
            .map(|mut text| {
                if text.contains('\u{1e95}') {
                    text = text.replace('\u{1e95}', "__zc_");
                }
                if text.contains(":: zerocopy :: ident_id !") {
                    text = text
                        .replace(":: zerocopy :: ident_id ! ( 0 )", "0")
                        .replace(":: zerocopy :: ident_id !", "zerocopy :: ident_id !");
                }
                text
            }))
    }

    fn attributed(
        &mut self,
        tokens: &Tokens,
        index: usize,
        imports: &Imports,
        folder: &Path,
        depth: usize,
    ) -> Result<Step, String> {
        let after_run = run_end(tokens, index);
        let scope: &Scope = self.scope;
        let cfg = &scope.cfg;
        let run = normalize_run(tokens, index, after_run, cfg)?;
        let run_tokens = Tokens::lex(&run)?;
        let attributes = attributes(&run_tokens, 0, run_tokens.len());
        let mut cfg_holds = true;
        for attribute in &attributes {
            if let Some((open, close)) = attribute
                .arguments
                .filter(|_| is_named(&attribute.path, "cfg"))
            {
                if !cfg.holds(&run_tokens, open + 1, close)? {
                    cfg_holds = false;
                    break;
                }
            }
        }
        if let Some((last, replacement)) = self.proc_macro_item_end(tokens, after_run, cfg_holds) {
            let text = if !cfg_holds {
                String::new()
            } else if replacement.is_empty()
                || replacement.starts_with("macro_rules!")
                || replacement.starts_with("#[macro_export]")
            {
                replacement
            } else {
                format!(
                    "{}{}",
                    &tokens.text[tokens.list[index].start..tokens.list[after_run].start],
                    replacement
                )
            };
            return Ok(Step::Replace {
                first: index,
                last,
                text,
            });
        }
        let Some(last) = item_end(tokens, after_run) else {
            return Ok(Step::Continue(after_run));
        };
        if !cfg_holds {
            if tokens.is_ident(after_run, "mod") && tokens.kind(last) == Some(Kind::Close(b'}')) {
                return Ok(Step::Replace {
                    first: index,
                    last,
                    text: String::new(),
                });
            }
            return Ok(Step::Continue(last + 1));
        }
        let body = &tokens.text[tokens.list[after_run].start..tokens.list[last].end];
        let verbatim = tokens.slice(index, last);

        for (position, attribute) in attributes.iter().enumerate() {
            let segments: Vec<&str> = attribute.path.iter().map(String::as_str).collect();
            if segments.is_empty()
                || matches!(segments.as_slice(), ["doc" | "cfg" | "cfg_attr" | "derive"])
            {
                continue;
            }
            let found = match self.scope.resolve(MacroKind::Attribute, &segments, imports) {
                Ok(Some(found)) => found,
                Ok(None) => continue,
                Err(message) => {
                    return Ok(Step::Replace {
                        first: index,
                        last,
                        text: format!("{verbatim}\n{}", compile_error(&message)),
                    })
                }
            };
            let arguments = match attribute.arguments {
                Some((open, close)) => {
                    &run[run_tokens.list[open].end..run_tokens.list[close].start]
                }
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
            return Ok(Step::Replace {
                first: index,
                last,
                text,
            });
        }

        let mut derives: Vec<(Vec<String>, Found)> = Vec::new();
        for attribute in &attributes {
            let Some((open, close)) = attribute
                .arguments
                .filter(|_| is_named(&attribute.path, "derive"))
            else {
                continue;
            };
            for (segments, _) in derive_entries(&run_tokens, open, close) {
                match self.scope.resolve(MacroKind::Derive, &segments, imports) {
                    Ok(Some(found)) => derives.push((
                        segments.iter().map(|segment| segment.to_string()).collect(),
                        found,
                    )),
                    Ok(None) => {}
                    Err(message) => {
                        return Ok(Step::Replace {
                            first: index,
                            last,
                            text: format!("{verbatim}\n{}", compile_error(&message)),
                        })
                    }
                }
            }
        }
        if derives.is_empty() {
            return Ok(Step::Continue(after_run));
        }
        let configured = configure(&format!("{run}\n{body}"), cfg)?;
        let input = without_derives(&configured, None)?;
        let procedural: Vec<Vec<String>> = derives.iter().map(|(path, _)| path.clone()).collect();
        let helpers: Vec<String> = derives
            .iter()
            .flat_map(|(_, found)| found.definition.helpers.iter().cloned())
            .collect();
        let kept = strip_helpers(
            &without_derives(&configured, Some(procedural.as_slice()))?,
            &helpers,
        )?;
        let mut outputs = String::new();
        for (_, found) in &derives {
            match self.expand(found, MacroKind::Derive, "", &input)? {
                Ok(output) => outputs.push_str(&output),
                Err(message) => outputs.push_str(&compile_error(&message)),
            }
            outputs.push('\n');
        }
        let text = self.text(&format!("{kept}\n{outputs}"), imports, folder, depth + 1)?;
        Ok(Step::Replace {
            first: index,
            last,
            text,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn call(
        &mut self,
        tokens: &Tokens,
        first: usize,
        segments: &[&str],
        open: usize,
        imports: &Imports,
        folder: &Path,
        depth: usize,
    ) -> Result<Step, String> {
        let close = tokens.partner[open];
        let named: Vec<&str> = segments
            .iter()
            .copied()
            .filter(|segment| !segment.is_empty())
            .collect();
        let is_built_in =
            named.len() == 1 || (named.len() == 2 && matches!(named[0], "std" | "core"));
        let name = named.last().copied().unwrap_or("");
        if is_built_in && matches!(name, "include" | "include_str" | "include_bytes") {
            return self.include(
                tokens, first, name, open, close, imports, folder, depth, None,
            );
        }
        let wrap = |text: String| {
            if is_statement(tokens, first, open, close) {
                text
            } else {
                format!("({text})")
            }
        };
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
                Ok(Step::Replace {
                    first,
                    last,
                    text: expanded,
                })
            }
            Ok(None) => Ok(Step::Continue(if is_built_in && name == "stringify" {
                close + 1
            } else {
                open + 1
            })),
            Err(message) => Ok(Step::Replace {
                first,
                last: close,
                text: compile_error(&message),
            }),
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
            self.scan_macro_body(
                tokens,
                body_open + 1,
                body_close,
                &bound,
                imports,
                folder,
                depth,
                edits,
            )?;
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
            if tokens.is_punct(at, b'#')
                && tokens.is_punct(at + 1, b'!')
                && tokens.kind(at + 2) == Some(Kind::Open(b'['))
            {
                at = tokens.partner[at + 2] + 1;
                continue;
            }
            if tokens.kind(at) == Some(Kind::Ident) || tokens.is_path_separator(at) {
                if let Some((segments, after)) = tokens.path(at) {
                    let named: Vec<&str> =
                        segments.iter().copied().filter(|s| !s.is_empty()).collect();
                    let is_built_in = named.len() == 1
                        || (named.len() == 2 && matches!(named[0], "std" | "core"));
                    let name = named.last().copied().unwrap_or("");
                    if is_built_in
                        && matches!(name, "include" | "include_str" | "include_bytes")
                        && tokens.is_punct(after, b'!')
                        && matches!(tokens.kind(after + 1), Some(Kind::Open(_)))
                    {
                        let open = after + 1;
                        let close = tokens.partner[open];
                        if let Step::Replace { first, last, text } = self.include(
                            tokens,
                            at,
                            name,
                            open,
                            close,
                            imports,
                            folder,
                            depth,
                            Some(bound),
                        )? {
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
        let missing = || Step::Replace {
            first,
            last: close,
            text: compile_error("`OUT_DIR` is set only for a package with a build script"),
        };
        if name != "include" {
            return Ok(match (suffix, &scope.out_dir) {
                (Some(suffix), Some((_, copy))) => {
                    let target = copy.join(suffix.trim_start_matches('/'));
                    Step::Replace {
                        first,
                        last: close,
                        text: format!("{name}!({:?})", relative_path(folder, &target)),
                    }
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
                                        return Ok(Step::Replace {
                                            first,
                                            last: close,
                                            text: lit,
                                        });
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
            (None, Some(suffix), Some((original, _)), _) => {
                PathBuf::from(format!("{}{suffix}", original.display()))
            }
            (None, Some(_), None, _) => return Ok(missing()),
            (None, None, _, Some(path)) => path,
            (None, None, _, None) => return Ok(Step::Continue(close + 1)),
        };
        if in_macro.is_some() && !file.is_file() {
            return Ok(Step::Continue(close + 1));
        }
        let content = std::fs::read_to_string(&file).map_err(|e| {
            format!(
                "cannot read {}, which `include!` names: {e}",
                file.display()
            )
        })?;
        let content_tokens =
            Tokens::lex(&content).map_err(|e| format!("{}: {e}", file.display()))?;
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

/// Rewrites two forms the front end refuses, wherever a program writes them. `extern { .. }`
/// becomes the `extern "C" { .. }` it abbreviates. `#[no_mangle]` leaves a function with the
/// Rust ABI, which no other language can call.
fn normalize_exports(text: String) -> Result<String, String> {
    if !text.contains("no_mangle") && !text.contains("extern") {
        return Ok(text);
    }
    let tokens = Tokens::lex(&text)?;
    let mut edits = Vec::new();
    for index in 0..tokens.len() {
        if tokens.is_ident(index, "extern") && tokens.kind(index + 1) == Some(Kind::Open(b'{')) {
            let end = tokens.list[index].end;
            edits.push((end, end, " \"C\"".to_string()));
        }
        let names_export = tokens.is_punct(index, b'#')
            && tokens.kind(index + 1) == Some(Kind::Open(b'['))
            && tokens.is_ident(index + 2, "no_mangle")
            && tokens.partner[index + 1] == index + 3;
        if !names_export {
            continue;
        }
        let mut item = run_end(&tokens, index);
        if tokens.is_ident(item, "pub") {
            item += 1;
            if tokens.kind(item) == Some(Kind::Open(b'(')) {
                item = tokens.partner[item] + 1;
            }
        }
        if tokens.is_ident(item, "unsafe") {
            item += 1;
        }
        if tokens.is_ident(item, "fn") {
            edits.push((
                tokens.list[index].start,
                tokens.list[index + 3].end,
                String::new(),
            ));
        }
    }
    if edits.is_empty() {
        return Ok(text);
    }
    Ok(apply(&text, edits))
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
        scope
            .reach
            .insert("serde".to_string(), vec![(1, "serde_derive".to_string())]);
        scope.reach.insert(
            "thiserror".to_string(),
            vec![(1, "thiserror_impl".to_string())],
        );
        scope
            .reach
            .insert("snafu".to_string(), vec![(1, "snafu_derive".to_string())]);
        scope.definitions.insert(
            "serde_derive".to_string(),
            vec![
                derive("Serialize", &["serde"]),
                derive("Deserialize", &["serde"]),
            ],
        );
        scope.definitions.insert(
            "thiserror_impl".to_string(),
            vec![derive("Error", &["error", "from", "source"])],
        );
        scope
            .definitions
            .insert("snafu_derive".to_string(), vec![derive("Error", &[])]);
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
        let found = scope
            .resolve(MacroKind::Derive, &["Serialize"], &file)
            .unwrap()
            .unwrap();
        assert_eq!(found.package, "serde_derive");
        assert_eq!(
            scope
                .resolve(MacroKind::Derive, &["De"], &file)
                .unwrap()
                .unwrap()
                .definition
                .name,
            "Deserialize"
        );
        assert_eq!(
            scope
                .resolve(MacroKind::Derive, &["Error"], &file)
                .unwrap()
                .unwrap()
                .package,
            "thiserror_impl"
        );
        assert_eq!(
            scope
                .resolve(MacroKind::Derive, &["", "snafu", "Error"], &file)
                .unwrap()
                .unwrap()
                .package,
            "snafu_derive"
        );
        assert_eq!(
            scope.resolve(MacroKind::Derive, &["Debug"], &file).unwrap(),
            None
        );
        assert_eq!(
            scope
                .resolve(MacroKind::Derive, &["crate", "Serialize"], &file)
                .unwrap(),
            None
        );
        assert_eq!(
            scope.resolve(MacroKind::Bang, &["local"], &file).unwrap(),
            None
        );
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
        let kept = without_derives(
            item,
            Some(&[vec!["serde".to_string(), "Serialize".to_string()]][..]),
        )
        .unwrap();
        assert!(kept.starts_with("#[derive(Debug, Clone)]"));
        let stripped = strip_helpers(&kept, &["serde".to_string()]).unwrap();
        assert!(!stripped.contains("serde"));
        assert!(stripped.contains("#[doc = \"kept\"]"));
        assert!(!without_derives(item, None).unwrap().contains("derive"));
    }

    #[test]
    fn finds_items_and_out_dir_paths() {
        let tokens = Tokens::lex(
            "pub(crate) const fn f() -> [u8; 2] { [0; 2] } struct T(u8); m! { a } n!(b); x",
        )
        .unwrap();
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
        assert_eq!(
            out_dir_suffix(&call, 0, call.len()).as_deref(),
            Some("/gen.rs")
        );
        assert_eq!(
            relative_path(
                Path::new("/p/src/a"),
                Path::new("/p/src/__danger_out/x.bin")
            ),
            "../__danger_out/x.bin"
        );
        assert_eq!(unquote("r#\"a\"#").as_deref(), Some("a"));
    }

    #[test]
    fn splices_includes_inside_macro_rules_bodies() {
        let root = std::env::temp_dir().join(format!(
            "danger-rewrite-macro-include-{}",
            std::process::id()
        ));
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
        let mut rewriter = Rewriter {
            scope: &scope,
            macros: &macros,
            expanders: &mut expanders,
            expansions: 0,
            emitted_macro_stubs: HashSet::new(),
        };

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
        assert!(
            rewritten.contains("(include!(\"extra.rs\")) =>"),
            "matcher was altered:\n{rewritten}"
        );
        assert!(
            rewritten.contains("pub mod __private228"),
            "OUT_DIR include was not spliced:\n{rewritten}"
        );
        assert!(
            !rewritten.contains("}\n;"),
            "stray semicolon after spliced item:\n{rewritten}"
        );
        assert!(
            !rewritten.contains("include!(concat!(env!(\"OUT_DIR\"), \"/private.rs\"))"),
            "include remained:\n{rewritten}"
        );
        assert!(
            rewritten.contains("pub const EXTRA: u32 = 7;"),
            "literal include was not spliced:\n{rewritten}"
        );
        assert!(
            rewritten.contains("include_str!(\"__danger_out/data.txt\")"),
            "include_str OUT_DIR not rewritten:\n{rewritten}"
        );
        assert!(
            rewritten.contains("include!($p);"),
            "metavariable include was altered:\n{rewritten}"
        );
        assert!(
            rewritten.contains("include!(\"missing_conditional.rs\");"),
            "missing macro include failed:\n{rewritten}"
        );
        assert!(
            rewritten.contains("include!(\"captures.rs\");"),
            "metavariable-capturing include should be skipped:\n{rewritten}"
        );

        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn strips_proc_macro_extern_crate_and_use_reexports() {
        let mut scope = Scope::default();
        scope.reach.insert(
            "serde_derive".to_string(),
            vec![(0, "serde_derive-1".to_string())],
        );
        scope.reach.insert(
            "async_trait".to_string(),
            vec![(0, "async_trait-0.1".to_string())],
        );
        scope.reach.insert(
            "der_derive".to_string(),
            vec![(0, "der_derive-0.7".to_string())],
        );
        scope.reach.insert(
            "serde_core".to_string(),
            vec![(1, "serde_derive-1".to_string())],
        );
        scope.cfg.features.push("derive".to_string());
        let macros = HashMap::new();
        let mut expanders = HashMap::new();
        let mut rewriter = Rewriter {
            scope: &scope,
            macros: &macros,
            expanders: &mut expanders,
            expansions: 0,
            emitted_macro_stubs: HashSet::new(),
        };

        let input = r#"#[cfg(feature = "serde_derive")]
extern crate serde_derive;

#[cfg(feature = "serde_derive")]
#[cfg_attr(docsrs, doc(cfg(feature = "derive")))]
pub use serde_derive::{Deserialize, Serialize};

#[cfg(feature = "derive")]
pub use der_derive::{Choice, Enumerated, Sequence};

use ::serde_derive::Serialize as _;
use super::{async_trait, Bytes, HttpClient};
pub use serde_core::{Deserialize, Serialize};
"#;
        let rewritten = rewriter.file(input, Path::new(".")).unwrap();
        assert!(
            !rewritten.contains("serde_derive"),
            "proc-macro reference remained:\n{rewritten}"
        );
        assert!(
            !rewritten.contains("der_derive"),
            "proc-macro reference remained:\n{rewritten}"
        );
        assert!(
            rewritten.contains("macro_rules! Enumerated"),
            "active pub use proc-macro stub missing:\n{rewritten}"
        );
        assert!(
            !rewritten.contains("macro_rules! Serialize"),
            "inactive cfg stub should not be emitted:\n{rewritten}"
        );
        assert!(
            !rewritten.contains("async_trait"),
            "proc-macro group entry remained:\n{rewritten}"
        );
        assert!(
            rewritten.contains("use super::{Bytes, HttpClient};"),
            "sibling imports were lost:\n{rewritten}"
        );
        assert!(
            rewritten.contains("pub use serde_core::{Deserialize, Serialize};"),
            "normal crate use was stripped:\n{rewritten}"
        );
    }

    #[test]
    fn a_program_s_own_text_is_not_patched() {
        let scope = Scope::default();
        let macros = HashMap::new();
        let mut expanders = HashMap::new();
        let mut rewriter = Rewriter {
            scope: &scope,
            macros: &macros,
            expanders: &mut expanders,
            expansions: 0,
            emitted_macro_stubs: HashSet::new(),
        };
        let input = r##"const T: &[&str] = &["impl SmartDisplay for str {", "size_of_val::<[A]>(", "Layout::for_value::<[T]>(&self)", "\nextern {\n", r#"
extern {
#[no_mangle]
fn f() {}
"#];
"##;
        assert_eq!(rewriter.file(input, Path::new(".")).unwrap(), input);
    }

    #[test]
    fn normalizes_exports_by_token() {
        let input = "extern {\n    fn c();\n}\n#[no_mangle]\n#[inline(never)]\npub(crate) unsafe fn hot() {}\n#[no_mangle]\npub extern \"C\" fn kept() {}\n";
        let out = normalize_exports(input.to_string()).unwrap();
        assert_eq!(out, "extern \"C\" {\n    fn c();\n}\n\n#[inline(never)]\npub(crate) unsafe fn hot() {}\n#[no_mangle]\npub extern \"C\" fn kept() {}\n");
    }
}
