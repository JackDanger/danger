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
//! `include!` of a literal path or of a file in the build script's `OUT_DIR` is spliced in, and so is a
//! short text that `include_str!` takes from there. Any other `include_str!` or `include_bytes!` of an
//! `OUT_DIR` file is pointed at a copy inside the crate, since the fork reads included files only from
//! inside the crate's folder.

mod cfg;
mod scope;
mod strip;
#[cfg(test)]
mod tests;

use std::collections::{HashMap, HashSet};
use std::path::{Component, Path, PathBuf};

pub use self::cfg::configure;
pub use self::scope::{Found, Imports, Scope};

use self::cfg::{
    apply, attributes, compile_error, derive_entries, end_of, is_attribute_start, is_named, item_end,
    normalize_run, run_end, strip_helpers, without_derives,
};
use self::strip::{eval_match_arm_cfgs, exported_use_pair, strip_cfg_test_mods};
use super::host::{Expander, MacroKind};
use super::tokens::{Kind, Tokens};

const KEYWORDS: [&str; 39] = [
    "as", "async", "await", "box", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern", "false", "fn", "for", "if",
    "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super",
    "trait", "true", "type", "unsafe", "use", "where", "while",
];

const MAX_DEPTH: usize = 64;

/// A folder inside the crate's root folder that holds a copy of the build script's `OUT_DIR`.
pub const OUT_COPY: &str = "__danger_out";

/// Up to this, the text of an `OUT_DIR` file takes the place of its `include_str!`, because the compiler
/// checks a whole crate again after a change of a file that isn't code.
const SPLICED_BYTES: u64 = 4096;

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
    let starts = matches!(before, None | Some(Kind::InnerDoc | Kind::OuterDoc) | Some(Kind::Punct(b';')) | Some(Kind::Open(b'{')) | Some(Kind::Close(b'{')) | Some(Kind::Close(b'[')));
    let ends = tokens.kind(open) == Some(Kind::Open(b'{')) || tokens.is_punct(close + 1, b';') || close + 1 == tokens.len();
    starts && ends
}

enum Step {
    Continue(usize),
    Replace { first: usize, last: usize, text: String },
}

pub struct Rewriter<'a> {
    pub scope: &'a Scope,
    pub macros: &'a HashMap<String, super::host::MacroCrate>,
    pub expanders: &'a mut HashMap<String, Expander>,
    pub expansions: usize,
    pub emitted_macro_stubs: HashSet<String>,
    pub expansion_cache: Option<&'a Path>,
}

/// Proc-macro crates whose expansions are pure functions of their token stream
/// (never reading files from `CARGO_MANIFEST_DIR` or external state), so their
/// outputs can be safely memoized across edits.
fn is_pure_proc_macro(package: &str) -> bool {
    matches!(
        package,
        "serde_derive"
            | "thiserror-impl"
            | "clap_derive"
            | "async-trait"
            | "tokio-macros"
            | "futures-macro"
            | "pin-project-internal"
            | "tracing-attributes"
            | "prost-derive"
            | "bytemuck_derive"
            | "zerocopy-derive"
            | "strum_macros"
            | "num-derive"
            | "derive_more"
            | "derive_more-impl"
            | "displaydoc"
            | "bincode_derive"
            | "borsh-derive"
            | "rkyv_derive"
            | "schemars_derive"
            | "darling_macro"
            | "enum-as-inner"
            | "paste"
            | "pastey"
    )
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
        super::forms::rewrite_unsized_ref_wrappers(rewritten)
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
        if let Some((last, replacement)) = self.proc_macro_item_end(tokens, index, true) {
            return Ok(Step::Replace { first: index, last, text: replacement });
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
    fn proc_macro_item_end(&mut self, tokens: &Tokens, index: usize, emit_stubs: bool) -> Option<(usize, String)> {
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
        if tokens.is_ident(at, "extern") && tokens.is_ident(at + 1, "crate") && tokens.kind(at + 2) == Some(Kind::Ident) {
            let name = tokens.spelling(at + 2).trim_start_matches("r#");
            return self.is_direct_proc_macro(name).then(|| end_of(tokens, at, true)).flatten().map(|last| {
                let text = if matches!(name, "paste" | "pastey") {
                    "macro_rules! paste { ($($t:tt)*) => { ::core::paste! { $($t)* } }; }".to_string()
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
                        let root_start = tokens.list[if has_leading_colons { root - 2 } else { root }].start;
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
                        if let Some(filtered) = self.strip_proc_macro_use_group(tokens, index, open, close) {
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
        for (item_start, item_end) in split_use_group(tokens, open, close) {
            let single_ident = item_start + 1 == item_end && tokens.kind(item_start) == Some(Kind::Ident);
            if single_ident {
                let ident = tokens.spelling(item_start).trim_start_matches("r#");
                if !matches!(ident, "paste" | "pastey") && self.is_direct_proc_macro(ident) {
                    removed = true;
                    continue;
                }
            }
            let slice_start = tokens.list[item_start].start;
            let slice_end = tokens.list[item_end - 1].end;
            kept.push(&tokens.text[slice_start..slice_end]);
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

    fn pub_use_macro_stubs(&mut self, tokens: &Tokens, crate_name: &str, after_root: usize, last: usize) -> String {
        if !tokens.is_path_separator(after_root) {
            return String::new();
        }
        let mut names: Vec<(String, String)> = Vec::new();
        let next = after_root + 2;
        if tokens.is_punct(next, b'*') {
            for (_, mc) in self.direct_macro_crates(crate_name) {
                for def in &mc.definitions {
                    names.push((def.name.clone(), def.name.clone()));
                }
            }
        } else if tokens.kind(next) == Some(Kind::Open(b'{')) {
            let close = tokens.partner[next];
            for (start, end) in split_use_group(tokens, next, close) {
                if let Some(pair) = exported_use_pair(tokens, start, end) {
                    names.push(pair);
                }
            }
        } else if let Some(pair) = exported_use_pair(tokens, next, last) {
            names.push(pair);
        }
        let mut out = String::new();
        for (ident, original) in names {
            if ident == "_" || ident == "self" || tokens.text.contains(&format!("macro_rules! {ident}")) {
                continue;
            }
            super::files::runs_in_order();
            if self.emitted_macro_stubs.insert(ident.clone()) {
                if let Some((package, kind)) = self.direct_proc_macro(crate_name, &original) {
                    let key = super::host::digest(&[package]);
                    let target = match kind {
                        MacroKind::Derive => format!("derive:{original}"),
                        MacroKind::Bang | MacroKind::Attribute => original.clone(),
                    };
                    out.push_str(&format!(
                        "#[macro_export] #[doc(hidden)] macro_rules! {ident} {{ ($($__t:tt)*) => {{ builtin # proc_macro {key:?} {target:?} }}; }}\n"
                    ));
                } else {
                    out.push_str(&format!("#[macro_export] #[doc(hidden)] macro_rules! {ident} {{ () => {{}}; }}\n"));
                }
            }
        }
        out
    }

    fn direct_macro_crates<'a>(
        &'a self,
        crate_name: &str,
    ) -> Vec<(&'a str, &'a super::host::MacroCrate)> {
        self.scope
            .reach
            .get(crate_name)
            .into_iter()
            .flatten()
            .filter(|(distance, _)| *distance == 0)
            .filter_map(|(_, package)| self.macros.get(package).map(|mc| (package.as_str(), mc)))
            .collect()
    }

    fn direct_proc_macro(&self, crate_name: &str, macro_name: &str) -> Option<(&str, MacroKind)> {
        for (package, mc) in self.direct_macro_crates(crate_name) {
            for def in &mc.definitions {
                if matches!(def.kind, MacroKind::Bang | MacroKind::Derive) && def.name == macro_name {
                    return Some((package, def.kind));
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
        super::files::runs_in_order();
        self.expansions += 1;
        let cache_at = self
            .expansion_cache
            .filter(|_| self.scope.out_dir.is_none() && is_pure_proc_macro(&found.package))
            .and_then(|dir| {
            let stamp = crate::daemon::FileStamp::of(&program.expander)?;
            let mut hasher = super::UnitHasher::new("expand-v1");
            hasher.update_str(&program.expander.to_string_lossy());
            hasher.update_str(&stamp.encode());
            if let Some((_, original_dir)) = &self.scope.source_dir {
                hasher.update_str(&original_dir.to_string_lossy());
            }
            hasher.update_str(kind.word());
            hasher.update_str(&found.definition.name);
            hasher.update_str(&self.expansions.to_string());
            hasher.update_str(attribute);
            hasher.update_str(item);
            Some(dir.join(format!("exp-{}", hasher.finish())))
        });
        if let Some(at) = &cache_at {
            if let Ok(cached) = std::fs::read_to_string(at) {
                return Ok(Ok(cached));
            }
        }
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
        let result = expander
            .expand(kind, &found.definition.name, self.expansions, attribute, item)?
            .map(normalize_proc_macro_output);
        if let (Some(at), Ok(text)) = (&cache_at, &result) {
            let part = at.with_extension(format!("{}.part", std::process::id()));
            if let Some(parent) = at.parent() {
                if std::fs::create_dir_all(parent)
                    .and_then(|()| std::fs::write(&part, text))
                    .and_then(|()| std::fs::rename(&part, at))
                    .is_err()
                {
                    let _ = std::fs::remove_file(&part);
                }
            }
        }
        Ok(result)
    }

    fn attributed(&mut self, tokens: &Tokens, index: usize, imports: &Imports, folder: &Path, depth: usize) -> Result<Step, String> {
        let after_run = run_end(tokens, index);
        let scope: &Scope = self.scope;
        let cfg = &scope.cfg;
        let run = normalize_run(tokens, index, after_run, cfg)?;
        let run_tokens = Tokens::lex(&run)?;
        let attributes = attributes(&run_tokens, 0, run_tokens.len());
        let mut cfg_holds = true;
        for attribute in &attributes {
            if let Some((open, close)) = attribute.arguments.filter(|_| is_named(&attribute.path, "cfg")) {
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
                format!("{}{}", &tokens.text[tokens.list[index].start..tokens.list[after_run].start], replacement)
            };
            return Ok(Step::Replace { first: index, last, text });
        }
        let Some(last) = item_end(tokens, after_run) else { return Ok(Step::Continue(after_run)) };
        if !cfg_holds {
            if tokens.is_ident(after_run, "mod")
                && tokens.kind(last) == Some(Kind::Close(b'}'))
            {
                return Ok(Step::Replace { first: index, last, text: String::new() });
            }
            return Ok(Step::Continue(last + 1));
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
                (Some(suffix), Some((original, copy))) => {
                    let file = PathBuf::from(format!("{}{suffix}", original.display()));
                    if name == "include_str" && std::fs::metadata(&file).is_ok_and(|it| it.len() <= SPLICED_BYTES) {
                        super::files::reads_another(&file);
                        if let Ok(text) = std::fs::read_to_string(&file) {
                            return Ok(Step::Replace { first, last: close, text: format!("{text:?}") });
                        }
                    }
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
                            super::files::reads_another(&file);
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
        super::files::reads_another(&file);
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

fn split_use_group(tokens: &Tokens, open: usize, close: usize) -> Vec<(usize, usize)> {
    let mut items = Vec::new();
    let mut cursor = open + 1;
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
        if start < cursor {
            items.push((start, cursor));
        }
        if cursor < close {
            cursor += 1;
        }
    }
    items
}

fn normalize_proc_macro_output(mut text: String) -> String {
    if text.contains('\u{1e95}') {
        text = text.replace('\u{1e95}', "__zc_");
    }
    if text.contains(":: zerocopy :: ident_id !") {
        text = text
            .replace(":: zerocopy :: ident_id ! ( 0 )", "0")
            .replace(":: zerocopy :: ident_id !", "zerocopy :: ident_id !");
    }
    text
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
            edits.push((tokens.list[index].start, tokens.list[index + 3].end, String::new()));
        }
    }
    if edits.is_empty() {
        return Ok(text);
    }
    Ok(apply(&text, edits))
}

