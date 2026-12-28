//! Procedural macros, run on the host by rustc's own code generation. Each procedural macro crate
//! is compiled by rustc as an ordinary library, its `#[proc_macro*]` attributes taken off, against
//! a `proc_macro` that is proc-macro2's pure-Rust implementation, and linked into an expander: a
//! program that reads requests on its standard input and answers each with the macro's output as
//! text. The expander needs no unstable interface of rustc's: the token stream crosses the pipe
//! as source text, and the fork reads the output as it reads any source.
//!
//! Text has no hygiene, so the expander keeps it another way. proc-macro2's own spans are patched
//! so that `Span::mixed_site()` is a span of its own that `resolved_at` and `located_at` carry. When
//! the expander writes the output, each identifier with that span that could name a local variable
//! gets a name no source can have, the same within one expansion. rustc resolves such a local at
//! the macro's definition site, where nothing of the caller's is visible, and a fresh name does
//! the same. A case where a fresh name can't keep the meaning is refused.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use super::metadata::{Graph, Package};
use super::scripts::Output;
use super::tokens::{Kind, Tokens};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MacroKind {
    Derive,
    Attribute,
    Bang,
}

impl MacroKind {
    pub fn word(self) -> &'static str {
        match self {
            MacroKind::Derive => "derive",
            MacroKind::Attribute => "attribute",
            MacroKind::Bang => "bang",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacroDef {
    pub kind: MacroKind,
    pub name: String,
    pub function: String,
    /// A derive's helper attributes.
    pub helpers: Vec<String>,
}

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

fn rewrite_attr_body(
    tokens: &Tokens,
    from: usize,
    to: usize,
    edits: &mut Vec<(usize, usize, String)>,
) {
    if from >= to || tokens.kind(from) != Some(Kind::Ident) {
        return;
    }
    let word = tokens.spelling(from);
    if let Some(probe) = probe_attr_name(word) {
        if from + 1 == to || tokens.kind(from + 1) == Some(Kind::Open(b'(')) {
            edits.push((
                tokens.list[from].start,
                tokens.list[from].end,
                format!("::__danger_pm::{probe}"),
            ));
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

fn scan_proc_macro_rules(
    tokens: &Tokens,
    open: usize,
    close: usize,
    edits: &mut Vec<(usize, usize, String)>,
) {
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

fn instrument_package_sources(dir: &Path, root: &Path, top: bool) -> Result<(), String> {
    let entries =
        std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let path = entry
            .map_err(|e| format!("cannot read {}: {e}", dir.display()))?
            .path();
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("");
        if top
            && matches!(
                name,
                "tests" | "benches" | "examples" | "build.rs" | "target"
            )
        {
            continue;
        }
        if path.is_dir() {
            instrument_package_sources(&path, root, false)?;
        } else if name.ends_with(".rs") {
            let is_root = path == root;
            let text = std::fs::read_to_string(&path)
                .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
            if is_root || text.contains("proc_macro") {
                let rewritten = instrument_proc_macro_attrs(&text, is_root)
                    .map_err(|e| format!("{}: {e}", path.display()))?;
                if rewritten != text {
                    std::fs::write(&path, rewritten)
                        .map_err(|e| format!("cannot write {}: {e}", path.display()))?;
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
        let name = parts
            .next()
            .ok_or("malformed proc-macro export line")?
            .to_string();
        let function = parts
            .next()
            .ok_or("malformed proc-macro export line")?
            .to_string();
        let helpers: Vec<String> = parts
            .next()
            .unwrap_or("")
            .split(',')
            .filter(|s| !s.is_empty())
            .map(String::from)
            .collect();
        let def = MacroDef {
            kind,
            name,
            function,
            helpers,
        };
        if !definitions.contains(&def) {
            definitions.push(def);
        }
    }
    Ok(definitions)
}

/// A procedural macro crate, ready to expand.
pub struct MacroCrate {
    pub definitions: Vec<MacroDef>,
    pub expander: PathBuf,
}

/// A running expander.
pub struct Expander {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl Expander {
    pub fn start(program: &Path) -> Result<Expander, String> {
        let mut child = Command::new(program)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("cannot start the expander {}: {e}", program.display()))?;
        let input = child
            .stdin
            .take()
            .ok_or("the expander has no standard input")?;
        let output = BufReader::new(
            child
                .stdout
                .take()
                .ok_or("the expander has no standard output")?,
        );
        Ok(Expander {
            child,
            input,
            output,
        })
    }

    pub fn set_env(&mut self, key: &str, value: &str) -> Result<(), String> {
        let broken = |e: std::io::Error| format!("the expander stopped: {e}");
        write!(
            self.input,
            "env {} {}\n{key}{value}",
            key.len(),
            value.len()
        )
        .map_err(broken)?;
        self.input.flush().map_err(broken)
    }

    /// The macro's output, or why it gave none. A request's text crosses as `KIND NAME
    /// EXPANSION ATTRIBUTE-BYTES ITEM-BYTES`, a newline and the two texts; the answer as `ok
    /// BYTES` or `error BYTES`, a newline and the text. `expansion` numbers the call within its
    /// crate, and makes the names that hygiene gives unique.
    pub fn expand(
        &mut self,
        kind: MacroKind,
        name: &str,
        expansion: usize,
        attribute: &str,
        item: &str,
    ) -> Result<Result<String, String>, String> {
        let broken = |e: std::io::Error| format!("the expander stopped: {e}");
        write!(
            self.input,
            "{} {name} {expansion} {} {}\n{attribute}{item}",
            kind.word(),
            attribute.len(),
            item.len()
        )
        .map_err(broken)?;
        self.input.flush().map_err(broken)?;
        let mut header = String::new();
        if self.output.read_line(&mut header).map_err(broken)? == 0 {
            return Err("the expander stopped".to_string());
        }
        let (status, length) = header
            .trim_end()
            .split_once(' ')
            .ok_or("the expander answered with no length")?;
        let length: usize = length
            .parse()
            .map_err(|_| "the expander answered with no length".to_string())?;
        let mut text = vec![0; length];
        self.output.read_exact(&mut text).map_err(broken)?;
        let text = String::from_utf8(text)
            .map_err(|_| "the expander answered with text that is not UTF-8".to_string())?;
        Ok(if status == "ok" { Ok(text) } else { Err(text) })
    }
}

impl Drop for Expander {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// A short, stable name for what a host library is built from.
pub fn digest(parts: &[&str]) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for part in parts {
        for byte in part.bytes().chain([0]) {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0100_0000_01b3);
        }
    }
    format!("{hash:016x}")
}

pub fn package_env(package: &Package, crate_name: &str, dir: &Path) -> Vec<(String, String)> {
    let mut numbers = package.version.splitn(3, '.');
    let major = numbers.next().unwrap_or("0").to_string();
    let minor = numbers.next().unwrap_or("0").to_string();
    let rest = numbers.next().unwrap_or("0");
    let (patch, pre) = match rest.split_once('-') {
        Some((patch, pre)) => (
            patch.to_string(),
            pre.split('+').next().unwrap_or("").to_string(),
        ),
        None => (
            rest.split('+').next().unwrap_or("0").to_string(),
            String::new(),
        ),
    };
    vec![
        ("CARGO_PKG_NAME".to_string(), package.name.clone()),
        ("CARGO_PKG_VERSION".to_string(), package.version.clone()),
        ("CARGO_PKG_VERSION_MAJOR".to_string(), major),
        ("CARGO_PKG_VERSION_MINOR".to_string(), minor),
        ("CARGO_PKG_VERSION_PATCH".to_string(), patch),
        ("CARGO_PKG_VERSION_PRE".to_string(), pre),
        ("CARGO_PKG_AUTHORS".to_string(), package.authors.join(":")),
        (
            "CARGO_PKG_DESCRIPTION".to_string(),
            package.description.clone(),
        ),
        ("CARGO_PKG_HOMEPAGE".to_string(), package.homepage.clone()),
        (
            "CARGO_PKG_REPOSITORY".to_string(),
            package.repository.clone(),
        ),
        ("CARGO_PKG_LICENSE".to_string(), package.license.clone()),
        (
            "CARGO_PKG_RUST_VERSION".to_string(),
            package.rust_version.clone(),
        ),
        ("CARGO_CRATE_NAME".to_string(), crate_name.to_string()),
        ("CARGO_MANIFEST_DIR".to_string(), dir.display().to_string()),
    ]
}

/// Copies a package's folder, leaving out what no build reads.
pub fn copy_package(from: &Path, to: &Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|e| format!("cannot create {}: {e}", to.display()))?;
    let entries =
        std::fs::read_dir(from).map_err(|e| format!("cannot read {}: {e}", from.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", from.display()))?;
        let name = entry.file_name();
        let kind = entry
            .file_type()
            .map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
        if kind.is_symlink()
            || matches!(
                name.to_str(),
                Some("target" | ".git" | ".env" | "node_modules")
            )
        {
            continue;
        }
        let path = entry.path();
        let destination = to.join(&name);
        if kind.is_dir() && !path.join("CACHEDIR.TAG").is_file() {
            copy_package(&path, &destination)?;
        } else if path.is_file() {
            std::fs::copy(entry.path(), &destination)
                .map_err(|e| format!("cannot copy {}: {e}", entry.path().display()))?;
        }
    }
    Ok(())
}

const PROBE: &str = r##"extern crate proc_macro;

use std::fs::OpenOptions;
use std::io::Write;
use proc_macro::{Delimiter, TokenStream, TokenTree};

fn split_leading_attrs(trees: &[TokenTree]) -> (Vec<Vec<TokenTree>>, Vec<Vec<TokenTree>>, usize) {
    let mut cfgs = Vec::new();
    let mut others = Vec::new();
    let mut i = 0;
    while i + 1 < trees.len() {
        if let (TokenTree::Punct(p), TokenTree::Group(g)) = (&trees[i], &trees[i + 1]) {
            if p.as_char() == '#' && g.delimiter() == Delimiter::Bracket {
                let is_cfg = matches!(
                    g.stream().into_iter().next(),
                    Some(TokenTree::Ident(id)) if id.to_string() == "cfg"
                );
                let attr_tokens = vec![trees[i].clone(), trees[i + 1].clone()];
                if is_cfg {
                    cfgs.push(attr_tokens);
                } else {
                    others.push(attr_tokens);
                }
                i += 2;
                continue;
            }
        }
        break;
    }
    (cfgs, others, i)
}

fn find_fn_name(trees: &[TokenTree], mut i: usize) -> Option<String> {
    while i < trees.len() {
        if let TokenTree::Ident(id) = &trees[i] {
            if id.to_string() == "fn" {
                if let Some(TokenTree::Ident(name)) = trees.get(i + 1) {
                    return Some(name.to_string());
                }
                return None;
            }
        }
        i += 1;
    }
    None
}

fn parse_derive_attr(attr: TokenStream) -> (String, Vec<String>) {
    let trees: Vec<TokenTree> = attr.into_iter().collect();
    let name = match trees.first() {
        Some(TokenTree::Ident(id)) => id.to_string().trim_start_matches("r#").to_string(),
        _ => String::new(),
    };
    let mut helpers = Vec::new();
    let mut i = 1;
    while i < trees.len() {
        if let (Some(TokenTree::Ident(id)), Some(TokenTree::Group(g))) = (trees.get(i), trees.get(i + 1)) {
            if id.to_string() == "attributes" && g.delimiter() == Delimiter::Parenthesis {
                for tree in g.stream() {
                    if let TokenTree::Ident(helper) = tree {
                        helpers.push(helper.to_string().trim_start_matches("r#").to_string());
                    }
                }
                i += 2;
                continue;
            }
        }
        i += 1;
    }
    (name, helpers)
}

fn record(kind: &str, attr: TokenStream, item: TokenStream) -> TokenStream {
    let trees: Vec<TokenTree> = item.clone().into_iter().collect();
    let (cfgs, others, rest_start) = split_leading_attrs(&trees);
    if !cfgs.is_empty() {
        let mut out = TokenStream::new();
        for cfg_attr in cfgs {
            out.extend(cfg_attr);
        }
        let attr_str = attr.to_string();
        let reprobe = if attr_str.is_empty() {
            format!("#[::__danger_pm::{kind}]")
        } else {
            format!("#[::__danger_pm::{kind}({attr_str})]")
        };
        if let Ok(parsed) = reprobe.parse::<TokenStream>() {
            out.extend(parsed);
            for other in others {
                out.extend(other);
            }
            out.extend(trees.into_iter().skip(rest_start));
            return out;
        }
    }
    let function = find_fn_name(&trees, rest_start);
    let (name, helpers) = if kind == "derive" {
        parse_derive_attr(attr)
    } else {
        (
            function
                .as_deref()
                .map(|f| f.trim_start_matches("r#").to_string())
                .unwrap_or_default(),
            Vec::new(),
        )
    };
    if let (Some(path), Some(function)) = (std::env::var_os("DANGER_PM_EXPORTS"), function) {
        if let Ok(mut file) = OpenOptions::new().create(true).append(true).open(path) {
            let _ = writeln!(file, "{kind}\t{name}\t{function}\t{}", helpers.join(","));
        }
    }
    item
}

#[proc_macro_attribute]
pub fn bang(attr: TokenStream, item: TokenStream) -> TokenStream {
    record("bang", attr, item)
}

#[proc_macro_attribute]
pub fn attribute(attr: TokenStream, item: TokenStream) -> TokenStream {
    record("attribute", attr, item)
}

#[proc_macro_attribute]
pub fn derive(attr: TokenStream, item: TokenStream) -> TokenStream {
    record("derive", attr, item)
}
"##;

const SHIM: &str = r#"use std::ffi::CStr;
use std::fmt;
use std::iter::FromIterator;
use std::ops::{Range, RangeBounds};
use std::path::PathBuf;
use std::str::FromStr;

pub use proc_macro2::{Delimiter, LexError, Spacing};

pub fn is_available() -> bool {
    true
}

#[derive(Clone, Copy)]
pub struct Span(proc_macro2::Span);

impl Span {
    pub fn call_site() -> Self {
        Span(proc_macro2::Span::call_site())
    }

    pub fn mixed_site() -> Self {
        Span(proc_macro2::Span::mixed_site())
    }

    pub fn resolved_at(&self, other: Span) -> Span {
        Span(self.0.resolved_at(other.0))
    }

    pub fn located_at(&self, other: Span) -> Span {
        Span(self.0.located_at(other.0))
    }

    pub fn start(&self) -> Span {
        *self
    }

    pub fn end(&self) -> Span {
        *self
    }

    pub fn line(&self) -> usize {
        self.0.start().line
    }

    pub fn column(&self) -> usize {
        self.0.start().column + 1
    }

    pub fn join(&self, other: Span) -> Option<Span> {
        self.0.join(other.0).map(Span)
    }

    pub fn source_text(&self) -> Option<String> {
        self.0.source_text()
    }

    #[cfg(pm2_file)]
    pub fn file(&self) -> String {
        self.0.file()
    }

    #[cfg(not(pm2_file))]
    pub fn file(&self) -> String {
        "<unspecified>".to_owned()
    }

    pub fn local_file(&self) -> Option<PathBuf> {
        None
    }

    #[cfg(pm2_byte_range)]
    pub fn byte_range(&self) -> Range<usize> {
        self.0.byte_range()
    }

    #[cfg(not(pm2_byte_range))]
    pub fn byte_range(&self) -> Range<usize> {
        0..0
    }
}

impl fmt::Debug for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl From<proc_macro2::Span> for Span {
    fn from(span: proc_macro2::Span) -> Self {
        Span(span)
    }
}

impl From<Span> for proc_macro2::Span {
    fn from(span: Span) -> Self {
        span.0
    }
}

#[derive(Clone)]
pub struct Group(proc_macro2::Group);

impl Group {
    pub fn new(delimiter: Delimiter, stream: TokenStream) -> Self {
        Group(proc_macro2::Group::new(delimiter, stream.0))
    }

    pub fn delimiter(&self) -> Delimiter {
        self.0.delimiter()
    }

    pub fn stream(&self) -> TokenStream {
        TokenStream(self.0.stream())
    }

    pub fn span(&self) -> Span {
        Span(self.0.span())
    }

    pub fn span_open(&self) -> Span {
        Span(self.0.span_open())
    }

    pub fn span_close(&self) -> Span {
        Span(self.0.span_close())
    }

    pub fn set_span(&mut self, span: Span) {
        self.0.set_span(span.0);
    }
}

impl fmt::Display for Group {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for Group {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

#[derive(Clone)]
pub struct Ident(proc_macro2::Ident);

impl Ident {
    pub fn new(string: &str, span: Span) -> Self {
        Ident(proc_macro2::Ident::new(string, span.0))
    }

    pub fn new_raw(string: &str, span: Span) -> Self {
        Ident(proc_macro2::Ident::new_raw(string, span.0))
    }

    pub fn span(&self) -> Span {
        Span(self.0.span())
    }

    pub fn set_span(&mut self, span: Span) {
        self.0.set_span(span.0);
    }
}

impl fmt::Display for Ident {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for Ident {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

#[derive(Clone)]
pub struct Punct(proc_macro2::Punct);

impl Punct {
    pub fn new(ch: char, spacing: Spacing) -> Self {
        Punct(proc_macro2::Punct::new(ch, spacing))
    }

    pub fn as_char(&self) -> char {
        self.0.as_char()
    }

    pub fn spacing(&self) -> Spacing {
        self.0.spacing()
    }

    pub fn span(&self) -> Span {
        Span(self.0.span())
    }

    pub fn set_span(&mut self, span: Span) {
        self.0.set_span(span.0);
    }
}

impl PartialEq<char> for Punct {
    fn eq(&self, rhs: &char) -> bool {
        self.as_char() == *rhs
    }
}

impl PartialEq<Punct> for char {
    fn eq(&self, rhs: &Punct) -> bool {
        *self == rhs.as_char()
    }
}

impl fmt::Display for Punct {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for Punct {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

#[derive(Clone)]
pub struct Literal(proc_macro2::Literal);

macro_rules! int_literals {
    ($($suffixed:ident, $unsuffixed:ident => $ty:ty;)*) => {
        impl Literal {
            $(
                pub fn $suffixed(n: $ty) -> Literal {
                    Literal(proc_macro2::Literal::$suffixed(n))
                }
                pub fn $unsuffixed(n: $ty) -> Literal {
                    Literal(proc_macro2::Literal::$unsuffixed(n))
                }
            )*
        }
    };
}

int_literals! {
    u8_suffixed, u8_unsuffixed => u8;
    u16_suffixed, u16_unsuffixed => u16;
    u32_suffixed, u32_unsuffixed => u32;
    u64_suffixed, u64_unsuffixed => u64;
    u128_suffixed, u128_unsuffixed => u128;
    usize_suffixed, usize_unsuffixed => usize;
    i8_suffixed, i8_unsuffixed => i8;
    i16_suffixed, i16_unsuffixed => i16;
    i32_suffixed, i32_unsuffixed => i32;
    i64_suffixed, i64_unsuffixed => i64;
    i128_suffixed, i128_unsuffixed => i128;
    isize_suffixed, isize_unsuffixed => isize;
}

impl Literal {
    pub fn f64_unsuffixed(f: f64) -> Literal {
        Literal(proc_macro2::Literal::f64_unsuffixed(f))
    }

    pub fn f64_suffixed(f: f64) -> Literal {
        Literal(proc_macro2::Literal::f64_suffixed(f))
    }

    pub fn f32_unsuffixed(f: f32) -> Literal {
        Literal(proc_macro2::Literal::f32_unsuffixed(f))
    }

    pub fn f32_suffixed(f: f32) -> Literal {
        Literal(proc_macro2::Literal::f32_suffixed(f))
    }

    pub fn string(string: &str) -> Literal {
        Literal(proc_macro2::Literal::string(string))
    }

    pub fn character(ch: char) -> Literal {
        Literal(proc_macro2::Literal::character(ch))
    }

    pub fn byte_string(bytes: &[u8]) -> Literal {
        Literal(proc_macro2::Literal::byte_string(bytes))
    }

    #[cfg(pm2_c_string)]
    pub fn byte_character(byte: u8) -> Literal {
        Literal(proc_macro2::Literal::byte_character(byte))
    }

    #[cfg(not(pm2_c_string))]
    pub fn byte_character(byte: u8) -> Literal {
        format!("b'\\x{byte:02x}'").parse().unwrap()
    }

    #[cfg(pm2_c_string)]
    pub fn c_string(string: &CStr) -> Literal {
        Literal(proc_macro2::Literal::c_string(string))
    }

    pub fn span(&self) -> Span {
        Span(self.0.span())
    }

    pub fn set_span(&mut self, span: Span) {
        self.0.set_span(span.0);
    }

    pub fn subspan<R: RangeBounds<usize>>(&self, range: R) -> Option<Span> {
        self.0.subspan(range).map(Span)
    }
}

impl FromStr for Literal {
    type Err = LexError;

    fn from_str(src: &str) -> Result<Self, Self::Err> {
        src.parse::<proc_macro2::Literal>().map(Literal)
    }
}

impl fmt::Display for Literal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for Literal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

#[derive(Clone)]
pub enum TokenTree {
    Group(Group),
    Ident(Ident),
    Punct(Punct),
    Literal(Literal),
}

impl TokenTree {
    fn from_pm2(tree: proc_macro2::TokenTree) -> Self {
        match tree {
            proc_macro2::TokenTree::Group(g) => TokenTree::Group(Group(g)),
            proc_macro2::TokenTree::Ident(i) => TokenTree::Ident(Ident(i)),
            proc_macro2::TokenTree::Punct(p) => TokenTree::Punct(Punct(p)),
            proc_macro2::TokenTree::Literal(l) => TokenTree::Literal(Literal(l)),
        }
    }

    fn into_pm2(self) -> proc_macro2::TokenTree {
        match self {
            TokenTree::Group(g) => proc_macro2::TokenTree::Group(g.0),
            TokenTree::Ident(i) => proc_macro2::TokenTree::Ident(i.0),
            TokenTree::Punct(p) => proc_macro2::TokenTree::Punct(p.0),
            TokenTree::Literal(l) => proc_macro2::TokenTree::Literal(l.0),
        }
    }

    pub fn span(&self) -> Span {
        match self {
            TokenTree::Group(g) => g.span(),
            TokenTree::Ident(i) => i.span(),
            TokenTree::Punct(p) => p.span(),
            TokenTree::Literal(l) => l.span(),
        }
    }

    pub fn set_span(&mut self, span: Span) {
        match self {
            TokenTree::Group(g) => g.set_span(span),
            TokenTree::Ident(i) => i.set_span(span),
            TokenTree::Punct(p) => p.set_span(span),
            TokenTree::Literal(l) => l.set_span(span),
        }
    }
}

impl From<Group> for TokenTree {
    fn from(g: Group) -> Self {
        TokenTree::Group(g)
    }
}

impl From<Ident> for TokenTree {
    fn from(i: Ident) -> Self {
        TokenTree::Ident(i)
    }
}

impl From<Punct> for TokenTree {
    fn from(p: Punct) -> Self {
        TokenTree::Punct(p)
    }
}

impl From<Literal> for TokenTree {
    fn from(l: Literal) -> Self {
        TokenTree::Literal(l)
    }
}

impl fmt::Display for TokenTree {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TokenTree::Group(g) => g.fmt(f),
            TokenTree::Ident(i) => i.fmt(f),
            TokenTree::Punct(p) => p.fmt(f),
            TokenTree::Literal(l) => l.fmt(f),
        }
    }
}

impl fmt::Debug for TokenTree {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TokenTree::Group(g) => g.fmt(f),
            TokenTree::Ident(i) => i.fmt(f),
            TokenTree::Punct(p) => p.fmt(f),
            TokenTree::Literal(l) => l.fmt(f),
        }
    }
}

#[derive(Clone, Default)]
pub struct TokenStream(proc_macro2::TokenStream);

impl TokenStream {
    pub fn new() -> Self {
        TokenStream(proc_macro2::TokenStream::new())
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl From<TokenTree> for TokenStream {
    fn from(tree: TokenTree) -> Self {
        TokenStream(proc_macro2::TokenStream::from(tree.into_pm2()))
    }
}

impl From<proc_macro2::TokenStream> for TokenStream {
    fn from(stream: proc_macro2::TokenStream) -> Self {
        TokenStream(stream)
    }
}

impl From<TokenStream> for proc_macro2::TokenStream {
    fn from(stream: TokenStream) -> Self {
        stream.0
    }
}

impl FromStr for TokenStream {
    type Err = LexError;

    fn from_str(src: &str) -> Result<Self, Self::Err> {
        src.parse::<proc_macro2::TokenStream>().map(TokenStream)
    }
}

impl FromIterator<TokenTree> for TokenStream {
    fn from_iter<I: IntoIterator<Item = TokenTree>>(streams: I) -> Self {
        TokenStream(streams.into_iter().map(TokenTree::into_pm2).collect())
    }
}

impl FromIterator<TokenStream> for TokenStream {
    fn from_iter<I: IntoIterator<Item = TokenStream>>(streams: I) -> Self {
        TokenStream(streams.into_iter().map(|s| s.0).collect())
    }
}

impl Extend<TokenTree> for TokenStream {
    fn extend<I: IntoIterator<Item = TokenTree>>(&mut self, streams: I) {
        self.0.extend(streams.into_iter().map(TokenTree::into_pm2));
    }
}

impl Extend<TokenStream> for TokenStream {
    fn extend<I: IntoIterator<Item = TokenStream>>(&mut self, streams: I) {
        self.0.extend(streams.into_iter().map(|s| s.0));
    }
}

impl IntoIterator for TokenStream {
    type Item = TokenTree;
    type IntoIter = token_stream::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        token_stream::IntoIter(self.0.into_iter())
    }
}

impl fmt::Display for TokenStream {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl fmt::Debug for TokenStream {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

pub mod token_stream {
    use std::fmt;

    #[derive(Clone)]
    pub struct IntoIter(pub(super) proc_macro2::token_stream::IntoIter);

    impl Iterator for IntoIter {
        type Item = super::TokenTree;

        fn next(&mut self) -> Option<Self::Item> {
            self.0.next().map(super::TokenTree::from_pm2)
        }
    }

    impl fmt::Debug for IntoIter {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            self.0.fmt(f)
        }
    }
}
"#;

/// What `fallback.rs` of proc-macro2 1.x says, and what keeps hygiene in its place.
const HYGIENE_PATCH: [(&str, &str); 5] = [
    (
        "            span: Span { lo: 0, hi: 0 },\n            lines: vec![0],",
        "            span: Span { lo: 0, hi: 1 },\n            lines: vec![0],",
    ),
    (
        "    pub(crate) fn mixed_site() -> Self {\n        Span::call_site()\n    }",
        "    pub(crate) fn mixed_site() -> Self {\n        Span { lo: 0, hi: 1 }\n    }\n\n    pub(crate) fn is_mixed_site(&self) -> bool {\n        self.lo == 0 && self.hi == 1\n    }",
    ),
    (
        "    pub(crate) fn resolved_at(&self, _other: Span) -> Span {\n        // Stable spans consist only of line/column information, so\n        // `resolved_at` and `located_at` only select which span the\n        // caller wants line/column information from.\n        *self\n    }",
        "    pub(crate) fn resolved_at(&self, other: Span) -> Span {\n        if other.is_mixed_site() {\n            other\n        } else if self.is_mixed_site() {\n            Span::call_site()\n        } else {\n            *self\n        }\n    }",
    ),
    (
        "    pub(crate) fn located_at(&self, other: Span) -> Span {\n        other\n    }",
        "    pub(crate) fn located_at(&self, other: Span) -> Span {\n        if self.is_mixed_site() {\n            *self\n        } else if other.is_mixed_site() {\n            Span::call_site()\n        } else {\n            other\n        }\n    }",
    ),
    (
        "    fn is_call_site(&self) -> bool {\n        self.lo == 0 && self.hi == 0\n    }",
        "    fn is_call_site(&self) -> bool {\n        self.lo == 0 && self.hi <= 1\n    }",
    ),
];

/// proc-macro2's `fallback.rs` with hygiene kept, or why it can't be.
pub fn patch_proc_macro2(text: &str, version: &str) -> Result<String, String> {
    let mut patched = text.to_string();
    for (original, replacement) in HYGIENE_PATCH {
        if patched.matches(original).count() != 1 {
            return Err(format!(
                "proc-macro2 {version} differs from what Danger patches to keep macro hygiene, so its macros are refused: pin a proc-macro2 1.x that Danger knows"
            ));
        }
        patched = patched.replacen(original, replacement, 1);
    }
    Ok(patched)
}

const EXPANDER: &str = r#"use std::io::{BufRead, Read, Write};
use std::panic;
use std::str::FromStr;
use std::sync::Mutex;

use proc_macro::{Delimiter, Spacing, TokenStream, TokenTree};

const KEYWORDS: &[&str] = &[
    "_", "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern", "false", "fn", "for", "if",
    "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super",
    "trait", "true", "type", "union", "unsafe", "use", "where", "while", "yield",
];

fn is_mixed_site(span: proc_macro::Span) -> bool {
    format!("{span:?}") == "bytes(0..1)"
}

fn is_punct(tree: Option<&TokenTree>, c: char) -> bool {
    matches!(tree, Some(TokenTree::Punct(punct)) if punct.as_char() == c)
}

/// What one expansion's hygiene found.
#[derive(Default)]
struct Hygiene {
    expansion: u64,
    renamed: Vec<String>,
    mixed_labels: Vec<String>,
    call_labels: Vec<String>,
    mixed_strings: Vec<String>,
}

/// Whether a definition-site identifier could name a local or a label, which rustc resolves at
/// the definition site. A path's segment, a field or method after `.`, and a macro's name resolve
/// at the call site under `mixed_site`, and keep their names.
fn may_be_local(trees: &[TokenTree], index: usize, name: &str) -> bool {
    let before = index.checked_sub(1).and_then(|at| trees.get(at));
    let before_two = index.checked_sub(2).and_then(|at| trees.get(at));
    let after = trees.get(index + 1);
    let after_two = trees.get(index + 2);
    let is_macro = matches!(after, Some(TokenTree::Punct(punct)) if punct.as_char() == '!' && punct.spacing() == Spacing::Alone);
    !(KEYWORDS.contains(&name)
        || is_punct(before, '.')
        || (is_punct(before, ':') && is_punct(before_two, ':'))
        || (is_punct(after, ':') && is_punct(after_two, ':'))
        || is_macro)
}

fn render(trees: &[TokenTree], hygiene: &mut Hygiene, out: &mut String) {
    for (index, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Group(group) => {
                let (open, close) = match group.delimiter() {
                    Delimiter::Parenthesis => ("(", ")"),
                    Delimiter::Brace => ("{", "}"),
                    Delimiter::Bracket => ("[", "]"),
                    Delimiter::None => ("", ""),
                };
                out.push_str(open);
                out.push(' ');
                let inner: Vec<TokenTree> = group.stream().into_iter().collect();
                render(&inner, hygiene, out);
                out.push_str(close);
                out.push(' ');
            }
            TokenTree::Punct(punct) => {
                out.push(punct.as_char());
                if punct.spacing() == Spacing::Alone {
                    out.push(' ');
                }
            }
            TokenTree::Literal(literal) => {
                let text = literal.to_string();
                if is_mixed_site(literal.span()) && text.contains('{') {
                    hygiene.mixed_strings.push(text.clone());
                }
                out.push_str(&text);
                out.push(' ');
            }
            TokenTree::Ident(ident) => {
                let name = ident.to_string();
                let bare = name.trim_start_matches("r#").to_string();
                let is_mixed = is_mixed_site(ident.span());
                if is_punct(index.checked_sub(1).and_then(|at| trees.get(at)), '\'') {
                    if is_mixed { hygiene.mixed_labels.push(bare) } else { hygiene.call_labels.push(bare) }
                    out.push_str(&name);
                } else if is_mixed && may_be_local(trees, index, &bare) {
                    out.push_str(&format!("{bare}__danger_hygiene_{}", hygiene.expansion));
                    if !hygiene.renamed.contains(&bare) {
                        hygiene.renamed.push(bare);
                    }
                } else {
                    out.push_str(&name);
                }
                out.push(' ');
            }
        }
    }
}

/// The output as text, with hygiene kept, or why it can't be kept.
fn write_output(tokens: TokenStream, expansion: u64) -> Result<String, String> {
    let mut hygiene = Hygiene { expansion, ..Hygiene::default() };
    let mut out = String::new();
    let trees: Vec<TokenTree> = tokens.into_iter().collect();
    render(&trees, &mut hygiene, &mut out);
    for label in &hygiene.mixed_labels {
        if hygiene.call_labels.contains(label) {
            return Err(format!(
                "Danger refuses this expansion: the macro writes the label or lifetime `'{label}` both at its definition site and at the call site, and text can't keep them apart as rustc's hygiene does"
            ));
        }
    }
    for text in &hygiene.mixed_strings {
        for name in &hygiene.renamed {
            if text.contains(&format!("{{{name}}}")) || text.contains(&format!("{{{name}:")) {
                return Err(format!(
                    "Danger refuses this expansion: the format string {text} names `{name}`, which the macro made at its definition site, and a string can't carry that hygiene"
                ));
            }
        }
    }
    Ok(out)
}

static PANIC: Mutex<String> = Mutex::new(String::new());

fn call(kind: &str, name: &str, attribute: proc_macro::TokenStream, item: proc_macro::TokenStream) -> Option<proc_macro::TokenStream> {
    let _ = &attribute;
    match (kind, name) {
{arms}        _ => None,
    }
}

fn expand(kind: &str, name: &str, expansion: u64, attribute: &[u8], item: &[u8]) -> Result<String, String> {
    let attribute = std::str::from_utf8(attribute).map_err(|_| "the attribute's text is not UTF-8".to_string())?;
    let item = std::str::from_utf8(item).map_err(|_| "the item's text is not UTF-8".to_string())?;
    let attribute = proc_macro::TokenStream::from_str(attribute).map_err(|e| format!("cannot read the attribute's tokens: {e}"))?;
    let item = proc_macro::TokenStream::from_str(item).map_err(|e| format!("cannot read the item's tokens: {e}"))?;
    match panic::catch_unwind(panic::AssertUnwindSafe(|| call(kind, name, attribute, item))) {
        Ok(Some(tokens)) => write_output(tokens, expansion),
        Ok(None) => Err(format!("{{crate}} has no {kind} macro `{name}`")),
        Err(_) => Err(format!("the {kind} macro `{name}` of {{crate}} panicked: {}", PANIC.lock().map(|it| it.clone()).unwrap_or_default())),
    }
}

fn main() {
    panic::set_hook(Box::new(|info| {
        let payload = info.payload();
        let message = match (payload.downcast_ref::<&str>(), payload.downcast_ref::<String>()) {
            (Some(text), _) => text.to_string(),
            (_, Some(text)) => text.clone(),
            _ => "a panic with no message".to_string(),
        };
        let place = info.location().map(|it| format!(" at {}:{}", it.file(), it.line())).unwrap_or_default();
        if let Ok(mut last) = PANIC.lock() {
            *last = format!("{message}{place}");
        }
    }));
    let stdin = std::io::stdin();
    let mut input = stdin.lock();
    let stdout = std::io::stdout();
    let mut output = stdout.lock();
    loop {
        let mut header = String::new();
        if input.read_line(&mut header).unwrap_or(0) == 0 {
            return;
        }
        let words: Vec<String> = header.split_whitespace().map(String::from).collect();
        if words.first().map(|s| s.as_str()) == Some("env") {
            let [_, key_length, value_length] = words.as_slice() else { return };
            let (Ok(key_length), Ok(value_length)) =
                (key_length.parse::<usize>(), value_length.parse::<usize>())
            else {
                return;
            };
            let mut key = vec![0; key_length];
            let mut value = vec![0; value_length];
            if input.read_exact(&mut key).is_err() || input.read_exact(&mut value).is_err() {
                return;
            }
            if let (Ok(k), Ok(v)) = (std::str::from_utf8(&key), std::str::from_utf8(&value)) {
                std::env::set_var(k, v);
            }
            continue;
        }
        let [kind, name, expansion, attribute_length, item_length] = words.as_slice() else { return };
        let (Ok(expansion), Ok(attribute_length), Ok(item_length)) =
            (expansion.parse::<u64>(), attribute_length.parse::<usize>(), item_length.parse::<usize>())
        else {
            return;
        };
        let mut attribute = vec![0; attribute_length];
        let mut item = vec![0; item_length];
        if input.read_exact(&mut attribute).is_err() || input.read_exact(&mut item).is_err() {
            return;
        }
        let (status, text) = match expand(kind, name, expansion, &attribute, &item) {
            Ok(text) => ("ok", text),
            Err(text) => ("error", text),
        };
        if write!(output, "{status} {}\n{text}", text.len()).is_err() || output.flush().is_err() {
            return;
        }
    }
}
"#;

/// Compiles host libraries with rustc, as Cargo would for a procedural macro's dependencies.
struct HostBuild<'a> {
    graph: &'a Graph,
    scripts: &'a HashMap<String, Output>,
    rustc: String,
    rustc_version: String,
    deps: PathBuf,
    sources: PathBuf,
    built: HashMap<String, PathBuf>,
    native_built: HashMap<String, PathBuf>,
    definitions: HashMap<String, Vec<MacroDef>>,
    shim: Option<PathBuf>,
    probe: Option<PathBuf>,
    proc_macro2: Option<String>,
    native: BTreeSet<(String, String)>,
}

fn pm2_patch_version(version: &str) -> Option<(u32, u32, u32)> {
    let mut parts = version.split('.');
    let major = parts.next()?.parse().ok()?;
    let minor = parts.next()?.parse().ok()?;
    let patch = parts.next()?.split(['-', '+']).next()?.parse().ok()?;
    Some((major, minor, patch))
}

impl HostBuild<'_> {
    fn rustc(&self) -> Command {
        let mut command = Command::new(&self.rustc);
        command.args([
            "--cap-lints",
            "allow",
            "-C",
            "opt-level=1",
            "-C",
            "debuginfo=0",
            "-L",
        ]);
        command.arg(format!("dependency={}", self.deps.display()));
        command
    }

    fn run(mut command: Command, what: &str) -> Result<(), String> {
        let output = command
            .output()
            .map_err(|e| format!("cannot run rustc for {what}: {e}"))?;
        if !output.status.success() {
            return Err(format!(
                "rustc could not compile {what} for the host:\n{}",
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        Ok(())
    }

    fn is_path_package(id: &str) -> bool {
        id.starts_with("path+")
    }

    fn compile_probe(&mut self) -> Result<PathBuf, String> {
        if let Some(path) = &self.probe {
            return Ok(path.clone());
        }
        let hash = digest(&[&self.rustc_version, PROBE]);
        let source = self.sources.join(format!("danger_pm_probe-{hash}.rs"));
        let probe = self.deps.join(format!(
            "{}danger_pm_probe-{hash}{}",
            std::env::consts::DLL_PREFIX,
            std::env::consts::DLL_SUFFIX
        ));
        if !probe.exists() {
            std::fs::write(&source, PROBE)
                .map_err(|e| format!("cannot write {}: {e}", source.display()))?;
            let mut command = self.rustc();
            command.args([
                "--crate-type",
                "proc-macro",
                "--crate-name",
                "danger_pm_probe",
                "--edition",
                "2021",
            ]);
            command
                .arg("-C")
                .arg(format!("metadata={hash}"))
                .arg("-C")
                .arg(format!("extra-filename=-{hash}"));
            command.arg("--out-dir").arg(&self.deps);
            command.arg(&source);
            Self::run(command, "Danger's proc-macro export probe")?;
        }
        self.probe = Some(probe.clone());
        Ok(probe)
    }

    /// Runs a dependency's `build.rs` for the host when Cargo's check skipped it
    /// (for example when workspace-wide feature unification enables a dep like
    /// `bitflags/serde -> serde_core` that the selected member doesn't build).
    fn run_host_build_script(
        &self,
        package: &Package,
        build_rs: &Path,
        features: &[String],
    ) -> Result<Output, String> {
        let out_dir = self
            .deps
            .join(format!("build-{}-{}-out", package.name, package.version));
        std::fs::create_dir_all(&out_dir)
            .map_err(|e| format!("cannot create {}: {e}", out_dir.display()))?;
        let bin = self
            .deps
            .join(format!("build-{}-{}", package.name, package.version));
        if !bin.exists() {
            let mut compile = self.rustc();
            compile
                .args(["--crate-type", "bin", "--edition", "2021", "-o"])
                .arg(&bin)
                .arg(build_rs);
            Self::run(compile, &format!("{} build script", package.name))?;
        }
        let host_triple = self
            .rustc_version
            .lines()
            .find_map(|line| line.strip_prefix("host: ").map(|s| s.trim().to_string()))
            .unwrap_or_default();
        let mut run = Command::new(&bin);
        run.current_dir(&package.dir)
            .env("OUT_DIR", &out_dir)
            .env("RUSTC", &self.rustc)
            .env("HOST", &host_triple)
            .env("TARGET", &host_triple)
            .env("OPT_LEVEL", "0")
            .env("DEBUG", "true")
            .env("PROFILE", "debug")
            .envs(package_env(
                package,
                &package.name.replace('-', "_"),
                &package.dir,
            ));
        for feat in features {
            let key = format!(
                "CARGO_FEATURE_{}",
                feat.to_ascii_uppercase().replace('-', "_")
            );
            run.env(key, "1");
        }
        let stdout = run
            .output()
            .map_err(|e| format!("cannot run build script for {}: {e}", package.name))?;
        if !stdout.status.success() {
            return Err(format!(
                "build script for {} failed: {}",
                package.name,
                String::from_utf8_lossy(&stdout.stderr)
            ));
        }
        let mut output = Output {
            out_dir: Some(out_dir),
            ..Output::default()
        };
        for line in String::from_utf8_lossy(&stdout.stdout).lines() {
            let rest = line
                .strip_prefix("cargo::")
                .or_else(|| line.strip_prefix("cargo:"));
            if let Some(cfg) = rest.and_then(|s| s.strip_prefix("rustc-cfg=")) {
                output.cfgs.push(cfg.to_string());
            } else if let Some(env_pair) = rest.and_then(|s| s.strip_prefix("rustc-env=")) {
                if let Some((k, v)) = env_pair.split_once('=') {
                    output.env.push((k.to_string(), v.to_string()));
                }
            }
        }
        Ok(output)
    }

    /// Compiles one package's library, its dependencies already compiled, and returns its rlib.
    fn library(&mut self, id: &str, macro_crates: &HashSet<String>) -> Result<PathBuf, String> {
        if let Some(path) = self.built.get(id) {
            return Ok(path.clone());
        }
        let package = self.graph.package(id)?.clone();
        let lib = package
            .lib
            .clone()
            .ok_or_else(|| format!("{} has no library", package.name))?;
        let is_proc_macro2 = self.proc_macro2.as_deref() == Some(id);
        let is_macro_crate = macro_crates.contains(id);
        let mut features: Vec<String> = self.graph.node(id).features;
        if is_proc_macro2 {
            features.retain(|feature| feature != "proc-macro" && feature != "nightly");
        }
        let mut output = self.scripts.get(id).cloned().unwrap_or_default();
        if package.has_build_script && output.out_dir.is_none() {
            let build_rs = package.dir.join("build.rs");
            if build_rs.is_file() {
                if let Ok(ran) = self.run_host_build_script(&package, &build_rs, &features) {
                    output = ran;
                }
            }
        }
        let cfgs = if is_proc_macro2 {
            vec!["span_locations".to_string()]
        } else {
            output.cfgs.clone()
        };
        let uses_shim = is_macro_crate || (!is_proc_macro2 && self.shim.is_some());
        let mut externs = Vec::new();
        for dep in self.graph.normal_deps(id) {
            let rlib = if macro_crates.contains(&dep.package) {
                self.native(&dep.package, macro_crates)?
            } else {
                self.built.get(&dep.package).cloned().ok_or_else(|| {
                    format!(
                        "{} is compiled before its dependency {}",
                        package.name, dep.package
                    )
                })?
            };
            externs.push((dep.extern_name, rlib));
        }
        if uses_shim {
            externs.push((
                "proc_macro".to_string(),
                self.shim
                    .clone()
                    .ok_or("no proc-macro2 is compiled to stand in for proc_macro")?,
            ));
        }
        let probe = if is_macro_crate {
            Some(self.compile_probe()?)
        } else {
            None
        };
        let mut key = vec![
            id.to_string(),
            lib.edition.clone(),
            self.rustc_version.clone(),
            HYGIENE_PATCH
                .iter()
                .map(|(_, patched)| *patched)
                .collect::<String>(),
        ];
        if let Some(probe_path) = &probe {
            key.push(PROBE.to_string());
            key.push(probe_path.display().to_string());
        }
        key.extend(features.iter().cloned());
        key.extend(cfgs.iter().cloned());
        key.extend(
            externs
                .iter()
                .map(|(name, path)| format!("{name}={}", path.display())),
        );
        let hash = digest(&key.iter().map(String::as_str).collect::<Vec<_>>());
        let rlib = self.deps.join(format!("lib{}-{hash}.rlib", lib.crate_name));
        let exports_path = self
            .deps
            .join(format!("lib{}-{hash}.exports", lib.crate_name));
        let needs_build = !rlib.exists()
            || (is_macro_crate && !exports_path.exists())
            || Self::is_path_package(id);
        if needs_build {
            let root = if is_macro_crate {
                let copy = self
                    .sources
                    .join(format!("{}-{}-{hash}", package.name, package.version));
                if copy.exists() {
                    let _ = std::fs::remove_dir_all(&copy);
                }
                copy_package(&package.dir, &copy)?;
                let relative = lib
                    .root
                    .strip_prefix(&package.dir)
                    .map_err(|_| format!("{}'s root is outside its folder", package.name))?;
                let copy_root = copy.join(relative);
                instrument_package_sources(&copy, &copy_root, true)?;
                copy_root
            } else if is_proc_macro2 {
                let copy = self
                    .sources
                    .join(format!("{}-{}", package.name, package.version));
                copy_package(&package.dir, &copy)?;
                let fallback = copy.join("src").join("fallback.rs");
                let text = std::fs::read_to_string(&fallback)
                    .map_err(|e| format!("cannot read {}: {e}", fallback.display()))?;
                std::fs::write(&fallback, patch_proc_macro2(&text, &package.version)?)
                    .map_err(|e| format!("cannot write {}: {e}", fallback.display()))?;
                let relative = lib
                    .root
                    .strip_prefix(&package.dir)
                    .map_err(|_| format!("{}'s root is outside its folder", package.name))?;
                copy.join(relative)
            } else {
                lib.root.clone()
            };
            let mut command = self.rustc();
            command.args([
                "--crate-type",
                "rlib",
                "--crate-name",
                &lib.crate_name,
                "--edition",
                &lib.edition,
            ]);
            command
                .arg("-C")
                .arg(format!("metadata={hash}"))
                .arg("-C")
                .arg(format!("extra-filename=-{hash}"));
            command.arg("--out-dir").arg(&self.deps);
            for feature in &features {
                command.arg("--cfg").arg(format!("feature=\"{feature}\""));
            }
            for cfg in &cfgs {
                command.arg("--cfg").arg(cfg);
            }
            for (name, path) in &externs {
                command
                    .arg("--extern")
                    .arg(format!("{name}={}", path.display()));
            }
            let exports_tmp = is_macro_crate.then(|| {
                self.deps.join(format!(
                    "lib{}-{hash}.exports.tmp.{}",
                    lib.crate_name,
                    std::process::id()
                ))
            });
            if let (Some(probe_path), Some(tmp)) = (&probe, &exports_tmp) {
                std::fs::write(tmp, "")
                    .map_err(|e| format!("cannot create {}: {e}", tmp.display()))?;
                command
                    .arg("--extern")
                    .arg(format!("__danger_pm={}", probe_path.display()));
                command.env("DANGER_PM_EXPORTS", tmp);
            }
            command.envs(package_env(&package, &lib.crate_name, &package.dir));
            if let Some(out_dir) = &output.out_dir {
                command.env("OUT_DIR", out_dir);
            }
            command.envs(output.env.iter().cloned());
            command.arg(&root);
            let result = Self::run(command, &package.name);
            if let Some(tmp) = exports_tmp {
                match result {
                    Ok(()) => std::fs::rename(&tmp, &exports_path)
                        .map_err(|e| format!("cannot save {}: {e}", exports_path.display()))?,
                    Err(err) => {
                        let _ = std::fs::remove_file(&tmp);
                        return Err(err);
                    }
                }
            } else {
                result?;
            }
        }
        if is_macro_crate {
            let text = std::fs::read_to_string(&exports_path)
                .map_err(|e| format!("cannot read {}: {e}", exports_path.display()))?;
            let found = parse_exports_tsv(&text)?;
            self.definitions.insert(id.to_string(), found);
        }
        for library in &output.linked_libs {
            self.native.insert(("-l".to_string(), library.clone()));
        }
        for path in &output.linked_paths {
            self.native.insert(("-L".to_string(), path.clone()));
        }
        self.built.insert(id.to_string(), rlib.clone());
        Ok(rlib)
    }

    /// Whether a package reaches a procedural macro crate or proc-macro2, so the shim's build of it
    /// differs from rustc's own.
    fn reaches_macros(&self, id: &str, macro_crates: &HashSet<String>) -> bool {
        self.graph.closure(id).iter().any(|(found, _)| {
            macro_crates.contains(found) || self.proc_macro2.as_deref() == Some(found.as_str())
        })
    }

    /// Compiles a package as rustc itself would, against the toolchain's `proc_macro`, and returns
    /// its rlib, or for a procedural macro crate its dylib. A host library that derives with a
    /// macro crate needs the real macro, which the instrumented rlib no longer exports.
    fn native(&mut self, id: &str, macro_crates: &HashSet<String>) -> Result<PathBuf, String> {
        if let Some(path) = self.native_built.get(id) {
            return Ok(path.clone());
        }
        if !self.reaches_macros(id, macro_crates) {
            return self.library(id, macro_crates);
        }
        let package = self.graph.package(id)?.clone();
        let lib = package
            .lib
            .clone()
            .ok_or_else(|| format!("{} has no library", package.name))?;
        let features: Vec<String> = self.graph.node(id).features;
        let output = self.scripts.get(id).cloned().unwrap_or_default();
        let mut externs = Vec::new();
        for dep in self.graph.normal_deps(id) {
            let path = self.native(&dep.package, macro_crates)?;
            externs.push((dep.extern_name, path));
        }
        let kind = if lib.is_proc_macro {
            "proc-macro"
        } else {
            "rlib"
        };
        let mut key = vec![
            "native".to_string(),
            id.to_string(),
            kind.to_string(),
            lib.edition.clone(),
            self.rustc_version.clone(),
        ];
        key.extend(features.iter().cloned());
        key.extend(output.cfgs.iter().cloned());
        key.extend(
            externs
                .iter()
                .map(|(name, path)| format!("{name}={}", path.display())),
        );
        let hash = digest(&key.iter().map(String::as_str).collect::<Vec<_>>());
        let path = if lib.is_proc_macro {
            self.deps.join(format!(
                "{}{}-{hash}{}",
                std::env::consts::DLL_PREFIX,
                lib.crate_name,
                std::env::consts::DLL_SUFFIX
            ))
        } else {
            self.deps.join(format!("lib{}-{hash}.rlib", lib.crate_name))
        };
        if !path.exists() || Self::is_path_package(id) {
            let mut command = self.rustc();
            command.args([
                "--crate-type",
                kind,
                "--crate-name",
                &lib.crate_name,
                "--edition",
                &lib.edition,
            ]);
            command
                .arg("-C")
                .arg(format!("metadata={hash}"))
                .arg("-C")
                .arg(format!("extra-filename=-{hash}"));
            command.arg("--out-dir").arg(&self.deps);
            if lib.is_proc_macro {
                command.args(["--extern", "proc_macro"]);
            }
            for feature in &features {
                command.arg("--cfg").arg(format!("feature=\"{feature}\""));
            }
            for cfg in &output.cfgs {
                command.arg("--cfg").arg(cfg);
            }
            for (name, extern_path) in &externs {
                command
                    .arg("--extern")
                    .arg(format!("{name}={}", extern_path.display()));
            }
            command.envs(package_env(&package, &lib.crate_name, &package.dir));
            if let Some(out_dir) = &output.out_dir {
                command.env("OUT_DIR", out_dir);
            }
            command.envs(output.env.iter().cloned());
            command.arg(&lib.root);
            Self::run(command, &format!("{} as rustc's own {kind}", package.name))?;
        }
        self.native_built.insert(id.to_string(), path.clone());
        Ok(path)
    }

    fn compile_shim(&mut self) -> Result<(), String> {
        let proc_macro2 = self
            .proc_macro2
            .clone()
            .ok_or("no proc-macro2 in the lock to stand in for proc_macro")?;
        let rlib = self
            .built
            .get(&proc_macro2)
            .cloned()
            .ok_or("proc-macro2 is not compiled")?;
        let version = self
            .graph
            .package(&proc_macro2)
            .map(|p| p.version.as_str())
            .unwrap_or("");
        let parsed = pm2_patch_version(version);
        let mut shim_cfgs = Vec::new();
        if parsed.is_some_and(|v| v >= (1, 0, 72)) {
            shim_cfgs.push("pm2_byte_range");
        }
        if parsed.is_some_and(|v| v >= (1, 0, 79)) {
            shim_cfgs.push("pm2_c_string");
        }
        if parsed.is_some_and(|v| v >= (1, 0, 95)) {
            shim_cfgs.push("pm2_file");
        }
        let cfgs_key = shim_cfgs.join(",");
        let hash = digest(&[
            &rlib.display().to_string(),
            &self.rustc_version,
            &cfgs_key,
            SHIM,
        ]);
        let source = self.sources.join(format!("danger_proc_macro-{hash}.rs"));
        let shim = self.deps.join(format!("libdanger_proc_macro-{hash}.rlib"));
        if !shim.exists() {
            std::fs::write(&source, SHIM)
                .map_err(|e| format!("cannot write {}: {e}", source.display()))?;
            let mut command = self.rustc();
            command.args([
                "--crate-type",
                "rlib",
                "--crate-name",
                "danger_proc_macro",
                "--edition",
                "2021",
            ]);
            command
                .arg("-C")
                .arg(format!("metadata={hash}"))
                .arg("-C")
                .arg(format!("extra-filename=-{hash}"));
            command.arg("--out-dir").arg(&self.deps);
            for cfg in &shim_cfgs {
                command.arg("--cfg").arg(cfg);
            }
            command
                .arg("--extern")
                .arg(format!("proc_macro2={}", rlib.display()));
            command.arg(&source);
            Self::run(command, "Danger's proc_macro")?;
        }
        self.shim = Some(shim);
        Ok(())
    }

    fn expander(&self, id: &str, definitions: &[MacroDef], rlib: &Path) -> Result<PathBuf, String> {
        let package = self.graph.package(id)?;
        let crate_name = package
            .lib
            .as_ref()
            .map(|lib| lib.crate_name.clone())
            .unwrap_or_default();
        let arms: String = definitions
            .iter()
            .map(|definition| {
                let arguments = if definition.kind == MacroKind::Attribute {
                    "attribute, item"
                } else {
                    "item"
                };
                format!(
                    "        ({:?}, {:?}) => Some({crate_name}::{}({arguments})),\n",
                    definition.kind.word(),
                    definition.name,
                    definition.function
                )
            })
            .collect();
        let source = EXPANDER.replace("{arms}", &arms).replace(
            "{{crate}}",
            &format!("{} {}", package.name, package.version),
        );
        let native: Vec<String> = self
            .native
            .iter()
            .map(|(flag, value)| format!("{flag}{value}"))
            .collect();
        let shim = self
            .shim
            .clone()
            .ok_or("no proc-macro2 is compiled to stand in for proc_macro")?;
        let hash = digest(&[
            &source,
            &rlib.display().to_string(),
            &shim.display().to_string(),
            &native.join(" "),
        ]);
        let program = self.deps.join(format!("expand-{crate_name}-{hash}"));
        if program.exists() && !Self::is_path_package(id) {
            return Ok(program);
        }
        let main = self.sources.join(format!("expand-{crate_name}-{hash}.rs"));
        std::fs::write(&main, source)
            .map_err(|e| format!("cannot write {}: {e}", main.display()))?;
        let mut command = self.rustc();
        command.args([
            "--crate-type",
            "bin",
            "--crate-name",
            "danger_expand",
            "--edition",
            "2021",
            "-o",
        ]);
        command.arg(&program);
        command
            .arg("--extern")
            .arg(format!("proc_macro={}", shim.display()));
        command
            .arg("--extern")
            .arg(format!("{crate_name}={}", rlib.display()));
        for (flag, value) in &self.native {
            command.arg(flag).arg(value);
        }
        command.arg(&main);
        Self::run(command, &format!("the expander of {}", package.name))?;
        Ok(program)
    }
}

fn rustc_version(rustc: &str) -> Result<String, String> {
    let output = Command::new(rustc)
        .arg("-vV")
        .output()
        .map_err(|e| format!("cannot run {rustc}: {e}"))?;
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Builds an expander for each procedural macro crate, in `work/host`.
pub fn build(
    graph: &Graph,
    scripts: &HashMap<String, Output>,
    work: &Path,
    macro_packages: &[String],
) -> Result<HashMap<String, MacroCrate>, String> {
    if macro_packages.is_empty() {
        return Ok(HashMap::new());
    }
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let rustc_version = rustc_version(&rustc)?;
    let deps = work.join("host").join("deps");
    let sources = work.join("host").join("src");
    for dir in [&deps, &sources] {
        std::fs::create_dir_all(dir)
            .map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    }
    let proc_macro2 = graph
        .packages
        .values()
        .filter(|package| package.name == "proc-macro2")
        .map(|package| package.id.clone())
        .max();
    let mut roots: Vec<String> = proc_macro2.iter().cloned().collect();
    roots.extend(macro_packages.iter().cloned());
    let order = graph.in_dependency_order(&roots);
    let mut macro_crates = HashSet::new();
    for id in &order {
        let package = graph.package(id)?;
        if package.lib.as_ref().is_some_and(|lib| lib.is_proc_macro) {
            macro_crates.insert(id.clone());
        }
    }
    let mut host = HostBuild {
        graph,
        scripts,
        rustc,
        rustc_version,
        deps,
        sources,
        built: HashMap::new(),
        native_built: HashMap::new(),
        definitions: HashMap::new(),
        shim: None,
        probe: None,
        proc_macro2,
        native: BTreeSet::new(),
    };
    for id in order {
        host.library(&id, &macro_crates)?;
        if host.proc_macro2.as_deref() == Some(id.as_str()) {
            host.compile_shim()?;
        }
    }
    let mut crates = HashMap::new();
    for id in macro_packages {
        let rlib = host
            .built
            .get(id)
            .cloned()
            .ok_or_else(|| format!("{id} was not compiled"))?;
        let found = host.definitions.remove(id).unwrap_or_default();
        let expander = host.expander(id, &found, &rlib)?;
        crates.insert(
            id.clone(),
            MacroCrate {
                definitions: found,
                expander,
            },
        );
    }
    Ok(crates)
}

#[cfg(test)]
mod tests {
    use super::{
        instrument_proc_macro_attrs, parse_exports_tsv, patch_proc_macro2, MacroDef, MacroKind,
        HYGIENE_PATCH, PROBE, SHIM,
    };
    use std::process::Command;

    #[test]
    fn host_library_deriving_with_a_macro_crate_links_rustcs_own_macro() {
        use super::super::metadata::{Graph, Selection, TargetPlatform};
        use std::collections::{BTreeSet, HashMap, HashSet};
        let dir = std::env::temp_dir().join(format!("danger-host-native-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let crates = [
            ("mac", "[lib]\nproc-macro = true\n", "extern crate proc_macro;\nuse proc_macro::TokenStream;\n#[proc_macro_derive(Hello)]\npub fn hello(_: TokenStream) -> TokenStream { \"impl Named for Thing { const NAME: &'static str = \\\"thing\\\"; }\".parse().unwrap() }\n"),
            ("model", "[dependencies]\nmac = { path = \"../mac\" }\n", "pub trait Named { const NAME: &'static str; }\n#[derive(mac::Hello)]\npub struct Thing;\n"),
            ("outer", "[lib]\nproc-macro = true\n[dependencies]\nmodel = { path = \"../model\" }\n", "extern crate proc_macro;\n"),
        ];
        for (name, extra, source) in crates {
            std::fs::create_dir_all(dir.join(name).join("src")).unwrap();
            std::fs::write(dir.join(name).join("src/lib.rs"), source).unwrap();
            std::fs::write(
                dir.join(name).join("Cargo.toml"),
                format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n{extra}\n[workspace]\n"),
            )
            .unwrap();
        }
        let graph = Graph::load(
            &dir.join("outer/Cargo.toml"),
            &dir,
            &Selection::default(),
            TargetPlatform::X86_64_LINUX,
        )
        .unwrap();
        let id = |name: &str| {
            graph
                .packages
                .values()
                .find(|p| p.name == name)
                .unwrap()
                .id
                .clone()
        };
        let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
        let scripts = HashMap::new();
        let mut host = super::HostBuild {
            graph: &graph,
            scripts: &scripts,
            rustc_version: super::rustc_version(&rustc).unwrap(),
            rustc,
            deps: dir.join("host/deps"),
            sources: dir.join("host/src"),
            built: HashMap::new(),
            native_built: HashMap::new(),
            definitions: HashMap::new(),
            shim: None,
            probe: None,
            proc_macro2: None,
            native: BTreeSet::new(),
        };
        std::fs::create_dir_all(&host.deps).unwrap();
        std::fs::create_dir_all(&host.sources).unwrap();
        let macro_crates: HashSet<String> = [id("mac"), id("outer")].into_iter().collect();
        let rlib = host.library(&id("model"), &macro_crates).unwrap();
        assert!(rlib.is_file());
        let dylib = &host.native_built[&id("mac")];
        assert!(
            dylib
                .extension()
                .is_some_and(|ext| ext == std::env::consts::DLL_EXTENSION),
            "{}",
            dylib.display()
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn patches_proc_macro2_for_hygiene_or_refuses() {
        let original: String = HYGIENE_PATCH
            .iter()
            .map(|(original, _)| format!("{original}\n"))
            .collect();
        let patched = patch_proc_macro2(&original, "1.0.107").unwrap();
        assert!(patched.contains("Span { lo: 0, hi: 1 }"));
        assert!(patched.contains("fn is_mixed_site"));
        assert!(patch_proc_macro2(&patched, "1.0.107").is_err());
        assert!(patch_proc_macro2("", "9.0.0")
            .unwrap_err()
            .contains("refused"));
    }

    #[test]
    fn instruments_top_level_and_macro_rules_proc_macros_without_touching_fn_bodies() {
        let text = "//! Crate doc.\n#![allow(unused)]\n\
            macro_rules! impl_macros {\n\
                ($($name:ident)*) => {$(\n\
                    #[proc_macro]\n\
                    pub fn $name(input: TokenStream) -> TokenStream { input }\n\
                )*};\n\
            }\n\
            #[cfg_attr(feature = \"a\", proc_macro_derive(Foo, attributes(foo)))]\n\
            pub fn derive_foo(input: TokenStream) -> TokenStream {\n\
                let _ = stringify!(#[proc_macro]);\n\
                input\n\
            }\n\
            mod inner { #[proc_macro] fn untouched() {} }\n";
        let rewritten = instrument_proc_macro_attrs(text, true).unwrap();
        assert!(rewritten.starts_with("//! Crate doc.\n#![allow(unused)]\n#[allow(unused_extern_crates)] extern crate __danger_pm;\n"));
        assert!(rewritten.contains("#[::__danger_pm::bang]"));
        assert!(rewritten
            .contains("#[cfg_attr(feature = \"a\", ::__danger_pm::derive(Foo, attributes(foo)))]"));
        assert!(rewritten.contains("stringify!(#[proc_macro])"));
        assert!(rewritten.contains("mod inner { #[proc_macro] fn untouched() {} }"));
    }

    #[test]
    fn shim_exposes_proc_macro_span_start_end_and_punct_eq_char() {
        assert!(SHIM.contains("pub fn start(&self) -> Span"));
        assert!(SHIM.contains("pub fn end(&self) -> Span"));
        assert!(SHIM.contains("pub fn line(&self) -> usize"));
        assert!(SHIM.contains("pub fn column(&self) -> usize"));
        assert!(SHIM.contains("impl PartialEq<char> for Punct"));
        assert!(SHIM.contains("impl From<TokenStream> for proc_macro2::TokenStream"));
        assert!(SHIM.contains("impl From<proc_macro2::TokenStream> for TokenStream"));
    }

    #[test]
    fn probe_discovers_macro_rules_and_cfg_gated_proc_macro_exports() {
        let dir = std::env::temp_dir().join(format!("danger-pm-probe-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let probe_rs = dir.join("probe.rs");
        std::fs::write(&probe_rs, PROBE).unwrap();
        let probe_dylib = dir.join(format!(
            "{}danger_pm_probe{}",
            std::env::consts::DLL_PREFIX,
            std::env::consts::DLL_SUFFIX
        ));
        let status = Command::new("rustc")
            .args([
                "--crate-type",
                "proc-macro",
                "--crate-name",
                "danger_pm_probe",
                "--edition",
                "2021",
                "-o",
            ])
            .arg(&probe_dylib)
            .arg(&probe_rs)
            .status()
            .unwrap();
        assert!(status.success(), "probe failed to compile");

        let sample = r#"#![allow(unused)]
pub struct TokenStream;

macro_rules! impl_macros {
    ($($name:ident)*) => {$(
        #[proc_macro]
        pub fn $name(input: TokenStream) -> TokenStream { input }
    )*};
}

impl_macros![date datetime offset];

macro_rules! derive_one {
    ($trait:ident => $outer:ident) => {
        #[proc_macro_derive($trait, attributes(zerocopy))]
        pub fn $outer(input: TokenStream) -> TokenStream { input }
    };
}

derive_one!(KnownLayout => derive_known_layout);

#[cfg(feature = "enabled")]
#[proc_macro]
pub fn active_fn(input: TokenStream) -> TokenStream { input }

#[cfg(feature = "disabled")]
#[proc_macro]
pub fn inactive_fn(input: TokenStream) -> TokenStream { input }

#[proc_macro_attribute]
#[cfg(feature = "disabled")]
pub fn inactive_after_attr(_a: TokenStream, item: TokenStream) -> TokenStream { item }
"#;
        let instrumented = instrument_proc_macro_attrs(sample, true).unwrap();
        let sample_rs = dir.join("sample.rs");
        std::fs::write(&sample_rs, instrumented).unwrap();
        let exports = dir.join("exports.tsv");
        std::fs::write(&exports, "").unwrap();
        let rlib = dir.join("libsample.rlib");

        let output = Command::new("rustc")
            .args([
                "--crate-type",
                "rlib",
                "--crate-name",
                "sample",
                "--edition",
                "2021",
                "--cfg",
                "feature=\"enabled\"",
                "-o",
            ])
            .arg(&rlib)
            .arg("--extern")
            .arg(format!("__danger_pm={}", probe_dylib.display()))
            .env("DANGER_PM_EXPORTS", &exports)
            .arg(&sample_rs)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "sample failed to compile:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );

        let parsed = parse_exports_tsv(&std::fs::read_to_string(&exports).unwrap()).unwrap();
        assert_eq!(
            parsed,
            vec![
                MacroDef {
                    kind: MacroKind::Bang,
                    name: "date".into(),
                    function: "date".into(),
                    helpers: vec![]
                },
                MacroDef {
                    kind: MacroKind::Bang,
                    name: "datetime".into(),
                    function: "datetime".into(),
                    helpers: vec![]
                },
                MacroDef {
                    kind: MacroKind::Bang,
                    name: "offset".into(),
                    function: "offset".into(),
                    helpers: vec![]
                },
                MacroDef {
                    kind: MacroKind::Derive,
                    name: "KnownLayout".into(),
                    function: "derive_known_layout".into(),
                    helpers: vec!["zerocopy".into()]
                },
                MacroDef {
                    kind: MacroKind::Bang,
                    name: "active_fn".into(),
                    function: "active_fn".into(),
                    helpers: vec![]
                },
            ]
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
