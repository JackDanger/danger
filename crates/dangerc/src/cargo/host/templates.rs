//! Embedded Rust source templates for proc-macro export probing, the `proc_macro` shim,
//! `proc-macro2` hygiene patching, and the host expander binary.

pub(super) const PROBE: &str = r##"extern crate proc_macro;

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

pub(super) const SHIM: &str = r#"use std::ffi::CStr;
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
pub(super) const HYGIENE_PATCH: [(&str, &str); 5] = [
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

pub(super) const EXPANDER: &str = r#"use std::io::{BufRead, Read, Write};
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

