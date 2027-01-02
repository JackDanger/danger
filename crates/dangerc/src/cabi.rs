//! `danger build FILE.dg --functions`: the program's pure functions as a freestanding object or
//! static archive with a C ABI, and a C header for it. A host links it with `cc` alone.
//!
//! The functions are what `danger emit --functions` writes, the same text the checker read, compiled
//! as a `#![no_std]` crate with `panic=abort` into one relocatable object that is sealed as `--lib`
//! seals its archive ([`crate::staticlib`]): every symbol is local but the exports. So the object has
//! no `_start`, no runtime to start, no allocator, and needs nothing of libc but `memcpy`, `memmove`,
//! `memset`, `memcmp` and `bcmp` ([`ALLOWED`]), which the build checks.
//!
//! Each exported function gets an `extern "C"` wrapper named `PREFIX` + its name, which converts the
//! C forms to the program's types and back:
//!
//! | Danger type | C type |
//! |---|---|
//! | `u8`..`u64`, `i8`..`i64`, `usize`, `isize`, `f32`, `f64`, `bool` | `uint8_t`..`int64_t`, `uintptr_t`, `intptr_t`, `float`, `double`, `bool` |
//! | a fieldless `enum E` | `PREFIX_E`, a `uint32_t`, with a `#define PREFIX_E_V` per variant |
//! | a `struct S` of named fields of these types | `PREFIX_S`, a C struct of the fields in order |
//! | `[T; N]` | a parameter `const T name[N]`; a result is the last parameter, `T out[N]`, and the function returns `void` |
//! | `&[T]` of scalars | a parameter `const T* name` and `size_t name_len` |
//! | `&mut [T]` of scalars | the same without the `const`: its writes reach the caller's items |
//! | `&[T; N]` / `&mut [T; N]` of scalars | a parameter `T name[N]` (`const` when not `mut`); the wrapper hands the caller's items over, and a `&mut`'s writes reach them |
//!
//! The header's numbers (array lengths, the discriminants, the integer constants, each struct's size,
//! alignment and field offsets) are worked out by rustc: they are a `#[used]` array in the object's
//! `.danger.cabi` section, which the build reads back, so the header says what the object does. Each
//! struct's layout is then a `_Static_assert` in the header, which fails a C compiler whose layout
//! differs.
//!
//! A panic (an index out of bounds, an overflow, a division by zero, an `assert!`) and an enum value
//! from C that names no variant run a trap instruction (`brk #0x3e8` on aarch64, `ud2` on x86-64), as
//! `__builtin_trap()` does: nothing unwinds into the caller and nothing of libc is called.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::ast::{Program, RustItem};
use crate::backend::Target;
use crate::lexer::{render, Kind, Token};

mod decisions;
pub use decisions::tests as decision_tests;

/// The undefined symbols an object may have: what a C compiler may call from any function too.
pub const ALLOWED: [&str; 5] = ["memcpy", "memmove", "memset", "memcmp", "bcmp"];

/// The section whose `u64`s the header's numbers are read from.
const SECTION: &str = ".danger.cabi";

/// A struct's fields, each with the tokens of its type.
type Fields = Vec<(String, Vec<Token>)>;

/// What `danger build --functions` writes: an object, or an archive of that one object.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Emit {
    Object,
    Archive,
}

impl Emit {
    pub fn parse(name: &str) -> Result<Emit, String> {
        match name {
            "obj" | "object" => Ok(Emit::Object),
            "staticlib" | "lib" => Ok(Emit::Archive),
            other => Err(format!("--emit takes obj or staticlib, not `{other}`")),
        }
    }
}

pub struct Request<'a> {
    pub program: &'a Program,
    /// The `.dg` file as the user named it, for messages.
    pub display: &'a str,
    /// The stamp line of [`crate`]'s emits, for the header.
    pub stamp: String,
    pub prefix: String,
    /// `--export`: the functions to export, or every `pub fn` with a C form.
    pub exports: Option<Vec<String>>,
    pub emit: Emit,
    pub target: Target,
    pub variants: &'a [String],
    pub release: bool,
    /// `--panic refuse`: the build fails if any panic survives optimization, instead of trapping.
    pub refuse_panics: bool,
    pub target_cpu: Option<&'a str>,
    /// Where the crate is compiled.
    pub work: PathBuf,
    /// Where the protected standard library is kept ([`crate::protect`]).
    pub shared: PathBuf,
    pub output: PathBuf,
    pub verbose: bool,
}

/// What the build wrote.
pub struct Built {
    pub exports: Vec<String>,
    pub header: PathBuf,
    pub protected: bool,
}

/// The triple of `target` on Linux, with glibc's name (the object uses no libc).
pub fn triple(target: Target) -> &'static str {
    match target {
        Target::X86_64 => "x86_64-unknown-linux-gnu",
        Target::Aarch64 => "aarch64-unknown-linux-gnu",
        Target::Riscv64 => "riscv64gc-unknown-linux-gnu",
    }
}

/// `PREFIX` by default: the file's stem, made a C identifier, and `_`.
pub fn default_prefix(stem: &str) -> String {
    let mut prefix: String = stem.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
    if prefix.starts_with(|c: char| c.is_ascii_digit()) {
        prefix.insert(0, '_');
    }
    prefix.push('_');
    prefix
}

// ---------------------------------------------------------------------------------------------
// The program's types, as far as C has them.

#[derive(Clone, Debug)]
enum Ty {
    /// The Rust name and the C name.
    Scalar(&'static str, &'static str),
    Array(Box<Ty>, String),
    Struct(String),
    Enum(String),
    Unit,
}

const SCALARS: [(&str, &str); 14] = [
    ("u8", "uint8_t"),
    ("u16", "uint16_t"),
    ("u32", "uint32_t"),
    ("u64", "uint64_t"),
    ("i8", "int8_t"),
    ("i16", "int16_t"),
    ("i32", "int32_t"),
    ("i64", "int64_t"),
    ("usize", "uintptr_t"),
    ("isize", "intptr_t"),
    ("f32", "float"),
    ("f64", "double"),
    ("bool", "bool"),
    ("char", ""),
];

fn scalar(name: &str) -> Option<(&'static str, &'static str)> {
    SCALARS.iter().find(|(r, c)| *r == name && !c.is_empty()).copied()
}

struct StructDecl {
    fields: Vec<(String, Ty)>,
}

struct EnumDecl {
    variants: Vec<String>,
}

/// The program's structs and enums that have a C form, and why each other one has none.
#[derive(Default)]
struct Types {
    structs: BTreeMap<String, StructDecl>,
    enums: BTreeMap<String, EnumDecl>,
    refused: BTreeMap<String, String>,
}

/// The tokens of an item after its attributes, visibility and qualifiers: the keyword, then the rest.
fn after_visibility(body: &[Token]) -> &[Token] {
    let mut i = 0;
    while i < body.len() {
        if body[i].is("pub") {
            i += 1;
            if body.get(i).is_some_and(|t| t.is("(")) {
                while i < body.len() && !body[i].is(")") {
                    i += 1;
                }
                i += 1;
            }
            continue;
        }
        break;
    }
    &body[i.min(body.len())..]
}

fn is_pub(body: &[Token]) -> bool {
    body.first().is_some_and(|t| t.is("pub")) && !body.get(1).is_some_and(|t| t.is("("))
}

/// Splits `tokens` at the commas outside any bracket.
fn split_top(tokens: &[Token], sep: &str) -> Vec<Vec<Token>> {
    let mut parts = vec![Vec::new()];
    let mut depth = 0i32;
    for t in tokens {
        if t.kind == Kind::Punct {
            match t.text.as_str() {
                "(" | "[" | "{" | "<" => depth += 1,
                ")" | "]" | "}" | ">" => depth -= 1,
                ">>" => depth -= 2,
                _ => {}
            }
        }
        if depth == 0 && t.is(sep) {
            parts.push(Vec::new());
        } else {
            parts.last_mut().unwrap().push(t.clone());
        }
    }
    if parts.last().is_some_and(|p| p.is_empty()) {
        parts.pop();
    }
    parts
}

/// The index of the bracket that closes the one at `open`.
fn closing(tokens: &[Token], open: usize) -> Option<usize> {
    let (o, c) = match tokens[open].text.as_str() {
        "(" => ("(", ")"),
        "[" => ("[", "]"),
        "{" => ("{", "}"),
        _ => return None,
    };
    let mut depth = 0;
    for (i, t) in tokens.iter().enumerate().skip(open) {
        if t.is(o) {
            depth += 1;
        } else if t.is(c) {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

/// Drops `#[..]` attributes from `tokens`.
fn without_attrs(tokens: &[Token]) -> Vec<Token> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        if tokens[i].is("#") && tokens.get(i + 1).is_some_and(|t| t.is("[")) {
            if let Some(end) = closing(tokens, i + 1) {
                i = end + 1;
                continue;
            }
        }
        out.push(tokens[i].clone());
        i += 1;
    }
    out
}

impl Types {
    fn of(items: &[&RustItem]) -> Types {
        let mut types = Types::default();
        let mut pending: Vec<(String, Fields)> = Vec::new();
        for item in items {
            let rest = after_visibility(&item.body);
            let Some(name) = rest.get(1).filter(|t| t.is_ident()).map(|t| t.text.clone()) else { continue };
            match item.keyword.as_str() {
                "enum" => match enum_decl(&rest[2..]) {
                    Ok(decl) => {
                        types.enums.insert(name, decl);
                    }
                    Err(why) => {
                        types.refused.insert(name, why);
                    }
                },
                "struct" => match struct_fields(&rest[2..]) {
                    Ok(fields) => pending.push((name, fields)),
                    Err(why) => {
                        types.refused.insert(name, why);
                    }
                },
                _ => {}
            }
        }
        // A struct's fields may name a struct declared after it: resolve until nothing changes.
        loop {
            let waiting: BTreeSet<String> = pending.iter().map(|(n, _)| n.clone()).collect();
            let before = pending.len();
            let mut later = Vec::new();
            let mut refused = Vec::new();
            for (name, fields) in pending {
                let mut resolved = Vec::new();
                let mut wait = false;
                let mut why = None;
                for (f, ty) in &fields {
                    match types.ty(ty) {
                        Ok(t) => resolved.push((f.clone(), t)),
                        Err(_) if ty.iter().any(|t| t.is_ident() && waiting.contains(&t.text) && t.text != name) => wait = true,
                        Err(w) => {
                            why = Some(format!("its field `{f}` is {w}"));
                            break;
                        }
                    }
                }
                match (why, wait) {
                    (Some(why), _) => refused.push((name, why)),
                    (None, true) => later.push((name, fields)),
                    (None, false) => {
                        types.structs.insert(name, StructDecl { fields: resolved });
                    }
                }
            }
            for (name, why) in refused {
                types.refused.insert(name, why);
            }
            if later.is_empty() {
                break;
            }
            if later.len() == before {
                for (name, _) in later {
                    types.refused.insert(name, "a struct whose fields have no C form".into());
                }
                break;
            }
            pending = later;
        }
        types
    }

    /// The C form of the type written `tokens`, or why it has none.
    fn ty(&self, tokens: &[Token]) -> Result<Ty, String> {
        let shown = || format!("`{}`", tidy(tokens));
        match tokens {
            [] => Ok(Ty::Unit),
            [one] if one.is_ident() => {
                if let Some((r, c)) = scalar(&one.text) {
                    return Ok(Ty::Scalar(r, c));
                }
                if self.structs.contains_key(&one.text) {
                    return Ok(Ty::Struct(one.text.clone()));
                }
                if self.enums.contains_key(&one.text) {
                    return Ok(Ty::Enum(one.text.clone()));
                }
                if let Some(why) = self.refused.get(&one.text) {
                    return Err(format!("{}, {why}", shown()));
                }
                Err(format!("{}, which has no C form", shown()))
            }
            [open, close] if open.is("(") && close.is(")") => Ok(Ty::Unit),
            [open, inner @ .., close] if open.is("[") && close.is("]") => {
                let parts = split_top(inner, ";");
                match parts.as_slice() {
                    [elem, len] if !len.is_empty() => {
                        let elem = self.ty(elem).map_err(|why| format!("{}: its items are {why}", shown()))?;
                        if matches!(elem, Ty::Unit) {
                            return Err(format!("{}, an array of nothing", shown()));
                        }
                        Ok(Ty::Array(Box::new(elem), tidy(len)))
                    }
                    _ => Err(format!("{}, a slice, which has no C form; pass `[T; N]`", shown())),
                }
            }
            _ => Err(format!("{}, which has no C form", shown())),
        }
    }
}

/// `tokens` as a person writes them.
fn tidy(tokens: &[Token]) -> String {
    let mut s = render(tokens).trim().to_string();
    for (from, to) in [("( ", "("), (" )", ")"), ("[ ", "["), (" ]", "]"), (" ,", ","), (" ;", ";"), (" :: ", "::"), ("& ", "&")] {
        s = s.replace(from, to);
    }
    s
}

fn enum_decl(rest: &[Token]) -> Result<EnumDecl, String> {
    if rest.first().is_some_and(|t| t.is("<")) {
        return Err("a generic enum".into());
    }
    let open = rest.iter().position(|t| t.is("{")).ok_or("an enum without a body")?;
    let close = closing(rest, open).ok_or("an enum without a closing brace")?;
    let body = without_attrs(&rest[open + 1..close]);
    let mut variants = Vec::new();
    for v in split_top(&body, ",") {
        match v.as_slice() {
            [name] if name.is_ident() => variants.push(name.text.clone()),
            [name, eq, ..] if name.is_ident() && eq.is("=") => variants.push(name.text.clone()),
            _ => return Err(format!("an enum with data (`{}`), which has no C form", render(&v).trim())),
        }
    }
    if variants.is_empty() {
        return Err("an enum without variants".into());
    }
    Ok(EnumDecl { variants })
}

fn struct_fields(rest: &[Token]) -> Result<Fields, String> {
    match rest.first() {
        Some(t) if t.is("<") => return Err("a generic struct".into()),
        Some(t) if t.is("(") => return Err("a tuple struct, which has no C form; name its fields".into()),
        Some(t) if t.is(";") => return Err("a struct without fields, which C has no form of".into()),
        _ => {}
    }
    let open = rest.iter().position(|t| t.is("{")).ok_or("a struct without a body")?;
    let close = closing(rest, open).ok_or("a struct without a closing brace")?;
    let body = without_attrs(&rest[open + 1..close]);
    let mut fields = Vec::new();
    for f in split_top(&body, ",") {
        let f = after_visibility(&f);
        match f {
            [name, colon, ty @ ..] if name.is_ident() && colon.is(":") => fields.push((name.text.clone(), ty.to_vec())),
            _ => return Err(format!("a struct with the field `{}`", render(f).trim())),
        }
    }
    if fields.is_empty() {
        return Err("a struct without fields, which C has no form of".into());
    }
    Ok(fields)
}

// ---------------------------------------------------------------------------------------------
// The functions.

struct Function {
    name: String,
    /// Source line in the `.dg` file.
    line: u32,
    /// The exported symbol: the prefix and the name, or what `--export NAME=SYMBOL` names.
    symbol: String,
    /// The name of the parameter that an array result is written to.
    out: String,
    params: Vec<Param>,
    result: Ty,
}

/// The program parameter `name` crosses the C ABI as.
struct Param {
    /// The wrapper's parameter name: the program's, or `argN` where it is not legible.
    name: String,
    form: Form,
    /// The wrapper's name for a slice's length, set once for the Rust and the C to agree.
    len: Option<String>,
}

/// How the wrapper receives the program's parameter.
enum Form {
    /// The value of the C form of `ty`.
    Direct(Ty),
    /// `&[elem]`, or `&mut [elem]` when `mutable`: the items' pointer and their length. The items
    /// are scalars, whose layout their C form shares, so the wrapper hands the pointer over.
    Slice { elem: Ty, mutable: bool },
    /// `&[T; N]`, or `&mut [T; N]` when `mutable`: the C array form passes a pointer anyway, so the
    /// wrapper hands the caller's items themselves over, and a `&mut`'s writes reach the caller.
    ArrayRef { ty: Ty, mutable: bool },
}

impl Param {
    /// The type each item converts from or to.
    fn crossed(&self) -> &Ty {
        match &self.form {
            Form::Direct(ty) => ty,
            Form::Slice { elem, .. } => elem,
            Form::ArrayRef { ty, .. } => ty,
        }
    }
}

/// The reference `tokens` writes, when it is one: a slice (`&[T]`) or an array (`&[T; N]`). Every
/// other reference (`&T`, `&mut T`) has no C form, and the error says what to pass instead.
enum Ref<'a> {
    /// `&` `[` items `]`, with no `; N`.
    Slice(&'a [Token]),
    /// The `[` items `; N` `]` span, and the items between the brackets.
    Array { bracketed: &'a [Token], items: &'a [Token] },
}

fn ref_of(tokens: &[Token]) -> Result<Option<(bool, Ref<'_>)>, String> {
    let [amp, rest @ ..] = tokens else { return Ok(None) };
    if !amp.is("&") {
        return Ok(None);
    }
    let mut passthrough = rest;
    let mut mutable = false;
    if passthrough.first().is_some_and(|t| t.is("mut")) {
        mutable = true;
        passthrough = &passthrough[1..];
    }
    let shown = || format!("a reference `{}`", tidy(tokens));
    match passthrough {
        [open, inner @ .., close] if open.is("[") && close.is("]") => {
            if split_top(inner, ";").len() > 1 {
                return Ok(Some((mutable, Ref::Array { bracketed: passthrough, items: inner })));
            }
            Ok(Some((mutable, Ref::Slice(inner))))
        }
        _ => Err(format!("{}, which has no C form; pass the type by value", shown())),
    }
}

/// The C form of the function `item`, or why it has none. `None` for an item that is not a plain fn.
fn function(item: &RustItem, types: &Types) -> Option<Result<Function, String>> {
    if item.keyword != "fn" {
        return None;
    }
    let rest = after_visibility(&item.body);
    // Qualifiers before `fn`.
    let at = rest.iter().position(|t| t.is("fn"))?;
    let qualifiers: Vec<&str> = rest[..at].iter().map(|t| t.text.as_str()).collect();
    let name = rest.get(at + 1).filter(|t| t.is_ident())?.text.clone();
    if qualifiers.iter().any(|q| matches!(*q, "extern" | "unsafe" | "async")) {
        return Some(Err(format!("it is `{}`", qualifiers.join(" "))));
    }
    let open = at + 2;
    if rest.get(open).is_some_and(|t| t.is("<")) {
        return Some(Err("it is generic".into()));
    }
    if !rest.get(open).is_some_and(|t| t.is("(")) {
        return Some(Err("its parameters are not where they should be".into()));
    }
    let close = closing(rest, open)?;
    let mut params = Vec::new();
    for (i, p) in split_top(&rest[open + 1..close], ",").iter().enumerate() {
        let p = without_attrs(p);
        let (pattern, ty) = match p.iter().position(|t| t.is(":")) {
            Some(colon) => (&p[..colon], &p[colon + 1..]),
            None => return Some(Err("it takes `self`".into())),
        };
        let pattern: Vec<&Token> = pattern.iter().filter(|t| !t.is("mut")).collect();
        let pname = match pattern.as_slice() {
            [one] if one.is_ident() && one.text != "_" => one.text.clone(),
            _ => format!("arg{i}"),
        };
        match ref_of(ty) {
            Ok(Some((mutable, Ref::Slice(items)))) => {
                let elem = match types.ty(items) {
                    Ok(t) => t,
                    Err(why) => {
                        return Some(Err(format!("its parameter `{pname}` is a slice whose items are {why}")))
                    }
                };
                if !matches!(elem, Ty::Scalar(..)) {
                    return Some(Err(format!(
                        "its parameter `{pname}` is a slice of {}, whose items a freestanding crate may not copy item by item; pass a slice of scalars",
                        render(items).trim()
                    )));
                }
                params.push(Param { name: pname, form: Form::Slice { elem, mutable }, len: None });
            }
            Ok(Some((mutable, Ref::Array { bracketed, items }))) => {
                // `&[T; N]` and `&mut [T; N]`: the C array form passes a pointer anyway, so the
                // wrapper hands the caller's items themselves over, and a `&mut`'s writes reach them.
                let whole = match types.ty(bracketed) {
                    Ok(t @ Ty::Array(..)) => t,
                    Ok(_) | Err(_) => {
                        return Some(Err(format!("its parameter `{pname}` is `{}`, which has no C form", tidy(bracketed))))
                    }
                };
                let Ty::Array(elem, _) = &whole else { unreachable!() };
                if !matches!(elem.as_ref(), Ty::Scalar(..)) {
                    return Some(Err(format!(
                        "its parameter `{pname}` is a reference to an array of {}, whose items a freestanding crate may not copy item by item; pass an array of scalars",
                        render(items).trim()
                    )));
                }
                params.push(Param { name: pname, form: Form::ArrayRef { ty: whole, mutable }, len: None });
            }
            Ok(None) => match types.ty(ty) {
                Ok(Ty::Unit) => return Some(Err(format!("its parameter `{pname}` is `()`"))),
                Ok(t) => params.push(Param { name: pname, form: Form::Direct(t), len: None }),
                Err(why) => return Some(Err(format!("its parameter `{pname}` is {why}"))),
            },
            Err(why) => return Some(Err(format!("its parameter `{pname}` is {why}"))),
        }
    }
    let tail = &rest[close + 1..];
    let end = tail.iter().position(|t| t.is("{") || t.is("where")).unwrap_or(tail.len());
    if tail.get(end).is_some_and(|t| t.is("where")) {
        return Some(Err("it has a `where` clause".into()));
    }
    let result = match tail[..end].split_first() {
        None => Ty::Unit,
        Some((arrow, ty)) if arrow.is("->") => match types.ty(ty) {
            Ok(t) => t,
            Err(why) => return Some(Err(format!("its result is {why}"))),
        },
        Some(_) => return Some(Err("its signature is not one this build reads".into())),
    };
    let mut out = "out".to_string();
    while params.iter().any(|p| p.name == out) {
        out.push('_');
    }
    let line = item.body.first().map_or(0, |t| t.line);
    Some(Ok(Function { symbol: String::new(), name, line, params, result, out }))
}

// ---------------------------------------------------------------------------------------------
// The Rust of the crate.

/// The numbers that rustc works out for the header, in the order of the `.danger.cabi` array.
#[derive(Default)]
struct Numbers {
    exprs: Vec<String>,
    index: BTreeMap<String, usize>,
}

impl Numbers {
    fn of(&mut self, expr: String) -> usize {
        if let Some(&i) = self.index.get(&expr) {
            return i;
        }
        self.exprs.push(expr.clone());
        self.index.insert(expr, self.exprs.len() - 1);
        self.exprs.len() - 1
    }
}

/// The type in the wrapper that crosses the ABI for `ty`.
fn c_rust(ty: &Ty) -> String {
    match ty {
        Ty::Scalar(r, _) => r.to_string(),
        Ty::Array(elem, len) => format!("[{}; ({len}) as usize]", c_rust(elem)),
        Ty::Struct(name) => format!("__C_{name}"),
        Ty::Enum(_) => "u32".into(),
        Ty::Unit => "()".into(),
    }
}

fn identity(ty: &Ty) -> bool {
    match ty {
        Ty::Scalar(..) | Ty::Unit => true,
        Ty::Array(elem, _) => identity(elem),
        _ => false,
    }
}

/// `expr`, of the crossing type, as the program's type.
fn from_c(ty: &Ty, expr: &str) -> String {
    match ty {
        _ if identity(ty) => expr.to_string(),
        Ty::Array(elem, _) => format!("({expr}).map(|e| {})", from_c(elem, "e")),
        Ty::Struct(name) => format!("__C_{name}::into_dg({expr})"),
        Ty::Enum(name) => format!("__dg_enum_{name}({expr})"),
        _ => unreachable!(),
    }
}

/// `expr`, of the program's type, as the crossing type.
fn to_c(ty: &Ty, expr: &str) -> String {
    match ty {
        _ if identity(ty) => expr.to_string(),
        Ty::Array(elem, _) => format!("({expr}).map(|e| {})", to_c(elem, "e")),
        Ty::Struct(name) => format!("__C_{name}::from_dg({expr})"),
        Ty::Enum(_) => format!("(({expr}) as u32)"),
        _ => unreachable!(),
    }
}

/// The structs and enums that `ty` reaches, each after those it contains.
fn reached(ty: &Ty, types: &Types, structs: &mut Vec<String>, enums: &mut BTreeSet<String>) {
    match ty {
        Ty::Array(elem, _) => reached(elem, types, structs, enums),
        Ty::Struct(name) => {
            if structs.contains(name) {
                return;
            }
            for (_, f) in &types.structs[name].fields {
                reached(f, types, structs, enums);
            }
            structs.push(name.clone());
        }
        Ty::Enum(name) => {
            enums.insert(name.clone());
        }
        _ => {}
    }
}

fn lengths(ty: &Ty, numbers: &mut Numbers) {
    if let Ty::Array(elem, len) = ty {
        numbers.of(format!("({len}) as u64"));
        lengths(elem, numbers);
    }
}

/// A constant the header defines: its name, its Rust type, and whether it is a param or variant.
struct Constant {
    name: String,
    ty: &'static str,
}

fn constants(program: &Program, items: &[&RustItem]) -> Vec<Constant> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut push = |name: &str, ty: &[Token]| {
        if let [one] = ty {
            if let Some((r, _)) = scalar(&one.text).filter(|(r, _)| !r.starts_with('f')) {
                if seen.insert(name.to_string()) {
                    out.push(Constant { name: name.to_string(), ty: r });
                }
            }
        }
    };
    for p in &program.params {
        push(&p.name, &p.ty);
    }
    let bool_ty = [Token { kind: Kind::Ident, text: "bool".into(), line: 0 }];
    for v in &program.variants {
        push(&v.name, &bool_ty);
    }
    for item in items {
        if item.keyword != "const" || !is_pub(&item.body) {
            continue;
        }
        let rest = after_visibility(&item.body);
        if let (Some(name), Some(colon)) = (rest.get(1).filter(|t| t.is_ident()), rest.get(2)) {
            if colon.is(":") {
                let end = rest.iter().position(|t| t.is("=")).unwrap_or(rest.len());
                push(&name.text, &rest[3..end]);
            }
        }
    }
    out
}

struct Plan {
    functions: Vec<Function>,
    refused: Vec<(String, String)>,
    structs: Vec<String>,
    enums: BTreeSet<String>,
    constants: Vec<Constant>,
    numbers: Numbers,
    types: Types,
}

fn plan(program: &Program, chosen: Option<&[String]>, prefix: &str) -> Result<Plan, String> {
    let items: Vec<&RustItem> = crate::gen::function_items(program).collect();
    // `--export NAME` or `--export NAME=SYMBOL`.
    let renamed: Option<BTreeMap<String, Option<String>>> = chosen.map(|list| {
        list.iter()
            .map(|e| match e.split_once('=') {
                Some((n, sym)) => (n.trim().to_string(), Some(sym.trim().to_string())),
                None => (e.clone(), None),
            })
            .collect()
    });
    if let Some(bad) = renamed.iter().flat_map(|r| r.values().flatten()).find(|s| !is_c_identifier(s)) {
        return Err(format!("--export: `{bad}` is not a C identifier"));
    }
    let types = Types::of(&items);
    let mut functions = Vec::new();
    let mut refused = Vec::new();
    let mut found = BTreeSet::new();
    for item in &items {
        let wanted = match chosen {
            Some(_) => item.name.as_ref().is_some_and(|n| renamed.as_ref().is_some_and(|r| r.contains_key(n))),
            None => is_pub(&item.body),
        };
        if !wanted {
            continue;
        }
        let Some(result) = function(item, &types) else { continue };
        let name = item.name.clone().unwrap_or_default();
        found.insert(name.clone());
        match result {
            Ok(mut f) => {
                f.symbol = renamed.as_ref().and_then(|r| r[&name].clone()).unwrap_or_else(|| format!("{prefix}{name}"));
                functions.push(f)
            }
            Err(why) if chosen.is_some() => return Err(format!("--export {name}: {why}")),
            Err(why) => refused.push((name, why)),
        }
    }
    if let Some(list) = &renamed {
        if let Some(missing) = list.keys().find(|n| !found.contains(*n)) {
            return Err(format!("--export {missing}: the file has no function `{missing}` that a build without Danger's runtime keeps"));
        }
    }
    let mut symbols = BTreeSet::new();
    if let Some(twice) = functions.iter().find(|f| !symbols.insert(f.symbol.clone())) {
        return Err(format!("two functions would export `{}`", twice.symbol));
    }
    if functions.is_empty() {
        return Err("no function to export: mark one `pub fn` whose parameters and result have a C form, or name it with --export".into());
    }
    // A slice parameter's length gets its own name, which the Rust and the C agree on.
    for f in &mut functions {
        let mut taken: BTreeSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
        taken.insert(f.out.clone());
        for p in &mut f.params {
            if matches!(p.form, Form::Slice { .. }) {
                let mut len = format!("{}_len", p.name);
                while taken.contains(&len) {
                    len.push('_');
                }
                taken.insert(len.clone());
                p.len = Some(len);
            }
        }
    }
    let mut structs = Vec::new();
    let mut enums = BTreeSet::new();
    let mut numbers = Numbers::default();
    for f in &functions {
        for ty in f.params.iter().map(Param::crossed).chain(std::iter::once(&f.result)) {
            reached(ty, &types, &mut structs, &mut enums);
            lengths(ty, &mut numbers);
        }
    }
    for s in &structs {
        for (_, ty) in &types.structs[s].fields {
            lengths(ty, &mut numbers);
        }
        numbers.of(format!("core::mem::size_of::<__C_{s}>() as u64"));
        numbers.of(format!("core::mem::align_of::<__C_{s}>() as u64"));
        for (field, _) in &types.structs[s].fields {
            numbers.of(format!("core::mem::offset_of!(__C_{s}, {field}) as u64"));
        }
    }
    for e in &enums {
        for v in &types.enums[e].variants {
            numbers.of(format!("super::{e}::{v} as u64"));
        }
    }
    let constants = constants(program, &items);
    for c in &constants {
        numbers.of(format!("super::{} as u64", c.name));
    }
    Ok(Plan { functions, refused, structs, enums, constants, numbers, types })
}

/// The function that every panic calls: `--panic refuse` fails the build if the exports reach it.
const PANIC_SYMBOL: &str = "__danger_cabi_panicked";

/// What every freestanding crate has: the trap, the panic handler, and the personality routine that the
/// precompiled `core` may name.
fn freestanding_items() -> String {
    let mut out = String::from(
        "\n#[inline(always)]\nfn __dg_trap() -> ! {\n    \
         #[cfg(target_arch = \"aarch64\")]\n    unsafe { core::arch::asm!(\"brk #0x3e8\", options(noreturn, nomem, nostack)) }\n    \
         #[cfg(any(target_arch = \"x86_64\", target_arch = \"x86\"))]\n    unsafe { core::arch::asm!(\"ud2\", options(noreturn, nomem, nostack)) }\n    \
         #[cfg(any(target_arch = \"riscv64\", target_arch = \"riscv32\"))]\n    unsafe { core::arch::asm!(\"unimp\", options(noreturn, nomem, nostack)) }\n    \
         #[cfg(not(any(target_arch = \"aarch64\", target_arch = \"x86_64\", target_arch = \"x86\", target_arch = \"riscv64\", target_arch = \"riscv32\")))]\n    loop {}\n}\n\n\
         #[panic_handler]\nfn __dg_panic(_: &core::panic::PanicInfo) -> ! { __dg_on_panic() }\n\n\
         // The precompiled core may name the personality routine even when nothing unwinds; the seal makes it local.\n\
         #[no_mangle]\nextern \"C\" fn rust_eh_personality() { __dg_trap() }\n\n",
    );
    // Local once sealed; its own symbol, so that a link that drops what nothing reaches tells whether a panic is left.
    writeln!(out, "#[no_mangle]\n#[inline(never)]\n#[cold]\nextern \"C\" fn {PANIC_SYMBOL}() -> ! {{ __dg_trap() }}\n#[inline(always)]\nfn __dg_on_panic() -> ! {{ {PANIC_SYMBOL}() }}\n").unwrap();
    out
}

fn crate_source(functions_text: &str, plan: &Plan) -> String {
    let mut out = String::new();
    out.push_str("// Generated by `danger build --functions`: the program's functions behind a C ABI.\n");
    out.push_str("#![no_std]\n");
    out.push_str(crate::gen::LINT_ALLOWS);
    out.push_str("extern crate core as std;\n\n");
    out.push_str(functions_text);
    out.push_str(&freestanding_items());
    out.push_str("pub mod __dg_cabi {\n    use super::*;\n    use super::__dg_trap;\n\n");
    for name in &plan.enums {
        let decl = &plan.types.enums[name];
        writeln!(out, "    fn __dg_enum_{name}(v: u32) -> super::{name} {{\n        match v {{").unwrap();
        for v in &decl.variants {
            writeln!(out, "            x if x == super::{name}::{v} as u32 => super::{name}::{v},").unwrap();
        }
        out.push_str("            _ => __dg_trap(),\n        }\n    }\n\n");
    }
    for name in &plan.structs {
        let decl = &plan.types.structs[name];
        writeln!(out, "    #[repr(C)]\n    #[derive(Clone, Copy)]\n    pub struct __C_{name} {{").unwrap();
        for (f, ty) in &decl.fields {
            writeln!(out, "        pub {f}: {},", c_rust(ty)).unwrap();
        }
        writeln!(out, "    }}\n\n    impl __C_{name} {{").unwrap();
        let into: Vec<String> = decl.fields.iter().map(|(f, ty)| format!("{f}: {}", from_c(ty, &format!("self.{f}")))).collect();
        let from: Vec<String> = decl.fields.iter().map(|(f, ty)| format!("{f}: {}", to_c(ty, &format!("v.{f}")))).collect();
        writeln!(out, "        fn into_dg(self) -> super::{name} {{ super::{name} {{ {} }} }}", into.join(", ")).unwrap();
        writeln!(out, "        fn from_dg(v: super::{name}) -> Self {{ __C_{name} {{ {} }} }}\n    }}\n", from.join(", ")).unwrap();
    }
    for f in &plan.functions {
        let mut params: Vec<String> = Vec::new();
        let mut args: Vec<String> = Vec::new();
        for p in &f.params {
            match &p.form {
                Form::Slice { elem, mutable } => {
                    let len = p.len.as_deref().expect("a slice parameter says which name its length takes");
                    params.push(format!("{}: {}{}", p.name, if *mutable { "*mut " } else { "*const " }, c_rust(elem)));
                    params.push(format!("{len}: usize"));
                    let parts = if *mutable { "_mut" } else { "" };
                    args.push(format!("unsafe {{ core::slice::from_raw_parts{parts}({}, {len}) }}", p.name));
                }
                Form::ArrayRef { ty, mutable } => {
                    // The items are scalars, so their C layout is theirs: the wrapper hands the
                    // caller's own items over, and a `&mut`'s writes reach them.
                    let star = if *mutable { "*mut" } else { "*const" };
                    params.push(format!("{}: {} {}", p.name, star, c_rust(ty)));
                    let cast = if *mutable { "mut" } else { "" };
                    args.push(format!("unsafe {{ &{cast} *({} as {} {}) }}", p.name, star, c_rust(ty)));
                }
                Form::Direct(ty) => match ty {
                    Ty::Array(..) => {
                        params.push(format!("{0}: &{1}", p.name, c_rust(ty)));
                        args.push(from_c(ty, &format!("*{}", p.name)));
                    }
                    _ => {
                        params.push(format!("{}: {}", p.name, c_rust(ty)));
                        args.push(from_c(ty, &p.name));
                    }
                },
            }
        }
        let call = format!("super::{}({})", f.name, args.join(", "));
        let (ret, body) = match &f.result {
            Ty::Unit => (String::new(), format!("{call};")),
            ty @ Ty::Array(..) => {
                params.push(format!("{}: &mut {}", f.out, c_rust(ty)));
                (String::new(), format!("*{} = {};", f.out, to_c(ty, &call)))
            }
            ty => (format!(" -> {}", c_rust(ty)), to_c(ty, &call)),
        };
        writeln!(out, "    #[no_mangle]\n    pub extern \"C\" fn {}({}){ret} {{\n        {body}\n    }}\n", f.symbol, params.join(", ")).unwrap();
    }
    writeln!(out, "    #[used]\n    #[link_section = \"{SECTION}\"]\n    static __DG_CABI_NUMBERS: [u64; {}] = [", plan.numbers.exprs.len()).unwrap();
    for e in &plan.numbers.exprs {
        writeln!(out, "        {e},").unwrap();
    }
    out.push_str("    ];\n}\n");
    out
}

// ---------------------------------------------------------------------------------------------
// The header.

fn number(plan: &Plan, values: &[u64], expr: &str) -> u64 {
    values[plan.numbers.index[expr]]
}

fn c_name(ty: &Ty, prefix: &str) -> String {
    match ty {
        Ty::Scalar(_, c) => c.to_string(),
        Ty::Array(elem, _) => c_name(elem, prefix),
        Ty::Struct(n) | Ty::Enum(n) => format!("{prefix}{n}"),
        Ty::Unit => "void".into(),
    }
}

/// `name` declared as `ty`: arrays as their declarators.
fn declarator(ty: &Ty, name: &str, prefix: &str, plan: &Plan, values: &[u64]) -> String {
    let mut dims = String::new();
    let mut at = ty;
    while let Ty::Array(elem, len) = at {
        write!(dims, "[{}]", number(plan, values, &format!("({len}) as u64"))).unwrap();
        at = elem;
    }
    format!("{} {name}{dims}", c_name(at, prefix))
}

fn literal(ty: &str, bits: u64) -> String {
    match ty {
        "bool" => if bits != 0 { "1" } else { "0" }.to_string(),
        "u8" | "u16" | "u32" => format!("{bits}u"),
        "u64" | "usize" => format!("{bits}ull"),
        "i8" | "i16" | "i32" => format!("{}", bits as i64),
        _ if bits as i64 == i64::MIN => "(-9223372036854775807ll - 1)".into(),
        _ => format!("{}ll", bits as i64),
    }
}

fn header(plan: &Plan, values: &[u64], prefix: &str, display: &str, stamp: &str, extra_exports: &[String]) -> String {
    let guard: String = format!("DANGER_CABI_{}H", prefix.to_ascii_uppercase())
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    let mut h = String::new();
    writeln!(h, "/* Generated by `danger build {display} --functions`: the C ABI of its functions. */").unwrap();
    writeln!(h, "/* {stamp} */").unwrap();
    writeln!(
        h,
        "/* Every pointer must be valid and aligned for its array. A panic of a function, or an enum value that names\n   no variant, runs a trap instruction: nothing unwinds into the caller. */"
    )
    .unwrap();
    writeln!(h, "#ifndef {guard}\n#define {guard}\n").unwrap();
    h.push_str("#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n\n");
    h.push_str("#ifdef __cplusplus\n#define DANGER_CABI_ASSERT(c, m) static_assert(c, m)\n#define DANGER_CABI_ALIGNOF(t) alignof(t)\nextern \"C\" {\n#else\n#define DANGER_CABI_ASSERT(c, m) _Static_assert(c, m)\n#define DANGER_CABI_ALIGNOF(t) _Alignof(t)\n#endif\n\n");
    if !plan.constants.is_empty() {
        h.push_str("/* Constants. */\n");
        for c in &plan.constants {
            let v = number(plan, values, &format!("super::{} as u64", c.name));
            writeln!(h, "#define {prefix}{} {}", c.name, literal(c.ty, v)).unwrap();
        }
        h.push('\n');
    }
    for e in &plan.enums {
        writeln!(h, "typedef uint32_t {prefix}{e};").unwrap();
        for v in &plan.types.enums[e].variants {
            let n = number(plan, values, &format!("super::{e}::{v} as u64"));
            writeln!(h, "#define {prefix}{e}_{v} (({prefix}{e}){n}u)").unwrap();
        }
        h.push('\n');
    }
    for s in &plan.structs {
        let decl = &plan.types.structs[s];
        writeln!(h, "typedef struct {prefix}{s} {{").unwrap();
        for (f, ty) in &decl.fields {
            writeln!(h, "    {};", declarator(ty, f, prefix, plan, values)).unwrap();
        }
        writeln!(h, "}} {prefix}{s};").unwrap();
        let size = number(plan, values, &format!("core::mem::size_of::<__C_{s}>() as u64"));
        let align = number(plan, values, &format!("core::mem::align_of::<__C_{s}>() as u64"));
        writeln!(h, "DANGER_CABI_ASSERT(sizeof({prefix}{s}) == {size}, \"{prefix}{s}: size differs from the library's\");").unwrap();
        writeln!(h, "DANGER_CABI_ASSERT(DANGER_CABI_ALIGNOF({prefix}{s}) == {align}, \"{prefix}{s}: alignment differs from the library's\");").unwrap();
        for (f, _) in &decl.fields {
            let off = number(plan, values, &format!("core::mem::offset_of!(__C_{s}, {f}) as u64"));
            writeln!(h, "DANGER_CABI_ASSERT(offsetof({prefix}{s}, {f}) == {off}, \"{prefix}{s}.{f}: offset differs from the library's\");").unwrap();
        }
        h.push('\n');
    }
    h.push_str("/* Functions. */\n");
    for f in &plan.functions {
        let mut params: Vec<String> = Vec::new();
        for p in &f.params {
            match &p.form {
                Form::Slice { elem, mutable } => {
                    let len = p.len.as_deref().expect("a slice parameter says which name its length takes");
                    params.push(format!(
                        "{}{}* {}",
                        if *mutable { "" } else { "const " },
                        c_name(elem, prefix),
                        p.name
                    ));
                    params.push(format!("size_t {len}"));
                }
                Form::ArrayRef { ty, mutable } => {
                    let d = declarator(ty, &p.name, prefix, plan, values);
                    params.push(if *mutable { d } else { format!("const {d}") });
                }
                Form::Direct(ty) => {
                    let d = declarator(ty, &p.name, prefix, plan, values);
                    params.push(if matches!(ty, Ty::Array(..)) { format!("const {d}") } else { d });
                }
            }
        }
        let ret = match &f.result {
            ty @ Ty::Array(..) => {
                params.push(declarator(ty, &f.out, prefix, plan, values));
                "void".to_string()
            }
            ty => c_name(ty, prefix),
        };
        if params.is_empty() {
            params.push("void".into());
        }
        writeln!(h, "{ret} {}({});", f.symbol, params.join(", ")).unwrap();
    }
    if !extra_exports.is_empty() {
        writeln!(h, "\n/* Also exported, as the file declares them (declare them yourself): {}. */", extra_exports.join(", ")).unwrap();
    }
    if !plan.refused.is_empty() {
        h.push_str("\n/* Not exported, having no C form:\n");
        for (name, why) in &plan.refused {
            writeln!(h, "   {name}: {}", why.replace("*/", "* /")).unwrap();
        }
        h.push_str("*/\n");
    }
    h.push_str("\n#ifdef __cplusplus\n}\n#endif\n#endif\n");
    h
}

// ---------------------------------------------------------------------------------------------
// The build.

/// Whether the object for `target` carries BTI and PAC: on aarch64, unless `DANGER_BRANCH_PROTECTION=off`.
pub fn protected(target: Target) -> bool {
    target == Target::Aarch64 && std::env::var("DANGER_BRANCH_PROTECTION").map_or(true, |v| v != "off")
}

/// How a freestanding crate is compiled, whatever it holds.
pub struct Native<'a> {
    pub display: &'a str,
    pub target: Target,
    pub variants: &'a [String],
    pub release: bool,
    pub refuse_panics: bool,
    pub target_cpu: Option<&'a str>,
    /// Where the crate is compiled; removed after a build that succeeds.
    pub work: PathBuf,
    pub shared: PathBuf,
    pub verbose: bool,
}

/// A compiled and sealed freestanding crate.
struct Compiled {
    object: Vec<u8>,
    archive: PathBuf,
    exports: Vec<String>,
    protected: bool,
    triple: &'static str,
}

/// Compiles `source` as a `no_std`, `panic=abort` static library, seals it to `exports`, and checks
/// that it needs no symbol but [`ALLOWED`] and `hooks`, and on aarch64 that it carries BTI and PAC.
fn compile(n: &Native<'_>, source: &str, exports: &[String], hooks: &[&str], locations: &BTreeMap<String, (String, u32)>) -> Result<Compiled, String> {
    std::fs::create_dir_all(&n.work).map_err(|e| format!("cannot create {}: {e}", n.work.display()))?;
    let rs = n.work.join("cabi.rs");
    std::fs::write(&rs, source).map_err(|e| format!("cannot write {}: {e}", rs.display()))?;
    let triple = triple(n.target);
    let protect = protected(n.target);
    let toolchain = if protect { Some(crate::protect::toolchain(&n.shared, triple, true, n.verbose)?) } else { None };
    let rustc = toolchain.as_ref().map_or_else(|| crate::compiler::real(&n.shared), |t| t.rustc.clone());
    let archive = n.work.join("libdg_cabi.a");
    let checks = if n.release { "off" } else { "on" };
    let mut command = Command::new(&rustc);
    command
        .args(["--edition", "2021", "--crate-type", "staticlib", "--crate-name", "dg_cabi"])
        .args(["-C", "panic=abort", "-C", "opt-level=3", "-C", "codegen-units=1", "-C", "debuginfo=0", "-C", "embed-bitcode=no"])
        .args(["-C", &format!("overflow-checks={checks}"), "-C", "debug-assertions=off"]);
    match &toolchain {
        Some(t) => {
            command.args(t.options());
        }
        None => {
            command.args(["--target", triple]);
        }
    }
    if let Some(cpu) = n.target_cpu {
        command.arg("-C").arg(format!("target-cpu={cpu}"));
    }
    for v in n.variants {
        command.arg("--cfg").arg(format!("feature=\"{v}\""));
    }
    command.arg("-o").arg(&archive).arg(&rs);
    let out = command.output().map_err(|e| format!("cannot run {}: {e}", rustc.display()))?;
    if !out.status.success() {
        let said = String::from_utf8_lossy(&out.stderr);
        let hint = if said.contains("can't find crate for `core`") || said.contains("can't find crate for `std`") {
            format!("\n  Install the target's library with `rustup target add {triple}`.")
        } else if ["Vec", "String", "Box", "format!", "vec!"].iter().any(|w| said.contains(&format!("`{w}`"))) {
            "\n  A freestanding library has no allocator: its functions may not use Vec, String, Box or format!.".into()
        } else {
            String::new()
        };
        let snippet: String = said.lines().filter(|l| !l.trim().is_empty()).take(12).collect::<Vec<_>>().join("\n");
        return Err(format!("{}: rustc rejected the freestanding crate ({}):\n{snippet}{hint}", n.display, rs.display()));
    }
    let exports = crate::staticlib::seal(&archive, exports, &rustc)?;
    let object = crate::staticlib::sole_object(&archive)?;
    let symbols = crate::staticlib::elf::symbols(&object)?;
    let undefined: BTreeSet<&str> = symbols.symbols.iter().filter(|s| !s.defined && !s.name.is_empty()).map(|s| s.name.as_str()).collect();
    let sealed = n.work.join("dg_cabi.o");
    std::fs::write(&sealed, &object).map_err(|e| format!("cannot write {}: {e}", sealed.display()))?;
    if n.refuse_panics && crate::staticlib::reached_symbols(&sealed, &rustc)?.contains(PANIC_SYMBOL) {
        let mut culprits = Vec::new();
        for sym in &exports {
            if crate::staticlib::reached_from_symbol(&sealed, Some(sym), &rustc)?.contains(PANIC_SYMBOL) {
                if let Some((name, line)) = locations.get(sym) {
                    culprits.push(format!("`{name}` (line {line})"));
                } else {
                    culprits.push(format!("`{sym}`"));
                }
            }
        }
        let where_in = if culprits.is_empty() {
            "the exported functions".to_string()
        } else {
            culprits.join(", ")
        };
        return Err(format!(
            "{}: --panic refuse: a panic survives optimization in {where_in} (an index out of bounds, an overflow, a division by zero or an assert! that rustc could not rule out). Guard it in the .dg file, or build with --panic trap",
            n.display
        ));
    }
    let foreign: Vec<&&str> = undefined.iter().filter(|s| !ALLOWED.contains(s) && !hooks.contains(s)).collect();
    if !foreign.is_empty() {
        return Err(format!(
            "{}: the freestanding object would need {foreign:?}, beyond {}; a function of the file calls what needs a runtime",
            n.display,
            ALLOWED.iter().chain(hooks).copied().collect::<Vec<_>>().join(", ")
        ));
    }
    if protect {
        let bare = crate::protect::unprotected(&archive).unwrap_or_default();
        if !bare.is_empty() {
            return Err(format!("{}: the object lacks the BTI and PAC notes ({})", n.display, bare.join(", ")));
        }
    }
    Ok(Compiled { object, archive, exports, protected: protect, triple })
}

/// Writes the object or the archive to `output`, and `header` and the exports beside it.
fn write_outputs(n: &Native<'_>, compiled: &Compiled, emit: Emit, output: &Path, header: &str) -> Result<Built, String> {
    if let Some(dir) = output.parent().filter(|d| !d.as_os_str().is_empty()) {
        std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    }
    match emit {
        Emit::Object => std::fs::write(output, &compiled.object),
        Emit::Archive => std::fs::copy(&compiled.archive, output).map(|_| ()),
    }
    .map_err(|e| format!("cannot write {}: {e}", output.display()))?;
    let header_path = suffixed(output, ".h");
    std::fs::write(&header_path, header).map_err(|e| format!("cannot write {}: {e}", header_path.display()))?;
    let exports_path = suffixed(output, ".exports");
    std::fs::write(&exports_path, compiled.exports.iter().map(|e| format!("{e}\n")).collect::<String>())
        .map_err(|e| format!("cannot write {}: {e}", exports_path.display()))?;
    if n.verbose {
        let protection = if compiled.protected { ", BTI and PAC" } else { "" };
        eprintln!("danger: {} ({}{protection}) exports {}", output.display(), compiled.triple, compiled.exports.join(" "));
    }
    // What a failed build leaves is kept, for its message names the crate; a good build leaves nothing.
    let _ = std::fs::remove_dir_all(&n.work);
    Ok(Built { exports: compiled.exports.clone(), header: header_path, protected: compiled.protected })
}

pub fn build(req: &Request<'_>) -> Result<Built, String> {
    if !cfg!(unix) {
        return Err("--functions builds ELF objects for Linux, from a Linux or macOS host".into());
    }
    if !req.prefix.is_empty() && !is_c_identifier(&req.prefix) {
        return Err(format!("--prefix {}: a C identifier's start, of letters, digits and `_`", req.prefix));
    }
    let whole_text = crate::gen::functions(req.program).map_err(|why| format!("{}: {why}", req.display))?;
    let plan = plan(req.program, req.exports.as_deref(), &req.prefix).map_err(|why| format!("{}: {why}", req.display))?;
    // The freestanding crate compiles only what the exports reach: it has no allocator, and an
    // unreachable sibling that uses one (a `Vec<u8>` decode beside the codec) would refuse it.
    let own: Vec<String> =
        crate::staticlib::exported_names(&whole_text).into_iter().filter(|n| n != "rust_eh_personality").collect();
    let mut roots: BTreeSet<String> = plan.functions.iter().map(|f| f.name.clone()).collect();
    roots.extend(own.iter().cloned());
    let reached = crate::gen::reach(req.program, roots);
    let functions_text = if reached.is_empty() {
        whole_text.clone()
    } else {
        crate::gen::functions_reached(req.program, &reached).map_err(|why| format!("{}: {why}", req.display))?
    };
    let native = Native {
        display: req.display,
        target: req.target,
        variants: req.variants,
        release: req.release,
        refuse_panics: req.refuse_panics,
        target_cpu: req.target_cpu,
        work: req.work.clone(),
        shared: req.shared.clone(),
        verbose: req.verbose,
    };
    let wrappers: Vec<String> = plan.functions.iter().map(|f| f.symbol.clone()).collect();
    // The file's own `#[no_mangle]` items are the C ABI too, as they are of `--lib`; `own` reads
    // them from the whole text above, so one far from any C-form keep is exported anyway.
    let mut asked: Vec<String> = wrappers.iter().chain(&own).cloned().collect();
    asked.sort();
    asked.dedup();
    let locations: BTreeMap<String, (String, u32)> = plan.functions.iter().map(|f| (f.symbol.clone(), (f.name.clone(), f.line))).collect();
    let compiled = compile(&native, &crate_source(&functions_text, &plan), &asked, &[], &locations)?;
    if let Some(missing) = wrappers.iter().find(|w| !compiled.exports.contains(w)) {
        return Err(format!("{}: the object does not define {missing}", req.display));
    }
    let raw = crate::staticlib::elf::section(&compiled.object, SECTION)?.ok_or_else(|| format!("{}: the object has no {SECTION} section", req.display))?;
    let values: Vec<u64> = raw.as_chunks::<8>().0.iter().map(|c| u64::from_le_bytes(*c)).collect();
    if values.len() != plan.numbers.exprs.len() {
        return Err(format!("{}: {SECTION} holds {} numbers, not {}", req.display, values.len(), plan.numbers.exprs.len()));
    }
    let extra: Vec<String> = own.iter().filter(|n| compiled.exports.contains(n) && !wrappers.contains(n)).cloned().collect();
    let text = header(&plan, &values, &req.prefix, req.display, &req.stamp, &extra);
    if req.verbose {
        for (name, why) in &plan.refused {
            eprintln!("danger: not exported: {name}: {why}");
        }
    }
    write_outputs(&native, &compiled, req.emit, &req.output, &text)
}

// ---------------------------------------------------------------------------------------------
// The plan runtime.

/// The allocator that the host gives the plan runtime: the object's only needs beyond [`ALLOWED`].
pub const PLAN_HOOKS: [&str; 2] = ["danger_plan_alloc", "danger_plan_free"];

/// What the plan runtime takes of libc beyond [`ALLOWED`]: `CStr::from_ptr` calls `strlen`.
const PLAN_LIBC: [&str; 1] = ["strlen"];

const PLAN_EXPORTS: [&str; 7] = ["danger_plan_open", "danger_plan_next", "danger_plan_done", "danger_plan_release", "danger_plan_close", "danger_plan_count", "danger_plan_over"];

/// `danger plan FILE.dg --emit-runtime --emit obj|staticlib`: the runtime machine that `--emit-runtime`
/// prints, compiled as a freestanding object whose allocator is the host's [`PLAN_HOOKS`].
pub fn plan_runtime(n: &Native<'_>, runtime: &str, emit: Emit, output: &Path, stamp: &str) -> Result<Built, String> {
    let mut source = String::from("// Generated by `danger plan --emit-runtime --emit`: the plan runtime with no std.\n#![no_std]\n");
    source.push_str(crate::gen::LINT_ALLOWS);
    source.push_str(
        "#[macro_use]\nextern crate alloc;\n\
         use alloc::{borrow::ToOwned, boxed::Box, string::{String, ToString}, vec::Vec};\n\
         mod std {\n    pub use alloc::{borrow, boxed, collections, fmt, string, vec};\n    pub use core::{cmp, iter, mem, ops, option, ptr, result};\n    \
         pub mod ffi {\n        pub use alloc::ffi::CString;\n        pub use core::ffi::{c_char, CStr};\n    }\n}\n\n\
         extern \"C\" {\n    fn danger_plan_alloc(size: usize, align: usize) -> *mut u8;\n    fn danger_plan_free(ptr: *mut u8, size: usize, align: usize);\n}\n\n\
         struct __DgHostAlloc;\n#[global_allocator]\nstatic __DG_HOST_ALLOC: __DgHostAlloc = __DgHostAlloc;\n\
         unsafe impl core::alloc::GlobalAlloc for __DgHostAlloc {\n    \
         unsafe fn alloc(&self, l: core::alloc::Layout) -> *mut u8 { danger_plan_alloc(l.size(), l.align()) }\n    \
         unsafe fn dealloc(&self, p: *mut u8, l: core::alloc::Layout) { danger_plan_free(p, l.size(), l.align()) }\n}\n\n\
         // `alloc` was compiled to unwind, so its cleanups name the unwinder; with panic=abort none runs.\n\
         #[no_mangle]\nextern \"C\" fn _Unwind_Resume() -> ! { __dg_trap() }\n",
    );
    source.push_str(&freestanding_items());
    // Its inner doc comments (`//!`) would stand after items here.
    for line in runtime.lines() {
        match line.strip_prefix("//!") {
            Some(rest) => writeln!(source, "//{rest}").unwrap(),
            None => writeln!(source, "{line}").unwrap(),
        }
    }
    let exports: Vec<String> = PLAN_EXPORTS.iter().map(|s| s.to_string()).collect();
    let needs: Vec<&str> = PLAN_HOOKS.iter().chain(&PLAN_LIBC).copied().collect();
    let compiled = compile(n, &source, &exports, &needs, &BTreeMap::new())?;
    if compiled.exports.len() != PLAN_EXPORTS.len() {
        return Err(format!("{}: the plan runtime exports {:?}, not {PLAN_EXPORTS:?}", n.display, compiled.exports));
    }
    write_outputs(n, &compiled, emit, output, &plan_header(n.display, stamp))
}

fn plan_header(display: &str, stamp: &str) -> String {
    format!(
        "/* Generated by `danger plan {display} --emit-runtime --emit`: the plan runtime, ABI v1. */\n\
/* {stamp} */\n\
#ifndef DANGER_PLAN_RUNTIME_H\n#define DANGER_PLAN_RUNTIME_H\n\n#include <stddef.h>\n\n\
#ifdef __cplusplus\nextern \"C\" {{\n#endif\n\n\
/* One serialized coordinator per handle; every handle argument must be one that open returned. */\n\
typedef struct DangerPlan DangerPlan;\n\
/* A handle for the plan value `value`, or NULL if the file has none of that name. */\n\
DangerPlan *danger_plan_open(const char *value);\n\
/* A request (\"id resource partition inputs\"), \"install id\", \"wait\", \"end\", or NULL after an error.\n   \
The string is borrowed: copy it before the next call on the handle. */\n\
const char *danger_plan_next(DangerPlan *plan);\n\
/* One completion, after draining next() to \"wait\". Nonzero is fatal. */\n\
int danger_plan_done(DangerPlan *plan, size_t id, const char *reply);\n\
/* After finishing an issued install: release its partition and refill. Nonzero is fatal. */\n\
int danger_plan_release(DangerPlan *plan, size_t id);\n\
void danger_plan_close(DangerPlan *plan);\n\
/* How many requests of `resource` the handle has started: what a cost claim's work[resource] counts. */\n\
unsigned long long danger_plan_count(const DangerPlan *plan, const char *resource);\n\
/* The first cost claim that a count broke, as \"CLAIM.work[R]: COUNT > BOUND\", or NULL. */\n\
const char *danger_plan_over(const DangerPlan *plan);\n\n\
/* The host defines these two: the runtime allocates only through them. `align` is a power of two.\n   \
danger_plan_alloc returns NULL when it cannot allocate, and the runtime then traps. */\n\
void *danger_plan_alloc(size_t size, size_t align);\n\
void danger_plan_free(void *ptr, size_t size, size_t align);\n\n\
#ifdef __cplusplus\n}}\n#endif\n#endif\n"
    )
}

fn is_c_identifier(s: &str) -> bool {
    !s.is_empty() && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !s.starts_with(|c: char| c.is_ascii_digit())
}

fn suffixed(path: &Path, suffix: &str) -> PathBuf {
    let mut p = path.as_os_str().to_owned();
    p.push(suffix);
    PathBuf::from(p)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn program(text: &str) -> Program {
        let tokens = crate::lexer::lex(text).unwrap();
        crate::parser::parse(tokens).unwrap()
    }

    #[test]
    fn signatures_map_to_c_or_say_why_not() {
        let p = program(
            "pub enum M { A, B }\npub struct S { pub a: u64, pub m: M, pub xs: [u8; 4] }\npub struct T(u64);\n\
             pub fn f(a: u64, s: S, xs: [u32; 3]) -> [u64; 2] { [a, xs[0] as u64] }\n\
             pub fn g(t: (u64, u64)) -> u64 { t.0 }\npub fn h(t: T) -> u64 { t.0 }\nfn private(a: u64) -> u64 { a }\n\
             proc main { }\n",
        );
        let planned = plan(&p, None, "m_").unwrap();
        let names: Vec<&str> = planned.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, ["f"]);
        assert_eq!(planned.structs, ["S"]);
        assert!(planned.enums.contains("M"));
        let refused: BTreeMap<&str, &str> = planned.refused.iter().map(|(n, w)| (n.as_str(), w.as_str())).collect();
        assert!(refused["g"].contains("`(u64, u64)`"), "{refused:?}");
        assert!(refused["h"].contains("tuple struct"), "{refused:?}");
        assert!(!refused.contains_key("private"));
        assert!(planned.refused.iter().all(|(n, _)| n != "f"));
    }

    #[test]
    fn an_export_without_a_c_form_is_refused() {
        let p = program("pub fn g(t: (u64, u64)) -> u64 { t.0 }\nproc main { }\n");
        let err = plan(&p, Some(&["g".to_string()]), "m_").err().unwrap();
        assert!(err.contains("--export g") && err.contains("no C form"), "{err}");
        let err = plan(&p, Some(&["nope".to_string()]), "m_").err().unwrap();
        assert!(err.contains("no function `nope`"), "{err}");
    }

    #[test]
    fn an_export_may_name_its_symbol() {
        let p = program("pub fn step_of(a: u64) -> u64 { a }\npub fn other(a: u64) -> u64 { a }\nproc main { }\n");
        let planned = plan(&p, Some(&["step_of=smt_ne_step_v1".to_string(), "other".to_string()]), "m_").unwrap();
        let symbols: Vec<&str> = planned.functions.iter().map(|f| f.symbol.as_str()).collect();
        assert_eq!(symbols, ["smt_ne_step_v1", "m_other"]);
        let err = plan(&p, Some(&["step_of=1bad".to_string()]), "m_").err().unwrap();
        assert!(err.contains("not a C identifier"), "{err}");
        let err = plan(&p, Some(&["step_of=x".to_string(), "other=x".to_string()]), "m_").err().unwrap();
        assert!(err.contains("two functions would export `x`"), "{err}");
    }

    #[test]
    fn literals_are_c_constants() {
        assert_eq!(literal("u64", u64::MAX), "18446744073709551615ull");
        assert_eq!(literal("i64", i64::MIN as u64), "(-9223372036854775807ll - 1)");
        assert_eq!(literal("i32", (-3i64) as u64), "-3");
        assert_eq!(literal("bool", 1), "1");
        assert_eq!(default_prefix("ne-step"), "ne_step_");
    }
}
