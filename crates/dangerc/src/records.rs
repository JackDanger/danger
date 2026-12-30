//! Typed packed records: `record NAME packs TYPE { FIELD: WIDTH [at BIT], .. }`.
//!
//! A record is one declaration of the layout of a word. Danger reads it before anything else and
//! puts plain Rust in its place: constants, and functions that pack, read and update each field.
//! So the checker, the prover and the native build all see ordinary integer code, a record costs
//! nothing in a state (it is the same word), and `danger emit --records rust|cpp` writes the same
//! layout for the code that runs outside Danger, from the same declaration.
//!
//! Fields are laid out from the least significant bit up, each after the one before it, unless it
//! says `at BIT`. A width is `uN` (1 to the width of the word) or `bool` (one bit). `_: uN` leaves
//! bits unused. A value that does not fit its field panics, in the checker, the prover and the
//! native build alike: a field never wraps into its neighbour.

use crate::diag::{Error, Result};
use crate::lexer::{Kind, Token};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Record {
    pub name: String,
    /// The word: `u8`, `u16`, `u32` or `u64`.
    pub word: String,
    pub width: u32,
    /// Highest bit offset used (including `_: uN` padding).
    pub span: u32,
    pub fields: Vec<Field>,
    pub line: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub shift: u32,
    pub bits: u32,
    /// A `bool` field: one bit, read and written as a `bool`.
    pub flag: bool,
    /// `f: uN of CODES`: the field holds one of the codes, by their name and type.
    pub codes: Option<(String, String)>,
    /// `f: OtherRecord`: the field holds a packed nested record `(name, word_type)`.
    pub nested: Option<(String, String)>,
    pub line: u32,
}

impl Field {
    pub fn max(&self) -> u64 {
        if self.bits == 64 { u64::MAX } else { (1u64 << self.bits) - 1 }
    }

    pub fn mask(&self) -> u64 {
        self.max() << self.shift
    }
}

impl Record {
    /// The prefix of every name the record makes: `IncWord` makes `inc_word_pack`.
    pub fn prefix(&self) -> String {
        snake(&self.name)
    }

    /// Every bit that some field holds.
    pub fn mask(&self) -> u64 {
        self.fields.iter().fold(0, |m, f| m | f.mask())
    }

    fn all_ones(&self) -> u64 {
        if self.width == 64 { u64::MAX } else { (1u64 << self.width) - 1 }
    }

    /// The Rust items the record stands for. The program, `emit --functions` and
    /// `emit --records rust` all hold exactly this text.
    pub fn rust_items(&self) -> String {
        self.rust_items_with(true)
    }

    pub fn rust_items_with(&self, checked: bool) -> String {
        let (p, w) = (self.prefix(), self.word.as_str());
        let upper = p.to_uppercase();
        let mut out = String::new();
        let value_type = |f: &Field| {
            if f.flag {
                "bool".to_string()
            } else if let Some((_, inner_w)) = &f.nested {
                inner_w.clone()
            } else {
                w.to_string()
            }
        };
        for f in &self.fields {
            let n = f.name.to_uppercase();
            out.push_str(&format!(
                "pub const {upper}_{n}_SHIFT: {w} = {};\npub const {upper}_{n}_BITS: {w} = {};\npub const {upper}_{n}_MAX: {w} = {};\npub const {upper}_{n}_MASK: {w} = {};\n",
                f.shift,
                f.bits,
                f.max(),
                f.mask()
            ));
        }
        out.push_str(&format!("pub const {upper}_MASK: {w} = {};\n", self.mask()));
        out.push_str(&self.pack_fn(checked));
        for f in &self.fields {
            let read = shifted_down(f, "w");
            let getter = if f.flag {
                format!("({read} & 1) == 1")
            } else if f.bits == self.width {
                match &f.nested {
                    Some((_, inner_w)) if inner_w != w => format!("({read}) as {inner_w}"),
                    _ => read,
                }
            } else {
                let masked = format!("{read} & {}", f.max());
                match &f.nested {
                    Some((_, inner_w)) if inner_w != w => format!("({masked}) as {inner_w}"),
                    _ => masked,
                }
            };
            out.push_str(&format!("pub fn {p}_{}(w: {w}) -> {} {{ {getter} }}\n", f.name, value_type(f)));
            out.push_str(&self.set_fn(f, checked));
        }
        out.push_str(&format!("pub fn {p}_fits(w: {w}) -> bool {{ (w & {}) == 0 }}\n", self.all_ones() & !self.mask()));
        out
    }

    pub fn is_checked_fn(&self, fn_name: &str) -> bool {
        let p = self.prefix();
        fn_name == format!("{p}_pack") || self.fields.iter().any(|f| fn_name == format!("{p}_set_{}", f.name))
    }

    pub fn unchecked_mutators(&self) -> String {
        let mut out = self.pack_fn(false);
        for f in &self.fields {
            out.push_str(&self.set_fn(f, false));
        }
        out
    }

    fn field_value_type<'a>(&'a self, f: &'a Field) -> &'a str {
        if f.flag {
            "bool"
        } else if let Some((_, inner_w)) = &f.nested {
            inner_w.as_str()
        } else {
            self.word.as_str()
        }
    }

    fn pack_fn(&self, checked: bool) -> String {
        let (p, w) = (self.prefix(), self.word.as_str());
        let params: Vec<String> = self.fields.iter().map(|f| format!("{}: {}", f.name, self.field_value_type(f))).collect();
        let mut body = String::new();
        if checked {
            for f in self.fields.iter().filter(|f| !f.flag && (f.bits < self.width || f.codes.is_some() || f.nested.is_some())) {
                body.push_str(&check(&self.name, f, &f.name, w, self.width));
            }
        }
        let parts: Vec<String> = self.fields.iter().map(|f| placed(f, &f.name, w)).collect();
        let packed = if parts.is_empty() { "0".to_string() } else { parts.join(" | ") };
        format!("pub fn {p}_pack({}) -> {w} {{ {body}{packed} }}\n", params.join(", "))
    }

    fn set_fn(&self, f: &Field, checked: bool) -> String {
        let (p, w) = (self.prefix(), self.word.as_str());
        let value_type = self.field_value_type(f);
        let guard = if checked && !f.flag && (f.bits < self.width || f.codes.is_some() || f.nested.is_some()) {
            check(&self.name, f, "v", w, self.width)
        } else {
            String::new()
        };
        let keep = self.all_ones() & !f.mask();
        format!("pub fn {p}_set_{}(w: {w}, v: {value_type}) -> {w} {{ {guard}(w & {keep}) | {} }}\n", f.name, placed(f, "v", w))
    }
}

fn check(record: &str, f: &Field, value: &str, word: &str, width: u32) -> String {
    let mut out = String::new();
    if f.bits < width {
        let cmp_val = match &f.nested {
            Some((_, inner_w)) if inner_w != word => format!("({value} as {word})"),
            _ => value.to_string(),
        };
        out.push_str(&format!("assert!({cmp_val} <= {}, \"`{record}.{}` does not fit in its {} bits\"); ", f.max(), f.name, f.bits));
    }
    if let Some((codes, ty)) = &f.codes {
        out.push_str(&format!("assert!({}_known({value} as {ty}), \"`{record}.{}` is no `{codes}` code\"); ", snake(codes), f.name));
    }
    if let Some((nested, _)) = &f.nested {
        out.push_str(&format!("assert!({}_fits({value}), \"`{record}.{}` has bits outside `{nested}`\"); ", snake(nested), f.name));
    }
    out
}

fn placed(f: &Field, value: &str, word: &str) -> String {
    let v = if f.flag {
        format!("(if {value} {{ 1 }} else {{ 0 }})")
    } else if matches!(&f.nested, Some((_, inner_w)) if inner_w != word) {
        format!("({value} as {word})")
    } else {
        value.to_string()
    };
    if f.shift == 0 { v } else { format!("({v} << {})", f.shift) }
}

fn shifted_down(f: &Field, word: &str) -> String {
    if f.shift == 0 { word.to_string() } else { format!("({word} >> {})", f.shift) }
}

pub fn snake(name: &str) -> String {
    let mut out = String::new();
    for (i, c) in name.chars().enumerate() {
        if c.is_ascii_uppercase() {
            if i > 0 && !out.ends_with('_') {
                out.push('_');
            }
            out.push(c.to_ascii_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}

fn width_of(word: &str) -> Option<u32> {
    match word {
        "u8" => Some(8),
        "u16" => Some(16),
        "u32" => Some(32),
        "u64" => Some(64),
        _ => None,
    }
}

/// Puts the Rust items of each `record` in its place, and returns the records.
pub fn expand(tokens: Vec<Token>, codes: &[crate::codes::Codes]) -> Result<(Vec<Token>, Vec<Record>)> {
    if !tokens.iter().any(|t| t.is("record")) {
        return Ok((tokens, Vec::new()));
    }
    let mut out = Vec::with_capacity(tokens.len());
    let mut records: Vec<Record> = Vec::new();
    let mut depth = 0i32;
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let starts = depth == 0
            && t.is("record")
            && tokens.get(i + 1).is_some_and(Token::is_ident)
            && tokens.get(i + 2).is_some_and(|n| n.is("packs"));
        if !starts {
            match t.text.as_str() {
                "{" | "(" | "[" if t.kind == Kind::Punct => depth += 1,
                "}" | ")" | "]" if t.kind == Kind::Punct => depth -= 1,
                _ => {}
            }
            out.push(t.clone());
            i += 1;
            continue;
        }
        // `pub record` is a record too: every item it makes is `pub` already.
        if out.last().is_some_and(|p: &Token| p.is("pub")) {
            out.pop();
        }
        let (record, next) = parse_record(&tokens, i, codes, &records)?;
        if let Some(other) = records.iter().find(|r| r.name == record.name || r.prefix() == record.prefix()) {
            return Err(Error::at(record.line, format!("a second `record {}`: line {} declares `{}` already", record.name, other.line, other.name)));
        }
        out.extend(crate::lexer::lex(&record.rust_items())?.into_iter().map(|mut t| {
            t.line = record.line;
            t
        }));
        records.push(record);
        i = next;
    }
    Ok((out, records))
}

fn parse_record(tokens: &[Token], start: usize, codes: &[crate::codes::Codes], existing: &[Record]) -> Result<(Record, usize)> {
    let line = tokens[start].line;
    let name = tokens[start + 1].text.clone();
    let mut at = start + 3;
    let word_token = tokens.get(at).ok_or_else(|| Error::at(line, "`record NAME packs` needs a word type: u8, u16, u32 or u64"))?;
    let width = width_of(&word_token.text)
        .ok_or_else(|| Error::at(line, format!("`record {name} packs {}`: a record packs u8, u16, u32 or u64", word_token.text)))?;
    let word = word_token.text.clone();
    at += 1;
    if !tokens.get(at).is_some_and(|t| t.is("{")) {
        return Err(Error::at(line, format!("`record {name} packs {word}` needs its fields in braces: {{ a: u8, b: u24 }}")));
    }
    at += 1;
    let mut fields: Vec<Field> = Vec::new();
    let mut taken: Vec<(u32, u32, String)> = Vec::new();
    let mut next_bit = 0u32;
    loop {
        let t = tokens.get(at).ok_or_else(|| Error::at(line, format!("`record {name}` is not closed with `}}`")))?;
        if t.is("}") {
            at += 1;
            break;
        }
        let fline = t.line;
        let fname = t.text.clone();
        if !(t.is_ident() || t.is("_")) {
            return Err(Error::at(fline, format!("`record {name}`: expected a field name, found `{fname}`")));
        }
        if !tokens.get(at + 1).is_some_and(|t| t.is(":")) {
            return Err(Error::at(fline, format!("`record {name}`: write the field as `{fname}: u8`, `{fname}: bool`, or `{fname}: u12 at 40`")));
        }
        let ty = tokens.get(at + 2).ok_or_else(|| Error::at(fline, "a field needs a width"))?;
        let mut nested = None;
        let (bits, flag) = if ty.is("bool") {
            (1, true)
        } else if let Some(sub) = existing.iter().find(|r| r.name == ty.text && ty.is_ident()) {
            if sub.span == 0 || sub.span > width {
                return Err(Error::at(fline, format!("`{name}.{fname}: {}` needs {} bits, which does not fit in a {word}", sub.name, sub.span)));
            }
            nested = Some((sub.name.clone(), sub.word.clone()));
            (sub.span, false)
        } else {
            let n = ty.text.strip_prefix('u').and_then(|n| n.parse::<u32>().ok()).filter(|_| ty.is_ident());
            match n {
                Some(n) if n >= 1 && n <= width => (n, false),
                Some(n) => {
                    return Err(Error::at(fline, format!("`{name}.{fname}: u{n}` does not fit in a {word}: a field is 1 to {width} bits")))
                }
                None => {
                    return Err(Error::at(fline, format!("`{name}.{fname}: {}`: a field is `uN` (1 to {width} bits), `bool`, or a record declared earlier", ty.text)))
                }
            }
        };
        at += 3;
        // `f: uN of CODES`
        let mut of = None;
        if tokens.get(at).is_some_and(|t| t.is("of")) {
            let cname = tokens.get(at + 1).filter(|t| t.is_ident()).map(|t| t.text.clone()).unwrap_or_default();
            let Some(family) = codes.iter().find(|c| c.name == cname) else {
                return Err(Error::at(fline, format!("`{name}.{fname} .. of {cname}`: no `codes {cname}` is declared before the record")));
            };
            if nested.is_some() {
                return Err(Error::at(fline, format!("`{name}.{fname}` holds a nested record and cannot also be `of {cname}`")));
            }
            if flag {
                return Err(Error::at(fline, format!("`{name}.{fname}` is a `bool`: only a `uN` field holds codes")));
            }
            let width = match family.ty.as_str() { "u8" => 8, "u16" => 16, "u32" => 32, _ => 64 };
            if bits > width {
                return Err(Error::at(fline, format!("`{name}.{fname}: u{bits} of {cname}`: the field is wider than the codes' {}", family.ty)));
            }
            if bits < 64 && family.max() >> bits != 0 {
                let (n, v) = family.entries.iter().find(|(_, v)| *v >> bits != 0).unwrap();
                return Err(Error::at(fline, format!("`{name}.{fname}: u{bits} of {cname}`: `{cname}.{n}` = {v} does not fit in {bits} bits")));
            }
            of = Some((cname, family.ty.clone()));
            at += 2;
        }
        let shift = if tokens.get(at).is_some_and(|t| t.is("at")) {
            let lit = tokens.get(at + 1).filter(|t| t.kind == Kind::Literal);
            let bit = lit.and_then(|t| t.text.replace('_', "").parse::<u32>().ok());
            let Some(bit) = bit else { return Err(Error::at(fline, format!("`{name}.{fname} .. at` takes a bit number, such as `at 32`"))) };
            at += 2;
            bit
        } else {
            next_bit
        };
        let end_bit = shift.checked_add(bits);
        if end_bit.is_none_or(|e| e > width) {
            return Err(Error::at(
                fline,
                format!("`{name}.{fname}` takes bits {shift}..{} of a {word}, which has {width}", (shift as u64) + (bits as u64)),
            ));
        }
        let end_bit = end_bit.unwrap();
        if let Some((s, b, other)) = taken.iter().find(|(s, b, _)| shift < s + b && *s < end_bit) {
            return Err(Error::at(fline, format!("`{name}.{fname}` (bits {shift}..{end_bit}) overlaps `{other}` (bits {s}..{})", s + b)));
        }
        taken.push((shift, bits, fname.clone()));
        next_bit = end_bit;
        if fname != "_" {
            if fields.iter().any(|f| f.name == fname) {
                return Err(Error::at(fline, format!("`{name}` has two fields named `{fname}`")));
            }
            if matches!(fname.as_str(), "pack" | "fits") || fname.starts_with("set_") {
                return Err(Error::at(fline, format!("`{name}.{fname}`: `pack`, `fits` and `set_..` name the functions the record makes")));
            }
            fields.push(Field { name: fname, shift, bits, flag, codes: of, nested, line: fline });
        }
        match tokens.get(at) {
            Some(t) if t.is(",") => at += 1,
            Some(t) if t.is("}") => {}
            Some(t) => return Err(Error::at(t.line, format!("`record {name}`: expected `,` or `}}` after a field, found `{}`", t.text))),
            None => return Err(Error::at(line, format!("`record {name}` is not closed with `}}`"))),
        }
    }
    if fields.is_empty() {
        return Err(Error::at(line, format!("`record {name}` has no fields")));
    }
    let span = taken.iter().map(|(s, b, _)| s + b).max().unwrap_or(0);
    Ok((Record { name, word, width, span, fields, line }, at))
}

/// The layout as one Rust file: the program's own items, and a struct with `unpack` and `pack`.
pub fn rust_file(records: &[Record], codes: &[crate::codes::Codes], source: &str) -> String {
    format!("// Generated by `danger emit --records rust` from {source}. Do not edit: change the `record` there.\n\n{}", rust_body(records, codes))
}

/// The codes and records of [`rust_file`], without its first line.
pub fn rust_body(records: &[Record], codes: &[crate::codes::Codes]) -> String {
    let mut out = String::new();
    for c in codes {
        out.push_str(&format!("// codes {}: {}\n", c.name, c.ty));
        out.push_str(&c.rust_items());
        out.push_str(&c.rust_name_fn());
        out.push('\n');
    }
    for r in records {
        let (p, w) = (r.prefix(), r.word.as_str());
        out.push_str(&format!("// record {} packs {w}\n", r.name));
        out.push_str(&r.rust_items());
        let ty = |f: &Field| f_val_ty(f, w);
        let fields: Vec<String> = r.fields.iter().map(|f| format!("pub {}: {}", f.name, ty(f))).collect();
        let reads: Vec<String> = r.fields.iter().map(|f| format!("{0}: {p}_{0}(w)", f.name)).collect();
        let args: Vec<String> = r.fields.iter().map(|f| format!("self.{}", f.name)).collect();
        out.push_str(&format!(
            "#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]\npub struct {0} {{ {1} }}\npub fn {p}_unpack(w: {w}) -> {0} {{ {0} {{ {2} }} }}\nimpl {0} {{ pub fn pack(&self) -> {w} {{ {p}_pack({3}) }} }}\n\n",
            r.name,
            fields.join(", "),
            reads.join(", "),
            args.join(", ")
        ));
    }
    out
}

fn f_val_ty(f: &Field, outer: &str) -> String {
    if f.flag {
        "bool".to_string()
    } else if let Some((_, inner_w)) = &f.nested {
        inner_w.clone()
    } else {
        outer.to_string()
    }
}

/// The layout as a C++ header: constants, pack, unpack, a getter and a setter for each field.
/// `DANGER_RECORD_CHECK(ok, what)` reports a value that does not fit; by default it throws
/// `std::out_of_range`.
pub fn cpp_header(records: &[Record], codes: &[crate::codes::Codes], source: &str, namespace: &str) -> String {
    let mut out = format!(
        "// Generated by `danger emit --records cpp` from {source}. Do not edit: change the `record` there.\n#pragma once\n#include <cstdint>\n#include <stdexcept>\n\n{CPP_CHECK}namespace {namespace} {{\n\n"
    );
    out.push_str(&cpp_body(records, codes));
    out.push_str(&format!("}} // namespace {namespace}\n"));
    out
}

/// The default `DANGER_RECORD_CHECK`, for a header's preamble.
pub const CPP_CHECK: &str = "#ifndef DANGER_RECORD_CHECK\n#define DANGER_RECORD_CHECK(ok, what) do { if (!(ok)) throw std::out_of_range(what); } while (0)\n#endif\n\n";

/// The codes and records of [`cpp_header`], inside its namespace.
pub fn cpp_body(records: &[Record], codes: &[crate::codes::Codes]) -> String {
    let mut out = String::new();
    for c in codes {
        out.push_str(&c.cpp());
    }
    for r in records {
        let (p, upper) = (r.prefix(), r.prefix().to_uppercase());
        let w = format!("uint{}_t", r.width);
        let ty = |f: &Field| {
            if f.flag {
                "bool".to_string()
            } else if let Some((_, inner_w)) = &f.nested {
                format!("uint{}_t", width_of(inner_w).unwrap_or(r.width))
            } else {
                w.clone()
            }
        };
        let lit = |v: u64| format!("UINT64_C({v})");
        out.push_str(&format!("// record {} packs {}\n", r.name, r.word));
        for f in &r.fields {
            let n = f.name.to_uppercase();
            out.push_str(&format!(
                "constexpr {w} {upper}_{n}_SHIFT = {};\nconstexpr {w} {upper}_{n}_BITS = {};\nconstexpr {w} {upper}_{n}_MAX = {};\nconstexpr {w} {upper}_{n}_MASK = {};\n",
                f.shift,
                f.bits,
                lit(f.max()),
                lit(f.mask())
            ));
        }
        out.push_str(&format!("constexpr {w} {upper}_MASK = {};\n", lit(r.mask())));
        let check = |f: &Field, v: &str| {
            let mut s = if f.flag || f.bits == r.width {
                String::new()
            } else {
                format!("DANGER_RECORD_CHECK({w}({v}) <= {}, \"`{}.{}` does not fit in its {} bits\"); ", lit(f.max()), r.name, f.name, f.bits)
            };
            if let Some((codes, _)) = &f.codes {
                s.push_str(&format!("DANGER_RECORD_CHECK({}_known({v}), \"`{}.{}` is no `{codes}` code\"); ", snake(codes), r.name, f.name));
            }
            if let Some((nested, _)) = &f.nested {
                s.push_str(&format!("DANGER_RECORD_CHECK({}_fits({v}), \"`{}.{}` has bits outside `{nested}`\"); ", snake(nested), r.name, f.name));
            }
            s
        };
        let place = |f: &Field, v: &str| {
            let v = if f.flag { format!("{w}({v} ? 1 : 0)") } else { format!("{w}({v})") };
            if f.shift == 0 { v } else { format!("{w}({v} << {})", f.shift) }
        };
        let params: Vec<String> = r.fields.iter().map(|f| format!("{} {}", ty(f), f.name)).collect();
        let checks: String = r.fields.iter().map(|f| check(f, &f.name)).collect();
        let parts: Vec<String> = r.fields.iter().map(|f| place(f, &f.name)).collect();
        out.push_str(&format!("[[nodiscard]] inline {w} {p}_pack({}) {{ {checks}return {w}({}); }}\n", params.join(", "), parts.join(" | ")));
        let all = if r.width == 64 { u64::MAX } else { (1u64 << r.width) - 1 };
        for f in &r.fields {
            let read = if f.shift == 0 { "w".to_string() } else { format!("(w >> {})", f.shift) };
            let getter = if f.flag {
                format!("(({read} & 1) == 1)")
            } else {
                format!("{}({read} & {})", ty(f), lit(f.max()))
            };
            out.push_str(&format!("[[nodiscard]] inline {} {p}_{}({w} w) {{ return {getter}; }}\n", ty(f), f.name));
            out.push_str(&format!(
                "[[nodiscard]] inline {w} {p}_set_{}({w} w, {} v) {{ {}return {w}((w & {}) | {}); }}\n",
                f.name,
                ty(f),
                check(f, "v"),
                lit(all & !f.mask()),
                place(f, "v")
            ));
        }
        out.push_str(&format!("[[nodiscard]] inline bool {p}_fits({w} w) {{ return (w & {}) == 0; }}\n", lit(all & !r.mask())));
        let fields: Vec<String> = r.fields.iter().map(|f| format!("{} {};", ty(f), f.name)).collect();
        let reads: Vec<String> = r.fields.iter().map(|f| format!("{p}_{}(w)", f.name)).collect();
        let args: Vec<String> = r.fields.iter().map(|f| format!("v.{}", f.name)).collect();
        out.push_str(&format!(
            "struct {0} {{ {1} }};\n[[nodiscard]] inline {0} {p}_unpack({w} w) {{ return {0}{{{2}}}; }}\n[[nodiscard]] inline {w} {p}_pack(const {0} & v) {{ return {p}_pack({3}); }}\n\n",
            r.name,
            fields.join(" "),
            reads.join(", "),
            args.join(", ")
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn records(source: &str) -> Result<Vec<Record>> {
        expand(crate::lexer::lex(source).unwrap(), &[]).map(|(_, r)| r)
    }

    #[test]
    fn fields_go_up_from_bit_zero_unless_placed() {
        let r = &records("record Inc packs u64 { n: u24, r: u32 }\nrecord Slot packs u64 { op: u8, role: u8, wide: bool at 48 }").unwrap();
        assert_eq!((r[0].fields[0].shift, r[0].fields[1].shift, r[0].fields[1].bits), (0, 24, 32));
        assert_eq!((r[1].fields[2].shift, r[1].fields[2].flag), (48, true));
        assert_eq!(r[0].mask(), (1u64 << 56) - 1);
    }

    #[test]
    fn a_layout_that_cannot_hold_is_refused_at_its_line() {
        let refused = |s: &str| records(s).unwrap_err().message;
        assert!(refused("record A packs u64 { a: u40, b: u32 }").contains("bits 40..72"));
        assert!(refused("record A packs u64 { a: u8, b: u8 at 4 }").contains("overlaps `a`"));
        assert!(refused("record A packs u16 { a: u17 }").contains("does not fit in a u16"));
        assert!(refused("record A packs u64 { a: i8 }").contains("`uN`"));
        assert!(refused("record A packs u64 { a: u8, a: u8 }").contains("two fields"));
        assert!(refused("record A packs u128 { a: u8 }").contains("u8, u16, u32 or u64"));
        assert!(refused("record A packs u64 { a: u8 }\nrecord A packs u64 { b: u8 }").contains("a second"));
    }

    #[test]
    fn a_record_is_ordinary_rust_in_the_program() {
        let (tokens, _) = expand(crate::lexer::lex("const K: u64 = 1;\nrecord Inc packs u64 { n: u24, r: u32 }\nfn f() {}").unwrap(), &[]).unwrap();
        let text = crate::lexer::pretty(&tokens);
        assert!(text.contains("pub fn inc_pack(n : u64, r : u64) -> u64"), "{text}");
        assert!(text.contains("pub fn inc_r(w : u64) -> u64 { (w >> 24) & 4294967295 }"), "{text}");
        assert!(text.contains("pub fn inc_set_n(w : u64, v : u64) -> u64"), "{text}");
        assert!(text.starts_with("const K"), "{text}");
        assert!(text.ends_with("fn f() { }"), "{text}");
        // A `record` that is not an item stays what it was.
        let (same, none) = expand(crate::lexer::lex("fn record(x: u64) -> u64 { record(x) }").unwrap(), &[]).unwrap();
        assert!(none.is_empty() && crate::lexer::pretty(&same).contains("record(x)"));
    }

    #[test]
    fn nested_record_packs_checks_and_emits_rust_and_cpp() {
        let src = "record Aux packs u32 { ver: u16, flag: bool, _: u7 }\nrecord Slot packs u64 { tag: u8, aux: Aux }\n";
        let (_, recs) = expand(crate::lexer::lex(src).unwrap(), &[]).unwrap();
        assert_eq!(recs[0].span, 24);
        assert_eq!(recs[1].fields[1].shift, 8);
        assert_eq!(recs[1].fields[1].bits, 24);
        assert_eq!(recs[1].fields[1].nested, Some(("Aux".to_string(), "u32".to_string())));
        let rs = rust_body(&recs, &[]);
        assert!(rs.contains("pub fn slot_pack(tag: u64, aux: u32) -> u64"), "{rs}");
        assert!(rs.contains("assert!(aux_fits(aux), \"`Slot.aux` has bits outside `Aux`\")"), "{rs}");
        assert!(rs.contains("pub fn slot_aux(w: u64) -> u32 { ((w >> 8) & 16777215) as u32 }"), "{rs}");
        let cpp = cpp_body(&recs, &[]);
        assert!(cpp.contains("uint32_t aux") && cpp.contains("aux_fits(aux)"), "{cpp}");
        let bad = "record Wide packs u64 { a: u40 }\nrecord Small packs u32 { w: Wide }\n";
        assert!(records(bad).unwrap_err().message.contains("needs 40 bits"));
    }
}
